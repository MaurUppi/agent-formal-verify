#!/bin/bash
# Shared by each case's scaffold.sh, which runs in the run's empty workspace with the run's own empty home directory.
set -euo pipefail

# Builds the case's fixture repository in the current directory. Each numbered directory under commits/ is copied
# over the work tree and committed with the message in the file of the same name plus .message. A fixed author,
# committer and date per commit give every commit the same hash on every run, so the graders can name the fix
# commit by its hash.
build_repository() {
  local commits=$1 day=0 dir stamp
  git init -b main .
  for dir in "$commits"/[0-9]*/; do
    dir=${dir%/}
    day=$((day + 1))
    stamp=$(printf '2026-01-%02dT10:00:00Z' "$day")
    cp -R "$dir/." .
    git add -A
    GIT_AUTHOR_NAME=Fixture GIT_AUTHOR_EMAIL=fixture@example.invalid GIT_AUTHOR_DATE=$stamp \
    GIT_COMMITTER_NAME=Fixture GIT_COMMITTER_EMAIL=fixture@example.invalid GIT_COMMITTER_DATE=$stamp \
      git -c commit.gpgsign=false commit -F "$dir.message"
  done
  git log --format='%h %s'
}

# Copies a directory tree as copy-on-write clones where the file system supports them, so a toolchain of several
# gigabytes takes seconds and no extra space.
clone_tree() {
  mkdir -p "$(dirname "$2")"
  cp -cR "$1" "$2" 2> /dev/null || cp -R --reflink=auto "$1" "$2"
}

# On macOS, /usr/bin/git, cc, ld and make are xcrun shims. xcrun caches where each tool lives in the per-user temp
# directory, keyed by the HOME string. The run's sandbox cannot write that cache, and there a shim with no cached
# entry exits 72 with "couldn't create cache file". The scaffold runs outside the sandbox, so it fills the cache for
# the run's HOME, spelled both as given and with symbolic links resolved (/tmp and /private/tmp).
warm_xcrun() {
  local home tool
  command -v xcrun > /dev/null || return 0
  for home in "$HOME" "$(cd "$HOME" && pwd -P)"; do
    for tool in git cc ld make; do
      HOME=$home xcrun --find "$tool" > /dev/null
    done
  done
}

# Gives the run's home directory the checker installations that the setup helper looks for there: the TLC jar
# (tla), the Lean toolchain that lean/lean-toolchain pins (lean), or the Kani bundle and its Rust toolchain (rust).
# They are cloned from the installations of the user running the suite, which /agent-formal-verify:setup prepares.
# The run's sandbox may not read that user's home directory, so the run gets clones rather than links.
provide_tools() {
  local real tool pin name bundle target
  real=$(python3 -I -c 'import os, pwd; print(pwd.getpwuid(os.getuid()).pw_dir)')
  warm_xcrun
  for tool in "$@"; do
    case $tool in
      tla)
        python3 -I "$(dirname "${BASH_SOURCE[0]}")/tlc-fixture.py" provide "$real" "$HOME"
        ;;
      lean)
        pin=$(tr -d '[:space:]' < lean/lean-toolchain)
        name=$(printf '%s' "$pin" | sed 's|/|--|; s|:|---|')
        clone_tree "$real/.elan/toolchains/$name" "$HOME/.elan/toolchains/$name"
        cp "$real/.elan/settings.toml" "$HOME/.elan/settings.toml"
        ;;
      rust)
        clone_tree "$real/.kani" "$HOME/.kani"
        for bundle in "$HOME"/.kani/kani-*/; do
          target=$(readlink "$bundle/toolchain") || continue
          case $target in
            "$real"/*)
              clone_tree "$target" "$HOME${target#"$real"}"
              ln -sfn "$HOME${target#"$real"}" "$bundle/toolchain"
              ;;
          esac
        done
        ;;
    esac
  done
}

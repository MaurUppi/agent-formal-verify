#!/bin/bash
# Builds the frames crate repository in the run's workspace and gives the run Kani.
set -euo pipefail
case_dir=$(cd "$(dirname "$0")" && pwd)
# shellcheck source=evals/lib/fixture.sh
source "$case_dir/../lib/fixture.sh"
build_repository "$case_dir/commits"
provide_tools rust

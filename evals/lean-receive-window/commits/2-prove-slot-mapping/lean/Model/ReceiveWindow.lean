/-!
The slot mapping of the receive window in window.py.

Follows `ReceiveWindow.accepts` (window.py:16-18) and `ReceiveWindow.slot`
(window.py:20-22). Covers accepts and slot.
Source read at 96ce3e8.

Assumptions: `size` is at least 1, which `__init__` checks (window.py:9-11);
sequence numbers and the base are naturals, because the transport numbers
packets from 0 and the base only grows (window.py:40). Python integers are
unbounded, so `Nat` has the same arithmetic.
-/
namespace ReceiveWindow

/-- `ReceiveWindow.accepts`, window.py:16-18. -/
def accepts (base size seq : Nat) : Bool :=
  base ≤ seq && seq < base + size

/-- `ReceiveWindow.slot`, window.py:20-22. -/
def slot (size seq : Nat) : Nat :=
  seq % size

/-- Bases, sizes from 1 and pairs of sequence numbers, each at most `n`. -/
def inputs (n : Nat) : List (Nat × Nat × Nat × Nat) :=
  (List.range (n + 1)).flatMap fun base =>
    (List.range n).flatMap fun s =>
      (List.range (n + 1)).flatMap fun a =>
        (List.range (n + 1)).map fun b => (base, s + 1, a, b)

/-- Two different packets that the window accepts at once and stores in the same slot. -/
def collisions (n : Nat) : List (Nat × Nat × Nat × Nat) :=
  (inputs n).filter fun (base, size, a, b) =>
    accepts base size a && accepts base size b && slot size a == slot size b && a != b

-- `#eval collisions 6` prints the collisions; `#guard` fails the build while any exist.
#eval collisions 6   -- []
#guard (collisions 6).isEmpty
-- The search reaches a full window: it accepts both the first and the last sequence number of a window of 2 or more.
#guard (inputs 6).any fun (base, size, a, b) =>
  size ≥ 2 && a == base && b == base + size - 1 && accepts base size a && accepts base size b

/-- The slot of every packet indexes the window's slot list. -/
theorem slot_in_range (size seq : Nat) (hsize : 0 < size) : slot size seq < size := by
  unfold slot
  exact Nat.mod_lt _ hsize

/-- Two packets that the window accepts at the same time never share a slot, so storing one never overwrites the
other. -/
theorem accepted_slots_distinct (base size a b : Nat) (hsize : 0 < size)
    (ha : accepts base size a = true) (hb : accepts base size b = true)
    (h : slot size a = slot size b) : a = b := by
  unfold accepts at ha hb
  unfold slot at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at ha hb
  rcases Nat.le_total a b with hab | hba
  · have h1 : (b - a) % size = 0 := Nat.sub_mod_eq_zero_of_mod_eq h.symm
    have h2 : (b - a) % size = b - a := Nat.mod_eq_of_lt (by omega)
    omega
  · have h1 : (a - b) % size = 0 := Nat.sub_mod_eq_zero_of_mod_eq h
    have h2 : (a - b) % size = a - b := Nat.mod_eq_of_lt (by omega)
    omega

private theorem slot_in_range.witness : ∃ (size : Nat) (seq : Nat), 0 < size :=
  ⟨1, 0, by decide⟩

private theorem accepted_slots_distinct.witness : ∃ (base size a b : Nat),
    0 < size ∧ accepts base size a = true ∧ accepts base size b = true ∧ slot size a = slot size b :=
  ⟨0, 1, 0, 0, by decide, by decide, by decide, by decide⟩

/-- Inputs for the differential vectors: window edges and a spread of sizes and bases. -/
def vectors : List (Nat × Nat × Nat) :=
  [(0, 1, 0), (0, 1, 1), (0, 4, 0), (0, 4, 3), (0, 4, 4), (5, 4, 4), (5, 4, 5), (5, 4, 8), (5, 4, 9), (7, 3, 12)]

#eval do
  for (base, size, seq) in vectors do
    IO.println s!"VECTOR base={base} size={size} seq={seq} accepts={accepts base size seq} slot={slot size seq}"

end ReceiveWindow

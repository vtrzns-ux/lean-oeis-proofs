module
public import Midpoint.Return

/-! Two finite entry checks. These are kernel reductions, with no native oracle. -/

@[expose] public section
namespace Midpoint

/-- The exceptional even row is 2 * boundary + 2. -/
def boundary : Seed → Nat
  | .a => 331
  | .b => 324

def checkEntry (t : Tree) : Bool :=
  let u := advance t
  let v := advance u
  let w := advance v
  !pen t && !pen u && pen v && !pen w && locked (advance w)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
theorem entry_a : checkEntry (part .a 331) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
theorem entry_b : checkEntry (part .b 324) = true := by decide +kernel

theorem entry (s : Seed) :
    pen (part s (boundary s)) = false ∧
    pen (part s (boundary s+1)) = false ∧
    pen (part s (boundary s+2)) = true ∧
    pen (part s (boundary s+3)) = false ∧
    locked (part s (boundary s+4)) = true := by
  have h : checkEntry (part s (boundary s)) = true := by
    cases s
    · exact entry_a
    · exact entry_b
  simp only [checkEntry, Bool.and_eq_true, Bool.not_eq_true'] at h
  exact ⟨h.1.1.1.1, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

theorem tail_bit (s : Seed) (m : Nat) (hm : boundary s < m) :
    pen (part s m) = true ↔ m % 2 = boundary s % 2 := by
  obtain ⟨_,h1,h2,h3,h4⟩ := entry s
  by_cases h : m < boundary s + 4
  · have : m = boundary s + 1 ∨ m = boundary s + 2 ∨ m = boundary s + 3 := by omega
    rcases this with rfl | rfl | rfl
    · rw [h1]; simp <;> omega
    · rw [h2]; simp <;> omega
    · rw [h3]; simp <;> omega
  · let k := (m - (boundary s+4)) / 2
    obtain ⟨ht,hf⟩ := locked_tail _ _ h4 k
    have : m = boundary s+4+2*k ∨ m = boundary s+4+2*k+1 := by dsimp [k]; omega
    rcases this with he | he
    · rw [he,ht]; simp <;> omega
    · rw [he,hf]; simp <;> omega

end Midpoint

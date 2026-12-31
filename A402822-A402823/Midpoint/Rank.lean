module
public import Midpoint.Decode

/-!
Zero-based enumeration in strictly increasing numerical order, as in A014486.
This intentionally simple reference ranking is for the proof of equivalence,
not for computing large indices.
-/

@[expose] public section
namespace Midpoint
open Tree

/-- Number of genuine Dyck codes less than x. -/
def before : Nat → Nat
  | 0 => 0
  | x+1 => before x + if valid x then 1 else 0

def rank (t : Tree) : Nat := before (code t)

theorem before_mono {x y : Nat} (h : x ≤ y) : before x ≤ before y := by
  induction y with
  | zero => have : x = 0 := by omega
            subst x; exact Nat.le_refl _
  | succ y ih =>
    by_cases he : x = y+1
    · subst x; exact Nat.le_refl _
    · exact Nat.le_trans (ih (by omega)) (by rw [before]; omega)

theorem before_strict {x y : Nat} (hx : valid x = true) (hlt : x < y) :
    before x < before y := by
  have h := before_mono (show x+1 ≤ y by omega)
  rw [before, hx] at h
  simp at h
  omega

theorem same_code {x y : Nat} (hx : valid x = true) (hy : valid y = true)
    (h : before x = before y) : x = y := by
  by_cases hlt : x < y
  · have := before_strict hx hlt; omega
  by_cases hgt : y < x
  · have := before_strict hy hgt; omega
  omega

def lookupBelow (i : Nat) : Nat → Nat
  | 0 => 0
  | x+1 => if valid x = true ∧ before x = i then x else lookupBelow i x

theorem lookup_spec (i x : Nat) (h : i < before x) :
    valid (lookupBelow i x) = true ∧ before (lookupBelow i x) = i := by
  induction x with
  | zero => rw [before] at h; omega
  | succ x ih =>
    rw [lookupBelow]
    split
    · assumption
    · rename_i hskip
      apply ih
      rw [before] at h
      split at h
      · rename_i hv
        have hn : before x ≠ i := fun he => hskip ⟨hv,he⟩
        omega
      · omega

def tower : Nat → Tree
  | 0 => e
  | n+1 => wrap (tower n)

theorem tower_rank (n : Nat) : n ≤ before (code (tower n)) := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    have hs := before_strict (valid_code _) (wrap_larger (tower n))
    rw [tower]
    omega

def A014486 (i : Nat) := lookupBelow i (code (tower i) + 1)
def unrank (i : Nat) := parse (A014486 i)

theorem enumeration (i : Nat) : valid (A014486 i) = true ∧ before (A014486 i) = i := by
  unfold A014486
  apply lookup_spec
  have := tower_rank i
  rw [before, valid_code]
  simp; omega

theorem increasing {i j : Nat} (h : i < j) : A014486 i < A014486 j := by
  apply Nat.lt_of_not_ge
  intro he
  have hm := before_mono he
  rw [(enumeration i).2, (enumeration j).2] at hm
  omega

@[simp] theorem code_unrank (i : Nat) : code (unrank i) = A014486 i :=
  of_decide_eq_true (enumeration i).1

@[simp] theorem rank_unrank (i : Nat) : rank (unrank i) = i := by
  rw [rank, code_unrank, (enumeration i).2]

@[simp] theorem enumeration_rank (t : Tree) : A014486 (rank t) = code t :=
  same_code (enumeration _).1 (valid_code t) (enumeration _).2

@[simp] theorem unrank_rank (t : Tree) : unrank (rank t) = t := by
  rw [unrank, enumeration_rank, parse_code]

def A082358 (i : Nat) := rank (fork (unrank i))
def A057548 (i : Nat) := rank (wrap (unrank i))
def A122237 (i : Nat) := A057548 (A082358 i)

theorem step_rank (t : Tree) : A122237 (rank t) = rank (step t) := by
  simp [A122237, A057548, A082358, step]

def index (s : Seed) : Nat → Nat
  | 0 => 0
  | 1 => match s with
    | .a => 4
    | .b => 5
  | n+2 => A122237 (index s (n+1))

def A122241 := index .a
def A122244 := index .b

set_option maxRecDepth 8192 in
theorem initial_rank (s : Seed) : index s 1 = rank (start s) := by
  cases s <;> decide +kernel

theorem index_rank (s : Seed) (n : Nat) : index s n = rank (row s n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    cases n with
    | zero => exact initial_rank s
    | succ n => rw [index, ih, step_rank, row]

theorem A122242_rank (n : Nat) : A014486 (A122241 n) = A122242 n := by
  rw [A122241, index_rank, enumeration_rank]
  rfl

theorem A122245_rank (n : Nat) : A014486 (A122244 n) = A122245 n := by
  rw [A122244, index_rank, enumeration_rank]
  rfl

end Midpoint

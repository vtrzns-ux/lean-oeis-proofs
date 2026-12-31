module
public import Midpoint.Tree

/-!
The OEIS definition reads the lower half of a number from the right.
This module proves its equality with the upper-half walk height on a Dyck word.
No numbering of all Catalan objects is needed.
-/

@[expose] public section
namespace Midpoint
open Tree

def digit (b : Bool) : Nat := if b then 1 else 0
def put (n : Nat) (b : Bool) := 2*n + digit b
def encode (w : List Bool) : Nat := w.foldl put 0
def width (n : Nat) : Nat := if n = 0 then 0 else n.log2 + 1

/-- Excess of zeros over ones among the k least significant bits. -/
def excess : Nat → Nat → Int
  | 0, _ => 0
  | k+1, x => (if x % 2 = 0 then 1 else -1) + excess k (x / 2)

def A402820 (x : Nat) : Int := excess ((width x + 1) / 2) x

def number (s : Seed) (n : Nat) := encode (word (row s n))
def A122242 (n : Nat) := number .a n
def A122245 (n : Nat) := number .b n
def A402822 (n : Nat) := A402820 (A122242 n)
def A402823 (n : Nat) := A402820 (A122245 n)

theorem initial_codes : A122242 1 = 42 ∧ A122245 1 = 44 := by decide

theorem width_put (n : Nat) (hn : n ≠ 0) (b : Bool) :
    put n b ≠ 0 ∧ width (put n b) = width n + 1 := by
  have h₁ := Nat.log2_self_le hn
  have h₂ := Nat.lt_log2_self (n := n)
  have hb : digit b ≤ 1 := by cases b <;> decide
  have hp : put n b ≠ 0 := by unfold put; omega
  have hw : (put n b).log2 = n.log2 + 1 := by
    apply (Nat.log2_eq_iff hp).mpr
    rw [Nat.pow_succ 2 (n.log2 + 1), Nat.pow_succ 2 n.log2]
    rw [Nat.pow_succ] at h₂
    unfold put
    omega
  exact ⟨hp, by simp [width, hp, hn, hw]⟩

theorem fold_width (w : List Bool) (n : Nat) (hn : n ≠ 0) :
    width (w.foldl put n) = width n + w.length := by
  induction w generalizing n with
  | nil => rfl
  | cons b w ih =>
    obtain ⟨hp,hw⟩ := width_put n hn b
    rw [List.foldl_cons, ih _ hp, hw, List.length_cons]
    omega

theorem word_width (t : Tree) : width (encode (word t)) = 2 * wt t := by
  rw [← word_length]
  cases t with
  | e => rfl
  | N l r =>
    let rest := word l ++ false :: word r
    change width (rest.foldl put 1) = rest.length + 1
    rw [fold_width _ _ (by decide)]
    have : width 1 = 1 := rfl
    omega

theorem excess_more (w : List Bool) (n k : Nat) :
    excess (w.length + k) (w.foldl put n) = excess k n - rise w := by
  induction w generalizing n k with
  | nil => simp [rise]
  | cons b w ih =>
    rw [List.length_cons, List.foldl_cons,
        show w.length + 1 + k = w.length + (k+1) by omega, ih, excess,
        show put n b / 2 = n by cases b <;> simp [put, digit] <;> omega]
    cases b <;> simp [put, digit, rise] <;> omega

theorem excess_fold (w : List Bool) (n : Nat) :
    excess w.length (w.foldl put n) = -rise w := by
  simpa [excess] using excess_more w n 0

theorem height_code (t : Tree) : A402820 (encode (word t)) = middle t := by
  unfold A402820 middle
  rw [word_width, word_length, show (2 * wt t + 1) / 2 = wt t by omega,
    show 2 * wt t / 2 = wt t by omega]
  let a := (word t).take (wt t)
  let b := (word t).drop (wt t)
  have hab : a ++ b = word t := List.take_append_drop _ _
  have hb : b.length = wt t := by simp [b]; omega
  have hex : excess (wt t) (encode (word t)) = -rise b := by
    rw [← hab]
    unfold encode
    rw [List.foldl_append, ← hb, excess_fold]
  have hc (v : Bool) : a.count v + b.count v = wt t := by
    rw [← List.count_append, hab, word_counts]
  change excess (wt t) (encode (word t)) = rise a
  rw [hex]
  have := hc true
  have := hc false
  unfold rise
  omega

theorem height_822 (n : Nat) : A402822 n = height .a n := height_code _
theorem height_823 (n : Nat) : A402823 n = height .b n := height_code _

end Midpoint

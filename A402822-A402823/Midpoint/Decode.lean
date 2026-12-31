module
public import Midpoint.Binary

/-! Parse the standard Dyck codes as binary trees, with an exact round trip. -/

@[expose] public section
namespace Midpoint
open Tree

def code (t : Tree) := encode (word t)

def readBits : Nat → Nat → List Bool
  | 0, _ => []
  | k+1, n => readBits k (n/2) ++ [decide (n%2 = 1)]

theorem read_fold (w : List Bool) (k n : Nat) :
    readBits (w.length + k) (w.foldl put n) = readBits k n ++ w := by
  induction w generalizing n k with
  | nil => simp
  | cons b w ih =>
    rw [List.length_cons, List.foldl_cons,
      show w.length + 1 + k = w.length + (k+1) by omega, ih, readBits]
    have h : put n b / 2 = n := by cases b <;> simp [put, digit] <;> omega
    have hb : decide (put n b % 2 = 1) = b := by cases b <;> simp [put, digit]
    rw [h,hb]
    simp [List.append_assoc]

theorem read_code (t : Tree) : readBits (width (code t)) (code t) = word t := by
  unfold code
  rw [word_width, ← word_length]
  simpa [readBits,encode] using read_fold (word t) 0 0

/-- A right-to-left parser. The empty stack also represents failure.
Only outputs that re-encode to the argument are admitted as valid codes. -/
def pushTree : Bool → List Tree → List Tree
  | false, stack => e :: stack
  | true, l::r::stack => N l r :: stack
  | true, _ => []

theorem parse_word (t : Tree) (s : List Tree) :
    (word t).foldr pushTree (e::s) = t::s := by
  induction t generalizing s with
  | e => rfl
  | N l r il ir =>
    simp only [word, List.foldr_cons, List.foldr_append, ir]
    change pushTree true ((word l).foldr pushTree (e::r::s)) = _
    rw [il]
    rfl

def parse (x : Nat) : Tree :=
  ((readBits (width x) x).foldr pushTree [e]).headD e

@[simp] theorem parse_code (t : Tree) : parse (code t) = t := by
  rw [parse, read_code, parse_word]
  rfl

def valid (x : Nat) := decide (code (parse x) = x)

@[simp] theorem valid_code (t : Tree) : valid (code t) = true := by simp [valid]

theorem valid_iff (x : Nat) : valid x = true ↔ ∃ t, code t = x := by
  constructor
  · exact fun h => ⟨parse x, of_decide_eq_true h⟩
  · rintro ⟨t,rfl⟩
    exact valid_code t

theorem put_strict (w : List Bool) (m n : Nat) (h : m < n) :
    w.foldl put m < w.foldl put n := by
  induction w generalizing m n with
  | nil => exact h
  | cons b w ih =>
    rw [List.foldl_cons, List.foldl_cons]
    exact ih _ _ (by unfold put; omega)

theorem wrap_larger (t : Tree) : code t < code (wrap t) := by
  have h := put_strict (word t) 0 1 (by decide)
  unfold code encode wrap
  rw [word, List.foldl_cons, List.foldl_append]
  change (word t).foldl put 0 < 2 * (word t).foldl put 1 + 0
  omega

end Midpoint

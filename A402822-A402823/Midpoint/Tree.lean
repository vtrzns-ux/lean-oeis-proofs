module
public import Std

/-!
The binary-tree presentation of A122237, used in A122241 and A122244.
A node (l,r) has Dyck word 1 w(l) 0 w(r). The empty tree is a leaf.
The recursive map is specified directly by FORK, independently of any ranking.
See SEARCH.md for sources, including the earlier central-bit results.
-/

@[expose] public section

namespace Midpoint

inductive Tree where
  | e : Tree
  | N (l r : Tree) : Tree
  deriving DecidableEq, Repr

open Tree

def wt : Tree → Nat
  | e => 0
  | N l r => wt l + wt r + 1

def word : Tree → List Bool
  | e => []
  | N l r => true :: (word l ++ false :: word r)

abbrev j := N e e

/-- The nonrecursive root operation A123496.
It rotates right whenever possible, swapping the resulting children if
the original left-left child was nonempty. Otherwise it swaps sides. -/
def root : Tree → Tree
  | e => e
  | N e c => N c e
  | N (N e d) c => N e (N d c)
  | N (N (N x y) d) c => N (N d c) (N x y)

/-- A structural implementation. The second component consumes a transformed
right subtree, so that the new subtree N d c need never be passed to
a recursive call on a syntactically larger argument. -/
def transform : Tree → Tree × (Tree → Tree)
  | e => (e, fun r => N r e)
  | N l r =>
    let a := transform l
    let b := transform r
    (a.2 b.1, fun t =>
      match l with
      | e => N e (b.2 t)
      | N _ _ => N (b.2 t) a.1)

/-- A082358, the FORK transform of A123496. -/
def fork (t : Tree) := (transform t).1

theorem fork_spec (t : Tree) :
    fork t = match root t with
    | e => e
    | N l r => N (fork l) (fork r) := by
  match t with
  | e | N e _ | N (N e _) _ | N (N (N _ _) _) _ => rfl

@[simp] theorem fork_e : fork e = e := rfl

theorem fork₀ (c : Tree) : fork (N e c) = N (fork c) e := rfl

theorem fork₁ (d c : Tree) : fork (N (N e d) c) = N e (fork (N d c)) := rfl

theorem fork₂ {a : Tree} (d c : Tree) (ha : a ≠ e) :
    fork (N (N a d) c) = N (fork (N d c)) (fork a) := by
  cases a with
  | e => contradiction
  | N => rfl

@[simp] theorem wt_e : wt e = 0 := rfl
@[simp] theorem wt_N (l r : Tree) : wt (N l r) = wt l + wt r + 1 := rfl

theorem wt_transform (t : Tree) :
    wt (fork t) = wt t ∧ ∀ r, wt ((transform t).2 r) = wt t + wt r + 1 := by
  induction t with
  | e => simp [transform]
  | N l r il ir =>
    constructor
    · change wt ((transform l).2 (fork r)) = _
      rw [il.2, ir.1, wt_N]
    · intro x
      cases l with
      | e =>
        change wt (N e ((transform r).2 x)) = _
        rw [wt_N, ir.2, wt_N]; omega
      | N a b =>
        change wt (N ((transform r).2 x) (fork (N a b))) = _
        rw [wt_N, ir.2, il.1, wt_N (N a b) r]; omega

@[simp] theorem wt_fork (t : Tree) : wt (fork t) = wt t := (wt_transform t).1

theorem fork_ne {t : Tree} (h : t ≠ e) : fork t ≠ e := by
  intro hx
  have heq := wt_fork t
  rw [hx] at heq
  cases t <;> simp_all

/-- A057548 wraps one pair of parentheses around a word. -/
def wrap (t : Tree) := N t e

def step (t : Tree) := wrap (fork t)

inductive Seed where
  | a
  | b
  deriving DecidableEq, Repr

/-- The words 101010 and 101100, i.e. 42 and 44, at index 1. -/
def start : Seed → Tree
  | .a => N e (N e j)
  | .b => N e (N j e)

def row (s : Seed) : Nat → Tree
  | 0 => e
  | 1 => start s
  | n + 2 => step (row s (n+1))

theorem row_step (s : Seed) (n : Nat) (hn : 1 ≤ n) :
    row s (n+1) = step (row s n) := by
  cases n with
  | zero => contradiction
  | succ => rfl

theorem row_wt (s : Seed) (n : Nat) (hn : 1 ≤ n) : wt (row s n) = n + 2 := by
  induction n with
  | zero => contradiction
  | succ n ih =>
    cases n with
    | zero => cases s <;> rfl
    | succ n =>
      rw [row_step s _ (by omega)]
      simp [step, wrap, ih (by omega)]

theorem word_counts (t : Tree) (b : Bool) : (word t).count b = wt t := by
  induction t with
  | e => rfl
  | N l r il ir =>
    cases b <;> simp [word, il, ir] <;> omega

@[simp] theorem word_length (t : Tree) : (word t).length = 2 * wt t := by
  induction t with
  | e => rfl
  | N l r il ir => simp [word, il, ir]; omega

def rise (w : List Bool) : Int := (w.count true : Int) - w.count false

def middle (t : Tree) : Int := rise ((word t).take ((word t).length / 2))

def height (s : Seed) (n : Nat) : Int := middle (row s n)

end Midpoint

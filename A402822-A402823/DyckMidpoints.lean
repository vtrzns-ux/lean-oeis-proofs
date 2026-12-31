module
public import Std

/-!
# OEIS A402822 and A402823 — eventual periods of midpoint heights

Lean 4.36.0. Run with: lean DyckMidpoints.lean
The two final answers are Midpoint.answer_822 and Midpoint.answer_823.
The periods are exactly the positive multiples of 4, starting at any
index at least 665 and 651, respectively. Both tails start 1,4,1,2.
No external tables or user axioms are required.

Sources: https://oeis.org/A402822 and https://oeis.org/A402823.
The recurring tree shape was inspired by prior central-bit work,
in particular @bufoproover's A179777 proof (special_step) at
https://github.com/lefttosolve2/open-math-agents/blob/af3a06eb8f866b4cd196f74c8df665bc82570998/proofs/oeis-a179777.lean
The accompanying project includes detailed attribution in SEARCH.md.
-/

@[expose] public section

-- Midpoint/Tree.lean

/-!
The binary-tree presentation of A122237, used in A122241 and A122244.
A node (l,r) has Dyck word 1 w(l) 0 w(r). The empty tree is a leaf.
The recursive map is specified directly by FORK, independently of any ranking.
See SEARCH.md for sources, including the earlier central-bit results.
-/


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

-- Midpoint/Balance.lean

/-! Recover a midpoint height from two subtree sizes and one terminal bit. -/

namespace Midpoint
open Tree

def frame (l r : Tree) := wrap (N l r)
def grow (t : Tree) := fork (wrap t)
def advance (t : Tree) := grow (fork t)

theorem step_frame {l : Tree} (r : Tree) (hl : l ≠ e) :
    step (frame l r) = frame (grow r) (fork l) := by
  unfold step frame wrap grow
  rw [fork₂ r e hl]
  rfl

@[simp] theorem wt_grow (t : Tree) : wt (grow t) = wt t + 1 := by simp [grow,wrap]
@[simp] theorem wt_advance (t : Tree) : wt (advance t) = wt t + 1 := by simp [advance]

theorem grow_ne (t : Tree) : grow t ≠ e := fork_ne (by simp [wrap])

def part (s : Seed) : Nat → Tree
  | 0 => match s with
    | .a => N j e
    | .b => N e j
  | m+1 => advance (part s m)

@[simp] theorem part_wt (s : Seed) (m : Nat) : wt (part s m) = m+2 := by
  induction m with
  | zero => cases s <;> rfl
  | succ m ih => rw [part, wt_advance, ih]

theorem part_ne (s : Seed) (m : Nat) : part s m ≠ e := by
  intro h
  have := part_wt s m
  rw [h, wt_e] at this
  omega

theorem frame_even (s : Seed) (m : Nat) :
    ∃ r, row s (2*m+2) = frame (part s m) r ∧ wt r = m := by
  induction m with
  | zero => exact ⟨e, by cases s <;> rfl, rfl⟩
  | succ m ih =>
    obtain ⟨r,hr,hw⟩ := ih
    refine ⟨fork (grow r), ?_, by simp [hw]⟩
    rw [show 2*(m+1)+2 = 2*m+2+1+1 by omega, row_step s _ (by omega),
        row_step s _ (by omega), hr, step_frame r (part_ne s m),
        step_frame _ (grow_ne r), part]
    rfl

theorem frame_odd (s : Seed) (m : Nat) :
    ∃ l r, row s (2*m+3) = frame l r ∧ wt r = wt l + 1 := by
  obtain ⟨r,hr,hw⟩ := frame_even s m
  refine ⟨grow r, fork (part s m), ?_, by simp [hw]⟩
  rw [row_step s (2*m+2) (by omega), hr, step_frame r (part_ne s m)]

/-- Penultimate bit of a nonempty tree's word. -/
def pen : Tree → Bool
  | e => false
  | N l r => match r with
    | e => match l with
      | e => true
      | N _ _ => false
    | N _ _ => pen r

theorem word_end (t : Tree) (ht : t ≠ e) :
    ∃ w, word t = w ++ [pen t, false] := by
  induction t with
  | e => contradiction
  | N l r il ir =>
    cases r with
    | N a b =>
      obtain ⟨v,hv⟩ := ir (by simp)
      refine ⟨true :: (word l ++ false :: v), ?_⟩
      change true :: (word l ++ false :: word (N a b)) = _ ++ [pen (N a b),false]
      rw [hv]
      simp [List.append_assoc]
    | e =>
      cases l with
      | e => exact ⟨[], rfl⟩
      | N a b =>
        obtain ⟨v,hv⟩ := il (by simp)
        refine ⟨true :: (v ++ [pen (N a b)]), ?_⟩
        change true :: (word (N a b) ++ [false]) = _ ++ [false,false]
        rw [hv]
        simp [List.append_assoc]

theorem middle_prefix (t : Tree) (a b : List Bool)
    (h : word t = a ++ b) (ha : a.length = wt t) :
    middle t = rise a := by
  unfold middle
  rw [word_length, show 2 * wt t / 2 = wt t by omega, h, List.take_left' ha]

theorem middle_odd (l r : Tree) (h : wt r = wt l + 1) : middle (frame l r) = 1 := by
  let a := true :: true :: (word l ++ [false])
  have he : word (frame l r) = a ++ (word r ++ [false]) := by
    simp [frame, wrap, word, a, List.append_assoc]
  have hw : a.length = wt (frame l r) := by
    simp [a, frame, wrap, h]; omega
  rw [middle_prefix _ _ _ he hw]
  simp [rise, a, word_counts]; omega

theorem middle_even (l r : Tree) (h : wt l = wt r + 2) :
    middle (frame l r) = if pen l then 2 else 4 := by
  have hl : l ≠ e := by intro he; rw [he, wt_e] at h; omega
  obtain ⟨w,hw⟩ := word_end l hl
  have hlen := word_length l
  rw [hw, List.length_append] at hlen
  have len₂ : [pen l, false].length = 2 := rfl
  let a := true :: true :: w
  have he : word (frame l r) = a ++ ([pen l, false, false] ++ word r ++ [false]) := by
    simp [frame, wrap, word, a, hw, List.append_assoc]
  have ha : a.length = wt (frame l r) := by
    simp [a, frame, wrap]; omega
  rw [middle_prefix _ _ _ he ha]
  have hup := word_counts l true
  have hdown := word_counts l false
  rw [hw] at hup hdown
  cases hb : pen l <;> simp [hb, rise, a] at hup hdown ⊢ <;> omega

theorem odd_height (s : Seed) (m : Nat) : height s (2*m+1) = 1 := by
  cases m with
  | zero => cases s <;> rfl
  | succ m =>
    obtain ⟨l,r,hr,hw⟩ := frame_odd s m
    unfold height
    rw [show 2*(m+1)+1 = 2*m+3 by omega, hr, middle_odd l r hw]

theorem even_height (s : Seed) (m : Nat) :
    height s (2*m+2) = if pen (part s m) then 2 else 4 := by
  obtain ⟨r,hr,hw⟩ := frame_even s m
  unfold height
  rw [hr, middle_even _ r (by simp [hw])]

theorem one_iff_odd (s : Seed) (n : Nat) (hn : 1 ≤ n) :
    height s n = 1 ↔ n % 2 = 1 := by
  by_cases h : n % 2 = 1
  · obtain ⟨m,rfl⟩ : ∃ m, n = 2*m+1 := ⟨n/2, by omega⟩
    simp [odd_height, h]
  · obtain ⟨m,rfl⟩ : ∃ m, n = 2*m+2 := ⟨n/2-1, by omega⟩
    rw [even_height]
    split <;> omega

end Midpoint

-- Midpoint/Return.lean

/-!
A two-step return of the left part.  This is the tree-shape observation
underlying the earlier central-bit work on A179777 (see SEARCH.md).
The proof uses the factorization through two one-parameter tree families.
-/

namespace Midpoint
open Tree

def low (t : Tree) := N e (N j t)
def high (t : Tree) := N j (N t e)
def block (t : Tree) := N (N t j) j

theorem low_step (t : Tree) : advance (low t) = high (advance t) := rfl

theorem high_step (t : Tree) : advance (high t) = low (fork (grow t)) := by
  change N e (grow (N (grow t) e)) = _
  exact congrArg (N e) (fork₂ e e (grow_ne t))

theorem block_step (x y : Tree) :
    advance (block (N x y)) = N (advance (N x y)) (fork (low e)) := rfl

theorem block_return (x y : Tree) :
    fork (grow (advance (block (N x y)))) =
      block (wrap (fork (fork (advance (N x y))))) := by
  rw [block_step]
  have h : advance (N x y) ≠ e := grow_ne _
  rw [show grow (N (advance (N x y)) (fork (low e))) =
      N (grow (fork (low e))) (fork (advance (N x y))) from fork₂ _ e h]
  rfl

def locked : Tree → Bool
  | N e (N (N e e) (N (N (N _ _) (N e e)) (N e e))) => true
  | _ => false

theorem locked_iff (t : Tree) :
    locked t = true ↔ ∃ x y, t = low (block (N x y)) := by
  constructor
  · unfold locked
    split
    · exact fun _ => ⟨_, _, rfl⟩
    · intro h
      contradiction
  · rintro ⟨x,y,rfl⟩
    rfl

theorem locked_step {t : Tree} (ht : locked t = true) :
    pen t = true ∧ pen (advance t) = false ∧ locked (advance (advance t)) = true := by
  obtain ⟨x,y,rfl⟩ := (locked_iff t).mp ht
  rw [low_step, high_step, block_return]
  exact ⟨rfl, rfl, rfl⟩

theorem locked_tail (s : Seed) (m : Nat) (hm : locked (part s m) = true) (k : Nat) :
    pen (part s (m+2*k)) = true ∧ pen (part s (m+2*k+1)) = false := by
  have hl : locked (part s (m+2*k)) = true := by
    induction k with
    | zero => exact hm
    | succ k ih =>
      rw [show m+2*(k+1) = m+2*k+1+1 by omega, part, part]
      exact (locked_step ih).2.2
  exact ⟨(locked_step hl).1, (locked_step hl).2.1⟩

end Midpoint

-- Midpoint/Entry.lean

/-! Two finite entry checks. These are kernel reductions, with no native oracle. -/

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

-- Midpoint/Binary.lean

/-!
The OEIS definition reads the lower half of a number from the right.
This module proves its equality with the upper-half walk height on a Dyck word.
No numbering of all Catalan objects is needed.
-/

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

-- Midpoint/Decode.lean

/-! Parse the standard Dyck codes as binary trees, with an exact round trip. -/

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

-- Midpoint/Rank.lean

/-!
Zero-based enumeration in strictly increasing numerical order, as in A014486.
This intentionally simple reference ranking is for the proof of equivalence,
not for computing large indices.
-/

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

-- Midpoint/Dyck.lean

/-!
The reference enumeration contains exactly the integers whose binary
expansions are balanced and have no negative prefix.  Zero uses the empty word.
-/

namespace Midpoint
open Tree

def Dyck (w : List Bool) : Prop := rise w = 0 ∧ ∀ i, 0 ≤ rise (w.take i)

theorem rise_cat (a b : List Bool) : rise (a ++ b) = rise a + rise b := by
  simp [rise]; omega

theorem rise_up (a : List Bool) : rise (true :: a) = 1 + rise a := by
  simp [rise]; omega

theorem rise_down (a : List Bool) : rise (false :: a) = rise a - 1 := by
  simp [rise]; omega

theorem nil_dyck : Dyck [] := by simp [Dyck, rise]

theorem join_dyck {l r : List Bool} (hl : Dyck l) (hr : Dyck r) :
    Dyck (true :: (l ++ false :: r)) := by
  constructor
  · rw [rise_up, rise_cat, rise_down, hl.1, hr.1]; decide
  intro i
  cases i with
  | zero => exact Int.le_refl 0
  | succ i =>
    rw [List.take_succ_cons, rise_up, List.take_append, rise_cat]
    have := hl.2 i
    cases i - l.length with
    | zero =>
      rw [List.take_zero, nil_dyck.1]
      omega
    | succ j =>
      rw [List.take_succ_cons, rise_down]
      have := hr.2 j
      omega

theorem word_dyck (t : Tree) : Dyck (word t) := by
  induction t with
  | e => exact nil_dyck
  | N l r il ir => exact join_dyck il ir

/-- Separate the balanced part preceding the first fall below zero. -/
theorem negative_split (w : List Bool) (h : rise w < 0) :
    ∃ l r, w = l ++ (false :: r) ∧ Dyck l := by
  match w with
  | [] => rw [nil_dyck.1] at h; contradiction
  | false :: w => exact ⟨[], w, rfl, nil_dyck⟩
  | true :: w =>
    rw [rise_up] at h
    obtain ⟨u,v,hu,bu⟩ := negative_split w (by omega)
    have hc : rise v < 0 := by
      rw [hu, rise_cat, rise_down, bu.1] at h
      omega
    have hv : v.length < (true :: w).length := by
      rw [hu]; simp; omega
    obtain ⟨x,y,hx,bx⟩ := negative_split v hc
    refine ⟨true :: (u ++ (false :: x)), y, ?_, join_dyck bu bx⟩
    rw [hu,hx]
    simp [List.append_assoc]
termination_by w.length
decreasing_by all_goals simp_all only [List.length_cons] <;> omega

theorem dyck_word (w : List Bool) (hw : Dyck w) : ∃ t, word t = w := by
  match w with
  | [] => exact ⟨e,rfl⟩
  | false :: _ =>
    have h := hw.2 1
    rw [List.take_succ_cons, List.take_zero, rise_down, nil_dyck.1] at h
    omega
  | true :: w =>
    have h := hw.1
    rw [rise_up] at h
    obtain ⟨l,r,he,bl⟩ := negative_split w (by omega)
    have br : Dyck r := by
      constructor
      · rw [he, rise_cat, rise_down, bl.1] at h
        omega
      intro i
      have hp := hw.2 ((l.length+(i+1))+1)
      rw [he, List.take_succ_cons, rise_up, List.take_append, rise_cat,
          List.take_of_length_le (by omega : l.length ≤ l.length + (i+1)),
          show l.length + (i+1) - l.length = i+1 by omega,
          List.take_succ_cons, rise_down, bl.1] at hp
      omega
    obtain ⟨a,ha⟩ := dyck_word l bl
    obtain ⟨b,hb⟩ := dyck_word r br
    exact ⟨N a b, by rw [word, ha, hb, he]⟩
termination_by w.length
decreasing_by all_goals rw [he]; simp only [List.length_cons,List.length_append]; omega

theorem read_exact (k x : Nat) (hx : x < 2^k) : encode (readBits k x) = x := by
  induction k generalizing x with
  | zero =>
    have : x = 0 := by simp at hx; omega
    subst x
    rfl
  | succ k ih =>
    rw [Nat.pow_succ] at hx
    rw [readBits, encode, List.foldl_append]
    change put (encode (readBits k (x/2))) (decide (x%2=1)) = _
    rw [ih _ (by omega)]
    by_cases h : x%2 = 1 <;> simp [put,digit,h] <;> omega

theorem valid_eq_dyck (x : Nat) : valid x = true ↔ Dyck (readBits (width x) x) := by
  constructor
  · intro hx
    obtain ⟨t,rfl⟩ := (valid_iff x).mp hx
    rw [read_code]
    exact word_dyck t
  · intro hx
    obtain ⟨t,ht⟩ := dyck_word _ hx
    apply (valid_iff x).mpr
    refine ⟨t, ?_⟩
    rw [code, ht]
    apply read_exact
    by_cases he : x = 0
    · subst x; decide
    · rw [width, ite_eq_right he]; exact Nat.lt_log2_self

theorem enumeration_exact (x : Nat) :
    (∃ i, A014486 i = x) ↔ Dyck (readBits (width x) x) := by
  rw [← valid_eq_dyck]
  constructor
  · rintro ⟨i,rfl⟩; exact (enumeration i).1
  · intro h
    obtain ⟨t,rfl⟩ := (valid_iff x).mp h
    exact ⟨rank t, enumeration_rank _⟩

end Midpoint

-- Midpoint/Maps.lean

/-!
Checks on the two maps underlying A122237. The first is a permutation.
The second lists, in increasing order, precisely the ranks of the nonempty
Dyck paths with no interior return to zero.
-/

namespace Midpoint
open Tree

def undo : Tree → Tree
  | e => e
  | N c e => N e c
  | N e (N d c) => N (N e d) c
  | N (N d c) (N x y) => N (N (N x y) d) c

theorem undo_root (t : Tree) : undo (root t) = t := by
  match t with
  | e | N e _ | N (N e _) _ | N (N (N _ _) _) _ => rfl

theorem root_undo (t : Tree) : root (undo t) = t := by
  match t with
  | e | N _ e | N e (N _ _) | N (N _ _) (N _ _) => rfl

theorem wt_root (t : Tree) : wt (root t) = wt t := by
  match t with
  | e => rfl
  | N e _ => simp [root]
  | N (N e _) _ => simp [root]; omega
  | N (N (N _ _) _) _ => simp [root]; omega

def unfork : Tree → Tree
  | e => e
  | N l r => undo (N (unfork l) (unfork r))

theorem right_inverse (t : Tree) : fork (unfork t) = t := by
  induction t with
  | e => rfl
  | N l r il ir =>
    rw [unfork, fork_spec, root_undo]
    change N (fork (unfork l)) (fork (unfork r)) = _
    rw [il,ir]

theorem left_inverse (t : Tree) : unfork (fork t) = t := by
  suffices ∀ m t, wt t < m → unfork (fork t) = t from this (wt t+1) t (by omega)
  intro m
  induction m with
  | zero => intros; omega
  | succ m ih =>
    intro t h
    have hr := undo_root t
    have hw := wt_root t
    rw [fork_spec]
    cases hroot : root t with
    | e => rw [hroot] at hr; exact hr
    | N l r =>
      change undo (N (unfork (fork l)) (unfork (fork r))) = _
      rw [hroot] at hr hw
      rw [wt_N] at hw
      rw [ih l (by omega), ih r (by omega)]
      exact hr

theorem A082358_permutation : Function.Injective A082358 ∧ Function.Surjective A082358 := by
  constructor
  · intro i k he
    have h := congrArg (fun m => rank (unfork (unrank m))) he
    simpa [A082358, left_inverse] using h
  · intro i
    exact ⟨rank (unfork (unrank i)), by simp [A082358, right_inverse]⟩

theorem shift (w : List Bool) (a b : Nat) :
    w.foldl put (a+b) = w.foldl put a + b * 2^w.length := by
  induction w generalizing a b with
  | nil => simp
  | cons c w ih =>
    rw [List.foldl_cons, List.foldl_cons, List.length_cons,
        show put (a+b) c = put a c + b*2 by unfold put; omega, ih,
        Nat.mul_assoc, Nat.pow_succ, Nat.mul_comm 2 (2^w.length)]

theorem wrap_code (t : Tree) :
    code (wrap t) = 2 * (code t + 2 ^ width (code t)) := by
  unfold code encode wrap
  rw [word, List.foldl_cons, List.foldl_append]
  change 2 * ((word t).foldl put (0 + 1)) + 0 = 2 * (encode (word t) + 2 ^ width (encode (word t)))
  rw [shift, Nat.one_mul, word_width, word_length]
  rfl

theorem width_mono {x y : Nat} (h : x < y) : width x ≤ width y := by
  by_cases hx : x = 0
  · simp [width,hx]
  have hy : y ≠ 0 := by omega
  have hl : x.log2 ≤ y.log2 :=
    (Nat.le_log2 hy).mpr (Nat.le_trans (Nat.log2_self_le hx) (Nat.le_of_lt h))
  simp [width, hx, hy, hl]

theorem A057548_increasing {i k : Nat} (h : i < k) : A057548 i < A057548 k := by
  have hc : code (unrank i) < code (unrank k) := by simpa using increasing h
  have hw := Nat.pow_le_pow_right (by decide : 2 > 0) (width_mono hc)
  unfold A057548 rank
  apply before_strict (valid_code _)
  rw [wrap_code,wrap_code]
  omega

def Primitive (t : Tree) : Prop :=
  0 < (word t).length ∧ ∀ i, 0 < i → i < (word t).length → 0 < rise ((word t).take i)

theorem primitive_wrap (l : Tree) : Primitive (wrap l) := by
  constructor
  · simp [wrap]
  intro i hi hlt
  cases i with
  | zero => contradiction
  | succ i =>
    have he : word (wrap l) = true :: (word l ++ [false]) := rfl
    rw [he,List.length_cons,List.length_append] at hlt
    have hlen : [false].length = 1 := rfl
    rw [he,List.take_succ_cons,rise_up,
      List.take_append_of_le_length (by omega : i ≤ (word l).length)]
    have := (word_dyck l).2 i
    omega

theorem primitive_iff (t : Tree) : Primitive t ↔ ∃ l, t = wrap l := by
  constructor
  · intro h
    cases t with
    | e => exact (Nat.lt_irrefl _ h.1).elim
    | N l r =>
      cases r with
      | e => exact ⟨l,rfl⟩
      | N a b =>
        let w := true :: (word l ++ [false])
        have he : word (N l (N a b)) = w ++ word (N a b) := by
          simp [w, word, List.append_assoc]
        have hh := h.2 w.length (by simp [w]) (by rw [he, List.length_append]; simp)
        rw [he, List.take_left] at hh
        have hz : rise w = 0 := by
          unfold w
          rw [rise_up, rise_cat, (word_dyck l).1]
          decide
        omega
  · rintro ⟨l,rfl⟩
    exact primitive_wrap l

theorem A057548_exact (k : Nat) : (∃ i, A057548 i = k) ↔ Primitive (unrank k) := by
  rw [primitive_iff]
  constructor
  · rintro ⟨i,rfl⟩
    exact ⟨unrank i, unrank_rank _⟩
  · rintro ⟨t,ht⟩
    refine ⟨rank t, ?_⟩
    rw [A057548, unrank_rank, ← ht, rank_unrank]

end Midpoint

-- A402822.lean

/-! Exact eventual periodicity for both midpoint height sequences. -/

namespace Midpoint

/-- The last row where the eventual formula is false. -/
def last (s : Seed) : Nat := 2 * boundary s + 2

theorem exception_height (s : Seed) : height s (last s) = 4 := by
  rw [last, even_height, (entry s).1]
  rfl

theorem height_tail (s : Seed) (n : Nat) (hn : last s < n) :
    height s n = if n % 2 = 1 then 1 else if n % 4 = last s % 4 then 2 else 4 := by
  unfold last at *
  by_cases ho : n % 2 = 1
  · rw [ite_eq_left ho]
    obtain ⟨m,rfl⟩ : ∃ m, n = 2*m+1 := ⟨n/2, by omega⟩
    exact odd_height s m
  · rw [ite_eq_right ho]
    obtain ⟨m,rfl⟩ : ∃ m, n = 2*m+2 := ⟨n/2-1, by omega⟩
    rw [even_height]
    have ht := tail_bit s m (by omega)
    have he : pen (part s m) = true ↔ (2*m+2)%4 = (2*boundary s+2)%4 := by
      rw [ht]; omega
    simp only [he]

/-- p must be positive. The period must hold at every index n ≥ N. -/
def PeriodFrom (f : Nat → Int) (N p : Nat) : Prop :=
  0 < p ∧ ∀ n, N ≤ n → f (n+p) = f n

theorem two_iff (s : Seed) (n : Nat) (hn : last s < n) :
    height s n = 2 ↔ n%4 = last s%4 := by
  rw [height_tail s n hn]
  have he : last s % 2 = 0 := by unfold last; omega
  split <;> try split
  all_goals constructor <;> intro <;> omega

/-- Classify all pairs (starting index, positive period), not just a period. -/
theorem all_periods (s : Seed) (N p : Nat) :
    PeriodFrom (height s) N p ↔ last s < N ∧ 0 < p ∧ 4 ∣ p := by
  constructor
  · rintro ⟨hp, h⟩
    let n := last s + 4*(N+1)
    have hn : last s < n := by dsimp [n]; omega
    have hn' : N ≤ n := by dsimp [n]; omega
    have h₂ : height s n = 2 := (two_iff s n hn).mpr (by dsimp [n]; omega)
    have h₂' : height s (n+p) = 2 := (h n hn').trans h₂
    have he := (two_iff s (n+p) (by omega)).mp h₂'
    have hd : 4 ∣ p := by dsimp [n] at he; omega
    refine ⟨?_,hp,hd⟩
    apply Nat.lt_of_not_ge
    intro hN
    have hx := (two_iff s (last s+p) (by omega)).mpr (by omega)
    rw [h (last s) hN, exception_height] at hx
    contradiction
  · rintro ⟨hN,hp,hd⟩
    refine ⟨hp, ?_⟩
    intro n hn
    rw [height_tail s _ (by omega : last s < n+p), height_tail s n (by omega)]
    rw [show (n+p)%2 = n%2 by omega, show (n+p)%4 = n%4 by omega]

theorem A402822_eq_one_iff (n : Nat) (hn : 1 ≤ n) : A402822 n = 1 ↔ n % 2 = 1 := by
  rw [height_822, one_iff_odd _ n hn]

theorem A402823_eq_one_iff (n : Nat) (hn : 1 ≤ n) : A402823 n = 1 ↔ n % 2 = 1 := by
  rw [height_823, one_iff_odd _ n hn]

theorem A402822_tail (n : Nat) (hn : 665 ≤ n) :
    A402822 n = if n%2 = 1 then 1 else if n%4 = 0 then 2 else 4 := by
  rw [height_822]
  exact height_tail .a n hn

theorem A402823_tail (n : Nat) (hn : 651 ≤ n) :
    A402823 n = if n%2 = 1 then 1 else if n%4 = 2 then 2 else 4 := by
  rw [height_823]
  exact height_tail .b n hn

theorem A402822_periods (N p : Nat) :
    PeriodFrom A402822 N p ↔ 665 ≤ N ∧ 0 < p ∧ 4 ∣ p := by
  rw [funext height_822]
  exact all_periods .a N p

theorem A402823_periods (N p : Nat) :
    PeriodFrom A402823 N p ↔ 651 ≤ N ∧ 0 < p ∧ 4 ∣ p := by
  rw [funext height_823]
  exact all_periods .b N p

theorem A402822_eventually_periodic : ∃ N p, PeriodFrom A402822 N p :=
  ⟨665, 4, (A402822_periods _ _).mpr (by decide)⟩

theorem A402823_eventually_periodic : ∃ N p, PeriodFrom A402823 N p :=
  ⟨651, 4, (A402823_periods _ _).mpr (by decide)⟩

end Midpoint

-- OEIS.lean

/-!
Statement using exactly the chain of OEIS sequence numbers.
The arithmetic definitions of A402820 and the increasing rank enumeration
are proved equivalent to the two tree calculations.
-/

namespace Midpoint

def viaRank822 (n : Nat) : Int := A402820 (A014486 (A122241 n))
def viaRank823 (n : Nat) : Int := A402820 (A014486 (A122244 n))

theorem rank_path_822 : viaRank822 = A402822 := by
  funext n
  rw [viaRank822, A122242_rank]
  rfl

theorem rank_path_823 : viaRank823 = A402823 := by
  funext n
  rw [viaRank823, A122245_rank]
  rfl

/-- Answer for A402822, including all admissible starts and lengths. -/
theorem answer_822 :
    (∀ n, 1 ≤ n → (A402820 (A014486 (A122241 n)) = 1 ↔ n % 2 = 1)) ∧
    (∀ N p, (0 < p ∧ ∀ n, N ≤ n →
      A402820 (A014486 (A122241 (n+p))) = A402820 (A014486 (A122241 n))) ↔
      665 ≤ N ∧ 0 < p ∧ 4 ∣ p) := by
  change (∀ n, 1 ≤ n → (viaRank822 n = 1 ↔ n % 2 = 1)) ∧
    (∀ N p, PeriodFrom viaRank822 N p ↔ 665 ≤ N ∧ 0 < p ∧ 4 ∣ p)
  rw [rank_path_822]
  exact ⟨A402822_eq_one_iff, A402822_periods⟩

/-- Answer for A402823, including all admissible starts and lengths. -/
theorem answer_823 :
    (∀ n, 1 ≤ n → (A402820 (A014486 (A122244 n)) = 1 ↔ n % 2 = 1)) ∧
    (∀ N p, (0 < p ∧ ∀ n, N ≤ n →
      A402820 (A014486 (A122244 (n+p))) = A402820 (A014486 (A122244 n))) ↔
      651 ≤ N ∧ 0 < p ∧ 4 ∣ p) := by
  change (∀ n, 1 ≤ n → (viaRank823 n = 1 ↔ n % 2 = 1)) ∧
    (∀ N p, PeriodFrom viaRank823 N p ↔ 651 ≤ N ∧ 0 < p ∧ 4 ∣ p)
  rw [rank_path_823]
  exact ⟨A402823_eq_one_iff, A402823_periods⟩

/-- A joint consequence. Shifting the second row by 14 aligns the phases. -/
theorem aligned (n : Nat) (hn : 651 ≤ n) : A402822 (n+14) = A402823 n := by
  rw [A402822_tail _ (by omega), A402823_tail _ hn,
    show (n+14)%2 = n%2 by omega]
  have h : (n+14)%4 = 0 ↔ n%4 = 2 := by omega
  simp only [h]

theorem last_exceptions :
    A402822 664 = 4 ∧ A402822 668 = 2 ∧ A402823 650 = 4 ∧ A402823 654 = 2 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [height_822]; exact exception_height .a
  · rw [A402822_tail _ (by decide)]; rfl
  · rw [height_823]; exact exception_height .b
  · rw [A402823_tail _ (by decide)]; rfl

end Midpoint

-- Audit.lean

#print Midpoint.word
#print Midpoint.root
#print Midpoint.fork
#print Midpoint.step
#print Midpoint.start
#print Midpoint.row
#print Midpoint.middle
#print Midpoint.put
#print Midpoint.encode
#print Midpoint.width
#print Midpoint.excess
#print Midpoint.A402820
#print Midpoint.A122242
#print Midpoint.A122245
#print Midpoint.A402822
#print Midpoint.A402823
#print Midpoint.Dyck
#print Midpoint.valid
#print Midpoint.before
#print Midpoint.rank
#print Midpoint.A014486
#print Midpoint.A057548
#print Midpoint.A082358
#print Midpoint.A122237
#print Midpoint.index
#print Midpoint.PeriodFrom

#check Midpoint.fork_spec
#check Midpoint.row_wt
#check Midpoint.word_counts
#check Midpoint.frame_even
#check Midpoint.frame_odd
#check Midpoint.middle_even
#check Midpoint.one_iff_odd
#check Midpoint.even_height
#check Midpoint.locked_step
#check Midpoint.locked_tail
#check Midpoint.entry_a
#check Midpoint.entry_b
#check Midpoint.tail_bit
#check Midpoint.height_code
#check Midpoint.enumeration
#check Midpoint.increasing
#check Midpoint.enumeration_exact
#check Midpoint.rank_unrank
#check Midpoint.unrank_rank
#check Midpoint.A082358_permutation
#check Midpoint.A057548_increasing
#check Midpoint.A057548_exact
#check Midpoint.initial_rank
#check Midpoint.A122242_rank
#check Midpoint.A122245_rank
#check Midpoint.A402822_eq_one_iff
#check Midpoint.A402823_eq_one_iff
#check Midpoint.A402822_tail
#check Midpoint.A402823_tail
#check Midpoint.A402822_periods
#check Midpoint.A402823_periods
#check Midpoint.A402822_eventually_periodic
#check Midpoint.A402823_eventually_periodic
#check Midpoint.answer_822
#check Midpoint.answer_823
#check Midpoint.aligned
#check Midpoint.last_exceptions

#print axioms Midpoint.fork_spec
#print axioms Midpoint.row_wt
#print axioms Midpoint.word_counts
#print axioms Midpoint.frame_even
#print axioms Midpoint.frame_odd
#print axioms Midpoint.middle_even
#print axioms Midpoint.one_iff_odd
#print axioms Midpoint.even_height
#print axioms Midpoint.locked_step
#print axioms Midpoint.locked_tail
#print axioms Midpoint.entry_a
#print axioms Midpoint.entry_b
#print axioms Midpoint.tail_bit
#print axioms Midpoint.height_code
#print axioms Midpoint.enumeration
#print axioms Midpoint.increasing
#print axioms Midpoint.enumeration_exact
#print axioms Midpoint.rank_unrank
#print axioms Midpoint.unrank_rank
#print axioms Midpoint.A082358_permutation
#print axioms Midpoint.A057548_increasing
#print axioms Midpoint.A057548_exact
#print axioms Midpoint.initial_rank
#print axioms Midpoint.A122242_rank
#print axioms Midpoint.A122245_rank
#print axioms Midpoint.A402822_eq_one_iff
#print axioms Midpoint.A402823_eq_one_iff
#print axioms Midpoint.A402822_tail
#print axioms Midpoint.A402823_tail
#print axioms Midpoint.A402822_periods
#print axioms Midpoint.A402823_periods
#print axioms Midpoint.A402822_eventually_periodic
#print axioms Midpoint.A402823_eventually_periodic
#print axioms Midpoint.answer_822
#print axioms Midpoint.answer_823
#print axioms Midpoint.aligned
#print axioms Midpoint.last_exceptions

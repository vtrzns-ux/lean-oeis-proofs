module

public import A403080.Bijection
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# Original square-grid matchings

A perfect matching on the 2n × 2n board is represented by the function
sending each vertex to its partner. The adjacency test is irreflexive.
Thus there are no loops and the involution groups all vertices into
two-element sets. No ordering or orientation of edges is counted.
-/

@[expose] public section
namespace A403080
open Finset

variable {n : ℕ}

def Perfect (f : Square n → Square n) : Prop :=
  Function.Involutive f ∧ ∀ p, Adj (raw p) (raw (f p))

theorem no_fixed {f : Square n → Square n} (h : Perfect f) (p : Square n) : f p ≠ p := by
  intro he
  have h' := h.2 p
  rw [he] at h'
  unfold Adj at h'
  omega

/-- Count NW-SE edges only at the endpoint with both coordinates smaller. -/
def diagonals (f : Square n → Square n) : ℕ :=
  (univ.filter fun p : Square n =>
    p.1.val+1 = (f p).1.val ∧ p.2.val+1 = (f p).2.val).card

/-- This is the family counted by entry T(n,k). -/
abbrev Family (n k : ℕ) := {f : Square n → Square n // Perfect f ∧ diagonals f = 2*k}

noncomputable def T (n k : ℕ) : ℕ := Nat.card (Family n k)

/-- Extend a partner function to all pairs of naturals using line coordinates
on the board and the identity off the board. -/
def lineFun (f : Square n → Square n) (p : P) : P :=
  if hp : Inside n p then loc (f (cell p hp)) else p

theorem line_inside (f : Square n → Square n) {p : P} (hp : Inside n p) :
    lineFun f p = loc (f (cell p hp)) := by
  rw [lineFun, dite_eq_left hp]

@[simp] theorem line_at (f : Square n → Square n) (p : Square n) :
    lineFun f (loc p) = loc (f p) := by
  rw [line_inside f (loc_inside p), cell_loc]

def lineTiling (f : Square n → Square n) (hf : Perfect f) : Tiling n where
  mate := lineFun f
  flip := by
    intro p
    by_cases hp : Inside n p
    · rw [line_inside f hp, line_at, hf.1, loc_cell]
    · have hh : lineFun f p = p := dite_eq_right hp
      rw [hh, hh]
  stay := by
    intro p hp
    rw [line_inside f hp]
    exact loc_inside _
  step := by
    intro p hp
    have h := (loc_step _ _).mp (hf.2 (cell p hp))
    rw [line_inside f hp]
    rwa [loc_cell] at h
  outside _ hp := dite_eq_right hp

def toGrid (M : Tiling n) (p : Square n) : Square n :=
  cell (M.mate (loc p)) (M.stay _ (loc_inside p))

@[simp] theorem loc_toGrid (M : Tiling n) (p : Square n) :
    loc (toGrid M p) = M.mate (loc p) := loc_cell _ _

theorem toGrid_perfect (M : Tiling n) : Perfect (toGrid M) := by
  constructor
  · intro p
    apply loc_inj
    rw [loc_toGrid, loc_toGrid, M.flip]
  · intro p
    rw [loc_step, loc_toGrid]
    exact M.step _ (loc_inside p)

@[simp] theorem toGrid_line (f : Square n → Square n) (hf : Perfect f) :
    toGrid (lineTiling f hf) = f := by
  funext p
  apply loc_inj
  rw [loc_toGrid]
  exact line_at f p

@[simp] theorem line_toGrid (M : Tiling n) :
    lineTiling (toGrid M) (toGrid_perfect M) = M := by
  apply Tiling.ext
  intro p
  change lineFun (toGrid M) p = _
  by_cases hp : Inside n p
  · rw [line_inside _ hp, loc_toGrid, loc_cell]
  · rw [lineFun, dite_eq_right hp, M.outside _ hp]

theorem diagonals_eq (f : Square n → Square n) (hf : Perfect f) :
    diagonals f = (lineTiling f hf).starts.card := by
  rw [diagonals, Tiling.starts, points, filter_image, card_image_of_injective _ loc_inj]
  congr 1
  apply filter_congr
  intro p _
  change (_ ↔ (loc p).1 = (lineFun f (loc p)).1 ∧
    (loc p).2+1 = (lineFun f (loc p)).2)
  rw [line_at]
  simpa only [cart_loc,raw] using cart_forward n (loc p) (loc (f p))

theorem diagonals_grid (M : Tiling n) : diagonals (toGrid M) = M.starts.card := by
  rw [diagonals_eq _ (toGrid_perfect M), line_toGrid]

theorem grid_upper_bound {f : Square n → Square n} (hf : Perfect f) :
    diagonals f ≤ 2*(n*(n-1)) := by
  rw [diagonals_eq f hf]
  exact Tiling.upper_bound _

def boardEquiv (n : ℕ) : Saturated n ≃ Family n (n*(n-1)) where
  toFun M := ⟨toGrid M.val, toGrid_perfect M.val,
    (diagonals_grid M.val).trans (M.val.max_iff.mpr M.property)⟩
  invFun f := ⟨lineTiling f.val f.property.1, (Tiling.max_iff _).mp
    ((diagonals_eq f.val f.property.1).symm.trans f.property.2)⟩
  left_inv M := Subtype.ext (line_toGrid M.val)
  right_inv f := Subtype.ext (toGrid_line f.val f.property.1)

noncomputable def classification (n : ℕ) : Code n ≃ Family n (n*(n-1)) :=
  (codeEquiv n).trans (boardEquiv n)

end A403080

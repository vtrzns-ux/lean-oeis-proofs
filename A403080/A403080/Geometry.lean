module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Card
public import Mathlib.Tactic.Ring

/-!
# The board and its diagonal lines

The vertices of the board are pairs of indices from 0 to 2n-1.  A line
coordinate is (d,t), with d = row + (2n-1-column), t = min row column.
For d = 0,1,...,4n-2 the lengths are 1,2,...,2n,...,2,1.  All further
lines are empty.  On adjacent lines, position t on the shorter line is
adjacent to positions t and t+1 on the longer line.
-/

@[expose] public section
namespace A403080

abbrev P := ℕ × ℕ
abbrev Square (n : ℕ) := Fin (2*n) × Fin (2*n)

/-- The six allowed displacements on the square grid, including both
directions of the same NW-SE diagonal. -/
def Adj (p q : P) : Prop :=
  (p.1 = q.1 ∧ (p.2+1 = q.2 ∨ q.2+1 = p.2)) ∨
  (p.2 = q.2 ∧ (p.1+1 = q.1 ∨ q.1+1 = p.1)) ∨
  (p.1+1 = q.1 ∧ p.2+1 = q.2) ∨ (q.1+1 = p.1 ∧ q.2+1 = p.2)

def raw {n : ℕ} (p : Square n) : P := (p.1.val, p.2.val)

def len (n d : ℕ) : ℕ := min (d+1) (4*n-1-d)
def Inside (n : ℕ) (p : P) : Prop := p.2 < len n p.1
instance (n : ℕ) (p : P) : Decidable (Inside n p) := inferInstanceAs (Decidable (p.2 < _))

def loc {n : ℕ} (p : Square n) : P :=
  (p.1.val + (2*n-1-p.2.val), min p.1.val p.2.val)

def cart (n : ℕ) (p : P) : P :=
  (p.2 + (p.1+1-2*n), p.2 + (2*n-1-p.1))

theorem loc_inside {n : ℕ} (p : Square n) : Inside n (loc p) := by
  unfold loc Inside len
  dsimp
  omega

@[simp] theorem cart_loc {n : ℕ} (p : Square n) : cart n (loc p) = raw p := by
  unfold loc cart raw
  apply Prod.ext <;> dsimp <;> omega

def cell {n : ℕ} (p : P) (hp : Inside n p) : Square n :=
  (⟨(cart n p).1, by unfold Inside len at hp; unfold cart; dsimp; omega⟩,
   ⟨(cart n p).2, by unfold Inside len at hp; unfold cart; dsimp; omega⟩)

@[simp] theorem loc_cell {n : ℕ} (p : P) (hp : Inside n p) : loc (cell p hp) = p := by
  unfold Inside len at hp
  unfold loc cell cart
  apply Prod.ext <;> dsimp <;> omega

@[simp] theorem cell_loc {n : ℕ} (p : Square n) : cell (loc p) (loc_inside p) = p := by
  apply Prod.ext <;> apply Fin.ext <;> simp [cell, raw]

theorem loc_inj {n : ℕ} : Function.Injective (@loc n) := by
  intro p q h
  have hh := congrArg (cart n) h
  rw [cart_loc, cart_loc] at hh
  exact Prod.ext (Fin.ext (congrArg Prod.fst hh)) (Fin.ext (congrArg Prod.snd hh))

theorem even_len {n d : ℕ} (hd : d % 2 = 0) (h : d < 4*n) : len n d % 2 = 1 := by
  unfold len
  omega

theorem odd_len (n : ℕ) {d : ℕ} (hd : d % 2 = 1) : len n d % 2 = 0 := by
  unfold len
  omega

theorem line_bound {n d t : ℕ} (h : t < len n d) : d < 4*n-1 := by
  unfold len at h
  omega

/-- An ordinary grid edge between two neighboring lines. -/
def Across (n c d x y : ℕ) : Prop :=
  (c+1 = d ∨ d+1 = c) ∧
  (if len n d < len n c then (x = y ∨ x = y+1) else (y = x ∨ y = x+1))

theorem lengths_next {n c d : ℕ} (hc : 0 < len n c) (hd : 0 < len n d)
    (h : c+1 = d ∨ d+1 = c) : len n c + 1 = len n d ∨ len n d + 1 = len n c := by
  unfold len at *
  omega

def Step (n : ℕ) (p q : P) : Prop :=
  (p.1 = q.1 ∧ (p.2+1 = q.2 ∨ q.2+1 = p.2)) ∨ Across n p.1 q.1 p.2 q.2

theorem cart_forward (n : ℕ) (p q : P) :
    ((cart n p).1+1 = (cart n q).1 ∧ (cart n p).2+1 = (cart n q).2) ↔
    p.1 = q.1 ∧ p.2+1 = q.2 := by
  unfold cart
  dsimp
  omega

set_option maxHeartbeats 1000000 in
theorem cart_across {n : ℕ} {p q : P} (hp : Inside n p) (hq : Inside n q) :
    ((cart n p).1 = (cart n q).1 ∧
       ((cart n p).2+1 = (cart n q).2 ∨ (cart n q).2+1 = (cart n p).2)) ∨
    ((cart n p).2 = (cart n q).2 ∧
       ((cart n p).1+1 = (cart n q).1 ∨ (cart n q).1+1 = (cart n p).1)) ↔
    Across n p.1 q.1 p.2 q.2 := by
  unfold Inside len at hp hq
  unfold Across len cart
  dsimp
  split <;> omega

theorem cart_step {n : ℕ} {p q : P} (hp : Inside n p) (hq : Inside n q) :
    Adj (cart n p) (cart n q) ↔ Step n p q := by
  have h₁ := cart_forward n p q
  have h₂ := cart_forward n q p
  have h₃ := cart_across hp hq
  unfold Adj Step
  rw [h₁, h₂, ← h₃]
  grind

theorem loc_step {n : ℕ} (p q : Square n) :
    Adj (raw p) (raw q) ↔ Step n (loc p) (loc q) := by
  simpa only [cart_loc] using cart_step (loc_inside p) (loc_inside q)

theorem step_symm {n : ℕ} {p q : P} (hp : Inside n p) (hq : Inside n q)
    (h : Step n p q) : Step n q p := by
  rw [← cart_step hp hq] at h
  rw [← cart_step hq hp]
  unfold Adj at *
  omega

end A403080

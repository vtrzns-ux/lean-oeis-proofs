module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Card
public import Mathlib.Tactic.Ring
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Finset.Range
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Nat.Factorial.BigOperators
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Data.Sym.Sym2

/-!
# OEIS A403080 · 单文件完整证明

Lean 4.36.0 / Mathlib v4.36.0. This file imports only Mathlib.
Source of the conjecture: https://oeis.org/A403080 (Dawid Ryłko).
The complete square-grid version is named A403080.original_statement.
The equivalent unordered-edge version is A403080.Edges.conjecture_edges.
-/

@[expose] public section

-- A403080/Geometry.lean
/-!
# The board and its diagonal lines

The vertices of the board are pairs of indices from 0 to 2n-1.  A line
coordinate is (d,t), with d = row + (2n-1-column), t = min row column.
For d = 0,1,...,4n-2 the lengths are 1,2,...,2n,...,2,1.  All further
lines are empty.  On adjacent lines, position t on the shorter line is
adjacent to positions t and t+1 on the longer line.
-/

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

-- A403080/Lines.lean
/-!
# Matchings along the lines

A tiling is an involutive partner function on the board, written in line
coordinates. Fixing points outside the board makes the extension unique.
A "hole" is a vertex matched to another line by an ordinary grid edge.
-/

namespace A403080

structure Tiling (n : ℕ) where
  mate : P → P
  flip : Function.Involutive mate
  stay : ∀ p, Inside n p → Inside n (mate p)
  step : ∀ p, Inside n p → Step n p (mate p)
  outside : ∀ p, ¬ Inside n p → mate p = p

namespace Tiling
variable {n : ℕ} (M : Tiling n)

theorem ext {M N : Tiling n} (h : ∀ p, M.mate p = N.mate p) : M = N := by
  have he := funext h
  cases M
  cases N
  simp_all

theorem back {p q : P} (h : M.mate p = q) : M.mate q = p := h ▸ M.flip p

def Hole (d t : ℕ) : Prop := (M.mate (d,t)).1 ≠ d
instance (d t : ℕ) : Decidable (M.Hole d t) := inferInstanceAs (Decidable ((M.mate (d,t)).1 ≠ d))

variable {M} {d t : ℕ}

theorem hole_inside (h : M.Hole d t) : t < len n d := by
  by_contra hb
  exact h (congrArg Prod.fst (M.outside (d,t) hb))

theorem hole_across (h : M.Hole d t) :
    Across n d (M.mate (d,t)).1 t (M.mate (d,t)).2 := by
  rcases M.step (d,t) (hole_inside h) with hd | hc
  · exact (h hd.1.symm).elim
  · exact hc

theorem other_hole (h : M.Hole d t) :
    M.Hole (M.mate (d,t)).1 (M.mate (d,t)).2 := by
  unfold Hole
  rw [Prod.mk.eta, M.flip]
  exact Ne.symm h

theorem along (ht : t < len n d) (h : ¬ M.Hole d t) :
    M.mate (d,t) = (d,t+1) ∨ (0 < t ∧ M.mate (d,t) = (d,t-1)) := by
  have hs := M.step (d,t) ht
  have hd : (M.mate (d,t)).1 = d := not_not.mp h
  have he : t+1 = (M.mate (d,t)).2 ∨ (M.mate (d,t)).2+1 = t := by
    rcases hs with hs | hs
    · exact hs.2
    · have := hs.1
      dsimp at this
      omega
  rcases he with ht' | ht'
  · exact Or.inl (Prod.ext hd ht'.symm)
  · exact Or.inr ⟨by omega, Prod.ext hd (show (M.mate (d,t)).2 = t-1 by omega)⟩

/-- Within a run of vertices between holes, the partners are forced,
starting from the left endpoint and alternating along the line. -/
theorem goes_right {a i : ℕ} (ha : a ≤ i) (hi : i < len n d)
    (wall : a = 0 ∨ M.Hole d (a-1))
    (clear : ∀ t, a ≤ t → t ≤ i → ¬M.Hole d t) :
    M.mate (d,i) = (d,i+1) ↔ i%2 = a%2 := by
  induction i, ha using Nat.le_induction with
  | base =>
    refine iff_of_true ?_ rfl
    rcases along hi (clear a le_rfl le_rfl) with h | ⟨h₀,h⟩
    · exact h
    · exact ((wall.resolve_left (by omega)) (congrArg Prod.fst (M.back h))).elim
  | succ i ha ih =>
    have prev := ih (by omega) (fun t h₁ h₂ => clear t h₁ (by omega))
    rcases along hi (clear _ (by omega) le_rfl) with h | ⟨_, h⟩
    · have hn : M.mate (d,i) ≠ (d,i+1) := by
        intro he
        have := (M.back he).symm.trans h
        simp at this
        omega
      have := mt prev.mpr hn
      exact iff_of_true h (by omega)
    · have he : M.mate (d,i+1) = (d,i) := h
      have := prev.mp (M.back he)
      exact iff_of_false (by rw [he]; simp; omega) (by omega)

/-- A maximal interval [a,b) free of holes has even length. -/
theorem interval_even {a b : ℕ} (hab : a ≤ b) (hb : b ≤ len n d)
    (left : a = 0 ∨ M.Hole d (a-1)) (right : b = len n d ∨ M.Hole d b)
    (clear : ∀ t, a ≤ t → t < b → ¬ M.Hole d t) : a%2 = b%2 := by
  by_contra h
  have hend : M.mate (d,b-1) = (d,b) := by
    have h' := (goes_right (i := b-1) (by omega) (by omega) left
      (fun t h₁ h₂ => clear t h₁ (by omega))).mpr (by omega)
    rwa [show b-1+1 = b by omega] at h'
  have hi : Inside n (M.mate (d,b-1)) := M.stay _ (show b-1 < len n d by omega)
  rw [hend] at hi
  have hlo : b < len n d := hi
  exact (right.resolve_left (by omega)) (congrArg Prod.fst (M.back hend))

theorem has_hole (M : Tiling n) (hd : d%2 = 0) (hn : d < 4*n) :
    ∃ t, M.Hole d t := by
  by_contra! h
  have h' := interval_even (M := M) (d := d) (Nat.zero_le _) le_rfl
    (Or.inl rfl) (Or.inl rfl) (fun t _ _ => h t)
  have := even_len hd hn
  omega

theorem before_first (h : M.Hole d t) (hmin : ∀ i, M.Hole d i → t ≤ i) : t%2 = 0 :=
  (interval_even (Nat.zero_le t) (hole_inside h).le (Or.inl rfl) (Or.inr h)
    (fun i _ hi hu => (Nat.not_le.mpr hi) (hmin i hu))).symm

theorem after_last (h : M.Hole d t) (hmax : ∀ i, M.Hole d i → i ≤ t) :
    (t+1)%2 = len n d % 2 :=
  interval_even (Nat.succ_le_of_lt (hole_inside h)) le_rfl (Or.inr h) (Or.inl rfl)
    (fun i hi _ hu => (Nat.not_le.mpr hi) (hmax i hu))

theorem second_hole (hd : d%2 = 1) (h : M.Hole d t) : ∃ u, M.Hole d u ∧ u ≠ t := by
  by_contra! hn
  have h₀ := before_first h (fun i hi => (hn i hi).ge)
  have h₁ := after_last h (fun i hi => (hn i hi).le)
  have := odd_len n hd
  omega

/-- In a saturated tiling each odd-length line has just one hole. -/
def Tight (M : Tiling n) : Prop :=
  ∀ {d t u}, d % 2 = 0 → M.Hole d t → M.Hole d u → t = u

theorem Tight.pos_even (hM : M.Tight) (hd : d%2 = 0) (h : M.Hole d t) : t%2 = 0 :=
  before_first h (fun _ h' => (hM hd h h').le)

/-- Fixing every cross-line pair determines all remaining partners. -/
theorem eq_of_cross {N : Tiling n}
    (hM : ∀ d t, M.Hole d t → M.mate (d,t) = N.mate (d,t))
    (hN : ∀ d t, N.Hole d t → N.mate (d,t) = M.mate (d,t)) : M = N := by
  apply ext
  rintro ⟨d,t⟩
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    by_cases ht : t < len n d
    · by_cases hm : M.Hole d t
      · exact hM d t hm
      by_cases hn : N.Hole d t
      · exact (hN d t hn).symm
      rcases along ht hm with h | ⟨h₀,h⟩
      · rcases along ht hn with h' | ⟨h₀,h'⟩
        · exact h.trans h'.symm
        · have hb := (ih (t-1) (by omega)).trans (N.back h')
          exact (M.back hb).trans h'.symm
      · have hb := (ih (t-1) (by omega)).symm.trans (M.back h)
        exact h.trans (N.back hb).symm
    · exact (M.outside (d,t) ht).trans (N.outside (d,t) ht).symm

end Tiling
end A403080

-- A403080/Counting.lean
/-! # Exactly one representative per edge, and the equality case of the bound -/

namespace A403080
open Finset

def points (n : ℕ) : Finset P := univ.image (@loc n)

@[simp] theorem mem_points {p : P} {n : ℕ} : p ∈ points n ↔ Inside n p := by
  rw [points, mem_image]
  constructor
  · rintro ⟨x, _, rfl⟩
    exact loc_inside x
  · exact fun h => ⟨cell p h, mem_univ _, loc_cell p h⟩

theorem card_points (n : ℕ) : (points n).card = 2*n * (2*n) := by
  rw [points, card_image_of_injective _ loc_inj]
  simp [Square]

namespace Tiling
variable {n : ℕ} (M : Tiling n)

/-- Count a diagonal edge at its smaller position. -/
def starts : Finset P := (points n).filter fun p =>
  p.1 = (M.mate p).1 ∧ p.2+1 = (M.mate p).2

/-- Count a grid edge at its endpoint on the odd-length line. -/
def exits : Finset P := (points n).filter fun p =>
  p.1%2 = 0 ∧ (M.mate p).1 ≠ p.1

theorem mem_exits {d t : ℕ} : (d,t) ∈ M.exits ↔ d%2 = 0 ∧ M.Hole d t := by
  rw [exits, mem_filter, mem_points]
  exact ⟨fun h => h.2, fun h => ⟨hole_inside h.2, h⟩⟩

private def reps : Finset P := M.starts ∪ M.exits

private theorem chosen (p : P) (hp : Inside n p) :
    p ∈ M.reps ↔ M.mate p ∉ M.reps := by
  have hq := M.stay p hp
  simp only [reps, starts, exits, mem_union, mem_filter, mem_points, hp, hq,
    true_and, M.flip p]
  rcases M.step p hp with h | h
  · omega
  · have := h.1
    omega

private theorem cover : M.reps ∪ M.reps.image M.mate = points n := by
  ext p
  rw [mem_union, mem_image, mem_points]
  have hin : ∀ q, q ∈ M.reps → Inside n q := by
    intro q h
    simp only [reps, starts, exits, mem_union, mem_filter, mem_points] at h
    exact h.elim And.left And.left
  constructor
  · rintro (h | ⟨q, hq, rfl⟩)
    · exact hin _ h
    · exact M.stay q (hin _ hq)
  · intro hp
    by_cases h : p ∈ M.reps
    · exact Or.inl h
    · exact Or.inr ⟨M.mate p, not_not.mp (mt (M.chosen p hp).mpr h), M.flip p⟩

private theorem disjoint_reps : Disjoint M.reps (M.reps.image M.mate) := by
  apply disjoint_left.mpr
  intro p h h'
  obtain ⟨q,hq,rfl⟩ := mem_image.mp h'
  have hq' : Inside n q := by
    simp only [reps, starts, exits, mem_union, mem_filter, mem_points] at hq
    exact hq.elim And.left And.left
  exact (M.chosen _ hq').mp hq h

theorem edge_total : M.starts.card + M.exits.card = 2*n*n := by
  have hu : Disjoint M.starts M.exits := by
    apply disjoint_left.mpr
    intro p ha hb
    exact (mem_filter.mp hb).2.2 (mem_filter.mp ha).2.1.symm
  have h := congrArg Finset.card M.cover
  rw [card_union_of_disjoint M.disjoint_reps, card_image_of_injective _ M.flip.injective,
      card_points, reps, card_union_of_disjoint hu,
      show 2*n*(2*n) = 2*(2*n*n) by ring] at h
  omega

theorem exits_image : M.exits.image (fun p => p.1/2) = range (2*n) := by
  ext i
  rw [mem_image, mem_range]
  constructor
  · rintro ⟨⟨d,t⟩, h, rfl⟩
    obtain ⟨_,ht⟩ := M.mem_exits.mp h
    have := line_bound (hole_inside ht)
    dsimp
    omega
  · intro hi
    obtain ⟨t,ht⟩ := M.has_hole (d := 2*i) (by omega) (by omega)
    exact ⟨(2*i,t), M.mem_exits.mpr ⟨by omega, ht⟩, by dsimp; omega⟩

private theorem exits_tight : M.exits.card = 2*n ↔ M.Tight := by
  have h := congrArg Finset.card M.exits_image
  rw [card_range] at h
  rw [← h, eq_comm, card_image_iff]
  constructor
  · intro hin d t u hd ht hu
    have he : (d,t) = (d,u) :=
      hin (M.mem_exits.mpr ⟨hd,ht⟩) (M.mem_exits.mpr ⟨hd,hu⟩) rfl
    exact congrArg Prod.snd he
  · rintro hM ⟨d,t⟩ ht ⟨e,u⟩ hu he
    obtain ⟨hd,ht'⟩ := M.mem_exits.mp ht
    obtain ⟨he',hu'⟩ := M.mem_exits.mp hu
    dsimp at he
    obtain rfl : d = e := by omega
    exact Prod.ext rfl (hM hd ht' hu')

private theorem total_eq (n : ℕ) : 2*(n*(n-1)) + 2*n = 2*n*n := by
  cases n with
  | zero => rfl
  | succ n => rw [Nat.succ_sub_one]; ring

theorem upper_bound : M.starts.card ≤ 2*(n*(n-1)) := by
  have he : 2*n ≤ M.exits.card := by
    simpa only [M.exits_image, card_range] using
      (card_image_le (s := M.exits) (f := fun p => p.1/2))
  have := M.edge_total
  have := total_eq n
  omega

theorem max_iff : M.starts.card = 2*(n*(n-1)) ↔ M.Tight := by
  rw [← exits_tight]
  have := M.edge_total
  have := total_eq n
  omega

end Tiling
end A403080

-- A403080/Blocks.lean
/-!
# Forced groups of three consecutive lines

Each pair of lines 4r and 4r+2 sends its unique hole to line 4r+1.
The order of the two target positions records which line hits which one.
-/

namespace A403080

/-- The smaller of the two target positions is even, and the larger is odd.
Position indices on a line begin at zero. -/
def Valid (L : ℕ) (z : P) : Prop :=
  z.1 < L ∧ z.2 < L ∧
   ((z.1 < z.2 ∧ z.1%2 = 0 ∧ z.2%2 = 1) ∨
    (z.2 < z.1 ∧ z.2%2 = 0 ∧ z.1%2 = 1))

/-- The unique even position on a neighboring odd-length line that can
be matched to x. Round down on a shorter neighbor, up on a longer one. -/
def port (n c d x : ℕ) : ℕ :=
  if len n d < len n c then 2*(x/2) else 2*((x+1)/2)

theorem port_ok {n c d x : ℕ} (hd : 0 < len n d) (hx : x < len n c)
    (hc : c%2 = 1) (h : c+1 = d ∨ d+1 = c) :
    port n c d x < len n d ∧ port n c d x % 2 = 0 ∧ Across n c d x (port n c d x) := by
  have := lengths_next (by omega : 0 < len n c) hd h
  have := odd_len n hc
  unfold port Across
  split <;> omega

namespace Tiling
variable {n : ℕ} {M N : Tiling n} {d c t x y r : ℕ}

/-- z.1 is the position on the middle line matched towards 4r;
z.2 is the position matched towards 4r+2. -/
def Hits (M : Tiling n) (r : ℕ) (z : P) : Prop :=
  (M.mate (4*r+1,z.1)).1 = 4*r ∧ (M.mate (4*r+1,z.2)).1 = 4*r+2

theorem Tight.at_target (hM : M.Tight) (hd : d%2 = 0) (hc : c ≠ d)
    (hx : (M.mate (c,x)).1 = d) : M.mate (c,x) = (d, port n c d x) := by
  have h : M.Hole c x := fun he => hc (he.symm.trans hx)
  have h₁ := hole_across h
  have h₂ := other_hole h
  rw [hx] at h₁ h₂
  have he := hM.pos_even hd h₂
  apply Prod.ext hx
  change (M.mate (c,x)).2 = port n c d x
  unfold port
  unfold Across at h₁
  split <;> split at h₁ <;> omega

theorem Tight.only_one (hM : M.Tight) (hd : d%2 = 0) {c' : ℕ}
    (hc : c ≠ d) (hc' : c' ≠ d)
    (hx : (M.mate (c,x)).1 = d) (hy : (M.mate (c',y)).1 = d) : (c,x) = (c',y) := by
  have hx' := other_hole (M := M) (d := c) (t := x) (fun he => hc (he.symm.trans hx))
  have hy' := other_hole (M := M) (d := c') (t := y) (fun he => hc' (he.symm.trans hy))
  rw [hx] at hx'
  rw [hy] at hy'
  exact M.flip.injective (Prod.ext (hx.trans hy.symm) (hM hd hx' hy'))

theorem Tight.two_sides (hM : M.Tight) (hd : d%2 = 0) (h : M.Hole d t) :
    ∃ c x y, (d+1 = c ∨ c+1 = d) ∧ (M.mate (c,x)).1 = d ∧
      ((M.mate (c,y)).1+1 = c ∨ c+1 = (M.mate (c,y)).1) ∧ (M.mate (c,y)).1 ≠ d := by
  obtain ⟨c,x,hcx⟩ : ∃ c x, M.mate (d,t) = (c,x) :=
    ⟨(M.mate (d,t)).1,(M.mate (d,t)).2,rfl⟩
  have hstep := (hole_across h).1
  rw [hcx] at hstep
  dsimp at hstep
  have hx : (M.mate (c,x)).1 = d := congrArg Prod.fst (M.back hcx)
  have hu : M.Hole c x := fun he => by omega
  obtain ⟨y,hy,hyx⟩ := second_hole (by omega) hu
  have hy' := (hole_across hy).1
  refine ⟨c,x,y,hstep,hx,by omega,?_⟩
  intro he
  exact hyx (congrArg Prod.snd (hM.only_one hd (by omega) (by omega) he hx))

/-- Starting at the outermost line forces the pairing of consecutive
odd-length lines. A pairing backwards would reuse a previous line. -/
theorem Tight.block (hM : M.Tight) (hr : r < n) : ∃ z, M.Hits r z := by
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    obtain ⟨t,ht⟩ := M.has_hole (d := 4*r) (by omega) (by omega)
    obtain ⟨c,x,y,hc,hx,hy,hne⟩ := hM.two_sides (by omega) ht
    have hc' : c = 4*r+1 := by
      by_contra h
      obtain ⟨z,_,hz⟩ := ih (r-1) (by omega) (by omega)
      have hh : (M.mate (c,y)).1 = 4*(r-1)+2 := by omega
      have hbad := hM.only_one (by omega) (by omega) (by omega) hh hz
      have := congrArg Prod.fst hbad
      dsimp at this
      omega
    subst c
    exact ⟨(x,y),hx,show (M.mate (4*r+1,y)).1 = 4*r+2 by omega⟩

theorem Tight.hits_unique (hM : M.Tight) {z w : P} (hz : M.Hits r z) (hw : M.Hits r w) :
    z = w := by
  apply Prod.ext
  · have he := hM.only_one (by omega) (by omega) (by omega) hz.1 hw.1
    exact (Prod.mk.inj he).2
  · have he := hM.only_one (by omega) (by omega) (by omega) hz.2 hw.2
    exact (Prod.mk.inj he).2

private theorem two_valid (hd : d%2 = 1) (hx : M.Hole d x) (hy : M.Hole d y)
    (hne : x ≠ y) (ht : ∀ t, M.Hole d t → t = x ∨ t = y) : Valid (len n d) (x,y) := by
  refine ⟨hole_inside hx,hole_inside hy,?_⟩
  have := odd_len n hd
  dsimp
  rcases lt_or_gt_of_ne hne with h | h
  · have h₁ := before_first hx (fun t hu => by have := ht t hu; omega)
    have h₂ := after_last hy (fun t hu => by have := ht t hu; omega)
    omega
  · have h₁ := before_first hy (fun t hu => by have := ht t hu; omega)
    have h₂ := after_last hx (fun t hu => by have := ht t hu; omega)
    omega

theorem Tight.valid (hM : M.Tight) {z : P} (hz : M.Hits r z) :
    Valid (len n (4*r+1)) z := by
  rcases z with ⟨x,y⟩
  obtain ⟨hx,hy⟩ := hz
  dsimp at hx hy
  apply two_valid (M := M) (by omega) (fun he => by omega) (fun he => by omega)
  · intro h
    subst y
    omega
  · intro t ht
    have ha := (hole_across ht).1
    rcases ha with ha | ha
    · right
      have hm : (M.mate (4*r+1,t)).1 = 4*r+2 := by omega
      exact congrArg Prod.snd (hM.only_one (by omega) (by omega) (by omega) hm hy)
    · left
      have hm : (M.mate (4*r+1,t)).1 = 4*r := by omega
      exact congrArg Prod.snd (hM.only_one (by omega) (by omega) (by omega) hm hx)

private theorem agree_one (hM : M.Tight) (hN : N.Tight) (hd : d%2 = 0)
    (hc : c ≠ d) (ht : M.Hole d t) (hx : (M.mate (c,x)).1 = d)
    (hx' : (N.mate (c,x)).1 = d) : M.mate (d,t) = N.mate (d,t) := by
  have hm := M.back (hM.at_target hd hc hx)
  have hn := N.back (hN.at_target hd hc hx')
  have he : M.Hole d (port n c d x) := by
    unfold Hole
    rw [hm]
    exact hc
  rw [hM hd ht he, hm, hn]

private theorem agree_even (hM : M.Tight) (hN : N.Tight)
    (hs : ∀ r < n, ∃ z, M.Hits r z ∧ N.Hits r z)
    (hd : d%2 = 0) (ht : M.Hole d t) : M.mate (d,t) = N.mate (d,t) := by
  have := line_bound (hole_inside ht)
  obtain ⟨z,hz,hw⟩ := hs (d/4) (by omega)
  rcases (show d = 4*(d/4) ∨ d = 4*(d/4)+2 by omega) with h | h
  · exact agree_one hM hN hd (by omega) ht (hz.1.trans h.symm) (hw.1.trans h.symm)
  · exact agree_one hM hN hd (by omega) ht (hz.2.trans h.symm) (hw.2.trans h.symm)

private theorem agree (hM : M.Tight) (hN : N.Tight)
    (hs : ∀ r < n, ∃ z, M.Hits r z ∧ N.Hits r z)
    (d t : ℕ) (ht : M.Hole d t) : M.mate (d,t) = N.mate (d,t) := by
  by_cases hd : d%2 = 0
  · exact agree_even hM hN hs hd ht
  · have := (hole_across ht).1
    have he := agree_even hM hN hs (by omega) (other_hole ht)
    rw [Prod.mk.eta, M.flip] at he
    exact (N.back he.symm).symm

theorem Tight.determined (hM : M.Tight) (hN : N.Tight)
    (hs : ∀ r < n, ∃ z, M.Hits r z ∧ N.Hits r z) : M = N := by
  apply eq_of_cross (agree hM hN hs)
  apply agree hN hM
  intro r hr
  obtain ⟨z,h₁,h₂⟩ := hs r hr
  exact ⟨z,h₂,h₁⟩

end Tiling
end A403080

-- A403080/Fill.lean
/-! # Pair consecutive positions in the gaps between the chosen holes -/

namespace A403080

def jump (first t : ℕ) : ℕ := if t%2 = first then t+1 else t-1

def single (a t : ℕ) : ℕ := if t < a then jump 0 t else jump 1 t

def doubleGap (z : P) (t : ℕ) : ℕ :=
  if (z.1 < t ∧ t < z.2) ∨ (z.2 < t ∧ t < z.1) then jump 1 t else jump 0 t

def Consecutive (t u : ℕ) : Prop := t+1 = u ∨ u+1 = t

theorem jump_ok {t L : ℕ} (he : L%2 = 0) (ht : t < L) :
    jump 0 t < L ∧ Consecutive t (jump 0 t) ∧ jump 0 (jump 0 t) = t := by
  unfold Consecutive jump
  split_ifs <;> omega

theorem single_ok {a t L : ℕ} (ho : L%2 = 1) (ha : a < L) (he : a%2 = 0)
    (ht : t < L) (hne : t ≠ a) :
    single a t < L ∧ single a t ≠ a ∧ Consecutive t (single a t) ∧
    single a (single a t) = t := by
  unfold Consecutive single jump
  split_ifs <;> omega

set_option maxHeartbeats 800000 in
theorem double_ok {z : P} {t L : ℕ} (he : L%2 = 0) (hz : Valid L z)
    (ht : t < L) (hx : t ≠ z.1) (hy : t ≠ z.2) :
    doubleGap z t < L ∧ doubleGap z t ≠ z.1 ∧ doubleGap z t ≠ z.2 ∧
    Consecutive t (doubleGap z t) ∧ doubleGap z (doubleGap z t) = t := by
  unfold Valid at hz
  unfold Consecutive doubleGap jump
  split_ifs <;> omega

/-- A plan specifies the two positions on each of the n middle lines.
Only the values at r < n are used in the construction. -/
structure Plan (n : ℕ) where
  pair : ℕ → P
  ok : ∀ r, r < n → Valid (len n (4*r+1)) (pair r)

namespace Plan
variable {n r t : ℕ} (S : Plan n)

def left (r : ℕ) : ℕ := port n (4*r+1) (4*r) (S.pair r).1
def right (r : ℕ) : ℕ := port n (4*r+1) (4*r+2) (S.pair r).2

theorem left_ok (hr : r < n) :
    S.left r < len n (4*r) ∧ S.left r % 2 = 0 ∧
    Across n (4*r+1) (4*r) (S.pair r).1 (S.left r) :=
  port_ok (by unfold len; omega) (S.ok r hr).1 (by omega) (by omega)

theorem right_ok (hr : r < n) :
    S.right r < len n (4*r+2) ∧ S.right r % 2 = 0 ∧
    Across n (4*r+1) (4*r+2) (S.pair r).2 (S.right r) :=
  port_ok (by unfold len; omega) (S.ok r hr).2.1 (by omega) (by omega)

theorem distinct (hr : r < n) : (S.pair r).1 ≠ (S.pair r).2 := by
  have := (S.ok r hr).2.2
  omega

/-- The fourth line in each group has no holes. In the last group
this line is empty. -/
def act (d t : ℕ) : P :=
  let r := d/4
  let z := S.pair r
  if d%4 = 0 then
    if t = S.left r then (4*r+1,z.1) else (d,single (S.left r) t)
  else if d%4 = 1 then
    if t = z.1 then (4*r,S.left r)
    else if t = z.2 then (4*r+2,S.right r)
    else (d,doubleGap z t)
  else if d%4 = 2 then
    if t = S.right r then (4*r+1,z.2) else (d,single (S.right r) t)
  else (d,jump 0 t)

def f (p : P) : P := if Inside n p then S.act p.1 p.2 else p

theorem at_left (ht : t < len n (4*r)) : S.f (4*r,t) =
    if t = S.left r then (4*r+1,(S.pair r).1) else (4*r,single (S.left r) t) := by
  rw [f, ite_eq_left (show Inside n (4*r,t) from ht)]
  simp only [act, show 4*r/4 = r by omega, show 4*r%4 = 0 by omega, ite_true]

theorem at_center (ht : t < len n (4*r+1)) : S.f (4*r+1,t) =
    if t = (S.pair r).1 then (4*r,S.left r)
    else if t = (S.pair r).2 then (4*r+2,S.right r)
    else (4*r+1,doubleGap (S.pair r) t) := by
  rw [f, ite_eq_left (show Inside n (4*r+1,t) from ht)]
  simp only [act, show (4*r+1)/4 = r by omega, show (4*r+1)%4 = 1 by omega,
    ite_true, Nat.one_ne_zero, ite_false]

theorem at_right (ht : t < len n (4*r+2)) : S.f (4*r+2,t) =
    if t = S.right r then (4*r+1,(S.pair r).2) else (4*r+2,single (S.right r) t) := by
  rw [f, ite_eq_left (show Inside n (4*r+2,t) from ht)]
  simp only [act, show (4*r+2)/4 = r by omega, show (4*r+2)%4 = 2 by omega,
    ite_true, show (2:ℕ) ≠ 0 by decide, show (2:ℕ) ≠ 1 by decide, ite_false]

theorem at_plain (ht : t < len n (4*r+3)) : S.f (4*r+3,t) = (4*r+3,jump 0 t) := by
  rw [f, ite_eq_left (show Inside n (4*r+3,t) from ht)]
  simp only [act, show (4*r+3)%4 = 3 by omega, show (3:ℕ) ≠ 0 by decide,
    show (3:ℕ) ≠ 1 by decide, show (3:ℕ) ≠ 2 by decide, ite_false]

end Plan
end A403080

-- A403080/Construction.lean
/-! # Every valid list of position pairs gives a saturated matching -/

namespace A403080

private theorem four_lines {n d t : ℕ} (ht : t < len n d) :
    ∃ r, r < n ∧ (d = 4*r ∨ d = 4*r+1 ∨ d = 4*r+2 ∨ d = 4*r+3) := by
  have := line_bound ht
  exact ⟨d/4, by omega, by omega⟩

namespace Plan
variable {n r d t u : ℕ} (S : Plan n)

private def Good (p : P) : Prop :=
  Inside n (S.f p) ∧ Step n p (S.f p) ∧ S.f (S.f p) = p

private theorem both {p q : P} (hp : Inside n p) (hq : Inside n q)
    (h : Step n p q) (h₁ : S.f p = q) (h₂ : S.f q = p) : S.Good p ∧ S.Good q := by
  constructor
  · rw [Good,h₁]
    exact ⟨hq,h,h₂⟩
  · rw [Good,h₂]
    exact ⟨hp,step_symm hp hq h,h₁⟩

private theorem within (hu : u < len n d) (h : Consecutive t u)
    (h₁ : S.f (d,t) = (d,u)) (h₂ : S.f (d,u) = (d,t)) : S.Good (d,t) := by
  rw [Good,h₁]
  exact ⟨hu,Or.inl ⟨rfl,h⟩,h₂⟩

theorem center_left (hr : r < n) :
    S.f (4*r+1,(S.pair r).1) = (4*r,S.left r) := by
  rw [S.at_center (S.ok r hr).1, ite_eq_left rfl]

theorem center_right (hr : r < n) :
    S.f (4*r+1,(S.pair r).2) = (4*r+2,S.right r) := by
  rw [S.at_center (S.ok r hr).2.1, ite_eq_right (S.distinct hr).symm, ite_eq_left rfl]

private theorem link_left (hr : r < n) :
    S.Good (4*r+1,(S.pair r).1) ∧ S.Good (4*r,S.left r) := by
  obtain ⟨ha,_,h⟩ := S.left_ok hr
  refine S.both (p := (4*r+1,(S.pair r).1)) (q := (4*r,S.left r))
    (S.ok r hr).1 ha (Or.inr h) (S.center_left hr) ?_
  rw [S.at_left ha, ite_eq_left rfl]

private theorem link_right (hr : r < n) :
    S.Good (4*r+1,(S.pair r).2) ∧ S.Good (4*r+2,S.right r) := by
  obtain ⟨ha,_,h⟩ := S.right_ok hr
  refine S.both (p := (4*r+1,(S.pair r).2)) (q := (4*r+2,S.right r))
    (S.ok r hr).2.1 ha (Or.inr h) (S.center_right hr) ?_
  rw [S.at_right ha, ite_eq_left rfl]

private theorem good_left (hr : r < n) (ht : t < len n (4*r)) : S.Good (4*r,t) := by
  by_cases h : t = S.left r
  · subst t
    exact (S.link_left hr).2
  obtain ⟨ha,he,_⟩ := S.left_ok hr
  obtain ⟨hu,hn,hc,hb⟩ := single_ok (even_len (by omega) (by omega)) ha he ht h
  apply S.within hu hc
  · rw [S.at_left ht, ite_eq_right h]
  · rw [S.at_left hu, ite_eq_right hn, hb]

private theorem good_right (hr : r < n) (ht : t < len n (4*r+2)) : S.Good (4*r+2,t) := by
  by_cases h : t = S.right r
  · subst t
    exact (S.link_right hr).2
  obtain ⟨ha,he,_⟩ := S.right_ok hr
  obtain ⟨hu,hn,hc,hb⟩ := single_ok (even_len (by omega) (by omega)) ha he ht h
  apply S.within hu hc
  · rw [S.at_right ht, ite_eq_right h]
  · rw [S.at_right hu, ite_eq_right hn, hb]

private theorem good_center (hr : r < n) (ht : t < len n (4*r+1)) : S.Good (4*r+1,t) := by
  by_cases hx : t = (S.pair r).1
  · subst t
    exact (S.link_left hr).1
  by_cases hy : t = (S.pair r).2
  · subst t
    exact (S.link_right hr).1
  obtain ⟨hu,h₁,h₂,hc,hb⟩ := double_ok (odd_len n (by omega)) (S.ok r hr) ht hx hy
  apply S.within hu hc
  · rw [S.at_center ht, ite_eq_right hx, ite_eq_right hy]
  · rw [S.at_center hu, ite_eq_right h₁, ite_eq_right h₂, hb]

private theorem good_plain (ht : t < len n (4*r+3)) : S.Good (4*r+3,t) := by
  obtain ⟨hu,hc,hb⟩ := jump_ok (odd_len n (by omega)) ht
  apply S.within hu hc (S.at_plain ht)
  rw [S.at_plain hu,hb]

private theorem good (p : P) (hp : Inside n p) : S.Good p := by
  obtain ⟨d,t⟩ := p
  change t < len n d at hp
  obtain ⟨r, hr, rfl | rfl | rfl | rfl⟩ := four_lines hp
  · exact S.good_left hr hp
  · exact S.good_center hr hp
  · exact S.good_right hr hp
  · exact S.good_plain hp

def tiling : Tiling n where
  mate := S.f
  flip := by
    intro p
    by_cases hp : Inside n p
    · exact (S.good p hp).2.2
    · have he : S.f p = p := ite_eq_right hp
      rw [he,he]
  stay p hp := by exact (S.good p hp).1
  step p hp := by exact (S.good p hp).2.1
  outside _ hp := ite_eq_right hp

theorem hits (hr : r < n) : S.tiling.Hits r (S.pair r) :=
  ⟨congrArg Prod.fst (S.center_left hr), congrArg Prod.fst (S.center_right hr)⟩

theorem tight : S.tiling.Tight := by
  intro d t u hd ht hu
  have h₁ := Tiling.hole_inside ht
  have h₂ := Tiling.hole_inside hu
  change (S.f (d,t)).1 ≠ d at ht
  change (S.f (d,u)).1 ≠ d at hu
  obtain ⟨r,_,rfl | rfl | rfl | rfl⟩ := four_lines h₁
  · rw [S.at_left h₁] at ht
    rw [S.at_left h₂] at hu
    split at ht <;> split at hu <;> simp_all
  · omega
  · rw [S.at_right h₁] at ht
    rw [S.at_right h₂] at hu
    split at ht <;> split at hu <;> simp_all
  · omega

end Plan
end A403080

-- A403080/Bijection.lean
/-!
# Bijection with independent choices on the middle lines

There are j(j+1) choices for a line of length 2j. A pair (a,b) with
0 ≤ a ≤ j and 0 ≤ b < j maps to (2a,2b+1) when a ≤ b, and to (2a-1,2b)
when a > b. The inverse is (⌈x/2⌉, ⌊y/2⌋).
-/

namespace A403080

abbrev Choice (j : ℕ) := Fin (j+1) × Fin j

def mark {j : ℕ} (v : Choice j) : P :=
  if v.1.val ≤ v.2.val then (2*v.1.val,2*v.2.val+1) else (2*v.1.val-1,2*v.2.val)

theorem mark_valid {j : ℕ} (v : Choice j) : Valid (2*j) (mark v) := by
  unfold mark Valid
  split <;> dsimp <;> omega

theorem read_mark {j : ℕ} (v : Choice j) :
    (((mark v).1+1)/2, (mark v).2/2) = (v.1.val, v.2.val) := by
  unfold mark
  split <;> apply Prod.ext <;> dsimp <;> omega

theorem mark_injective (j : ℕ) : Function.Injective (@mark j) := by
  intro a b h
  have he : (a.1.val,a.2.val) = (b.1.val,b.2.val) := by
    rw [← read_mark a, ← read_mark b,h]
  exact Prod.ext (Fin.ext (Prod.mk.inj he).1) (Fin.ext (Prod.mk.inj he).2)

theorem mark_surjective {j : ℕ} {z : P} (hz : Valid (2*j) z) :
    ∃ v : Choice j, mark v = z := by
  unfold Valid at hz
  refine ⟨(⟨(z.1+1)/2,by omega⟩,⟨z.2/2,by omega⟩),?_⟩
  unfold mark
  dsimp
  split <;> apply Prod.ext <;> dsimp <;> omega

def width (n r : ℕ) : ℕ := len n (4*r+1) / 2

theorem double_width (n r : ℕ) : 2 * width n r = len n (4*r+1) := by
  have := odd_len n (d := 4*r+1) (by omega)
  unfold width
  omega

/-- A tuple with a single independent choice at each group of three lines. -/
abbrev Code (n : ℕ) := ∀ r : Fin n, Choice (width n r.val)
abbrev Saturated (n : ℕ) := {M : Tiling n // M.Tight}

variable {n : ℕ}

def layout (a : Code n) : Plan n where
  pair r := if h : r < n then mark (a ⟨r,h⟩) else (0,0)
  ok r h := by
    rw [dite_eq_left h]
    have ha := mark_valid (a ⟨r,h⟩)
    simpa only [double_width] using ha

theorem layout_pair (a : Code n) (r : Fin n) :
    (layout a).pair r.val = mark (a r) := by
  simp [layout,r.isLt]

def build (a : Code n) : Saturated n := ⟨(layout a).tiling,(layout a).tight⟩

theorem build_hits (a : Code n) (r : Fin n) :
    (build a).val.Hits r.val (mark (a r)) := by
  rw [← layout_pair a r]
  exact (layout a).hits r.isLt

theorem build_injective (n : ℕ) : Function.Injective (@build n) := by
  intro a b h
  funext r
  have ha := build_hits a r
  rw [h] at ha
  exact mark_injective _ (Tiling.Tight.hits_unique (build b).property ha (build_hits b r))

theorem build_surjective (n : ℕ) : Function.Surjective (@build n) := by
  intro M
  have choices (r : Fin n) : ∃ v : Choice (width n r.val), M.val.Hits r.val (mark v) := by
    obtain ⟨z,hz⟩ := Tiling.Tight.block M.property r.isLt
    have hv := Tiling.Tight.valid M.property hz
    rw [← double_width] at hv
    obtain ⟨v,hv⟩ := mark_surjective hv
    exact ⟨v,by rw [hv]; exact hz⟩
  let a : Code n := fun r => Classical.choose (choices r)
  refine ⟨a,Subtype.ext (Tiling.Tight.determined (build a).property M.property ?_)⟩
  intro r hr
  exact ⟨mark (a ⟨r,hr⟩), build_hits a ⟨r,hr⟩, Classical.choose_spec (choices ⟨r,hr⟩)⟩

noncomputable def codeEquiv (n : ℕ) : Code n ≃ Saturated n :=
  Equiv.ofBijective build ⟨build_injective n, build_surjective n⟩

end A403080

-- A403080/Grid.lean
/-!
# Original square-grid matchings

A perfect matching on the 2n × 2n board is represented by the function
sending each vertex to its partner. The adjacency test is irreflexive.
Thus there are no loops and the involution groups all vertices into
two-element sets. No ordering or orientation of edges is counted.
-/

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

-- A403080/Product.lean
/-! # Multiplying the numbers of choices gives a product of two factorials -/

namespace A403080
open Finset

def factor (n r : ℕ) : ℕ := (width n r + 1) * width n r

theorem card_code (n : ℕ) : Nat.card (Code n) = ∏ r ∈ range n, factor n r := by
  rw [Nat.card_eq_fintype_card, Fintype.card_pi, ← Fin.prod_univ_eq_prod_range]
  apply prod_congr rfl
  intro i _
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  rfl

private def pairFactor (i : ℕ) := (2*i+2)*(2*i+1)

private theorem factorial_pairs (k : ℕ) :
    (∏ i ∈ range k, pairFactor i) = (2*k).factorial := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [prod_range_succ, ih, show 2*(k+1) = 2*k+1+1 by omega,
        Nat.factorial_succ (2*k+1), Nat.factorial_succ (2*k)]
    unfold pairFactor
    ring

theorem width_first {n i : ℕ} (hi : i < n/2) : width n i = 2*i+1 := by
  unfold width len
  omega

theorem width_second {n i : ℕ} (hi : i < n-n/2) :
    width n (n/2+i) = 2*(n-n/2-1-i)+1 := by
  unfold width len
  omega

private theorem left_prod (n : ℕ) :
    (∏ i ∈ range (n/2), factor n i) = (2*(n/2)).factorial := by
  rw [← factorial_pairs]
  apply prod_congr rfl
  intro i hi
  unfold factor pairFactor
  rw [width_first (mem_range.mp hi)]

private theorem right_prod (n : ℕ) :
    (∏ i ∈ range (n-n/2), factor n (n/2+i)) = (2*(n-n/2)).factorial := by
  rw [← factorial_pairs, ← prod_range_reflect pairFactor]
  apply prod_congr rfl
  intro i hi
  unfold factor pairFactor
  rw [width_second (mem_range.mp hi)]

theorem card_factorials (n : ℕ) :
    Nat.card (Code n) = (2*(n/2)).factorial * (2*(n-n/2)).factorial := by
  rw [card_code]
  have h := prod_range_add (factor n) (n/2) (n-n/2)
  rw [show n/2+(n-n/2) = n by omega, left_prod, right_prod] at h
  exact h

theorem card_cases (n : ℕ) :
    Nat.card (Code n) =
      if n%2 = 0 then n.factorial^2 else (n-1).factorial*(n+1).factorial := by
  rw [card_factorials]
  split
  · rw [show 2*(n/2) = n by omega, show 2*(n-n/2) = n by omega, pow_two]
  · rw [show 2*(n/2) = n-1 by omega, show 2*(n-n/2) = n+1 by omega]

end A403080

-- A403080.lean
/-!
# OEIS A403080 — the top coefficient for the 2n × 2n triangular grid

The conjecture of Dawid Ryłko in https://oeis.org/A403080 states the two
values of T(n,n(n-1)) below. See "original_statement" for a version whose
statement does not depend on any locally defined notion of matching.
-/

namespace A403080

/-- The maximum is attained for every n, including the empty board. -/
theorem T_factorials (n : ℕ) : T n (n*(n-1)) =
    (2*(n/2)).factorial * (2*(n-n/2)).factorial := by
  exact (Nat.card_congr (classification n)).symm.trans (card_factorials n)

theorem top_nonempty (n : ℕ) : Nonempty (Family n (n*(n-1))) := by
  apply (Nat.card_pos_iff.mp _).1
  change 0 < T n (n*(n-1))
  rw [T_factorials]
  exact Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)

theorem maximum (n : ℕ) :
    (∃ f : Square n → Square n, Perfect f ∧ diagonals f = 2*(n*(n-1))) ∧
    (∀ f : Square n → Square n, Perfect f → diagonals f ≤ 2*(n*(n-1))) := by
  obtain ⟨f⟩ := top_nonempty n
  exact ⟨⟨f.val,f.property⟩, fun _ h => grid_upper_bound h⟩

/-- The conjecture. No lower bound or upper cutoff for n is imposed. -/
theorem conjecture (n : ℕ) : T n (n*(n-1)) =
    if n%2 = 0 then n.factorial^2 else (n-1).factorial*(n+1).factorial :=
  (Nat.card_congr (classification n)).symm.trans (card_cases n)

theorem even_case {n : ℕ} (hn : Even n) : T n (n*(n-1)) = n.factorial^2 := by
  rw [conjecture,ite_eq_left (Nat.even_iff.mp hn)]

theorem odd_case {n : ℕ} (hn : Odd n) :
    T n (n*(n-1)) = (n-1).factorial*(n+1).factorial := by
  have := Nat.odd_iff.mp hn
  rw [conjecture,ite_eq_right (by omega)]

/-- Expand the board, its six allowed neighbor displacements, the involution,
and the count of diagonal edges directly in the theorem statement. -/
theorem original_statement (n : ℕ) :
    Nat.card {f : (Fin (2*n) × Fin (2*n)) → (Fin (2*n) × Fin (2*n)) //
      ((∀ p, f (f p) = p) ∧
       (∀ p,
         (p.1.val = (f p).1.val ∧
            (p.2.val+1 = (f p).2.val ∨ (f p).2.val+1 = p.2.val)) ∨
         (p.2.val = (f p).2.val ∧
            (p.1.val+1 = (f p).1.val ∨ (f p).1.val+1 = p.1.val)) ∨
         (p.1.val+1 = (f p).1.val ∧ p.2.val+1 = (f p).2.val) ∨
         ((f p).1.val+1 = p.1.val ∧ (f p).2.val+1 = p.2.val))) ∧
      (Finset.univ.filter fun p : Fin (2*n) × Fin (2*n) =>
        p.1.val+1 = (f p).1.val ∧ p.2.val+1 = (f p).2.val).card = 2*(n*(n-1))} =
    if n%2 = 0 then n.factorial^2 else (n-1).factorial*(n+1).factorial :=
  conjecture n

end A403080

-- A403080/Edges.lean
/-!
# A second statement using finite sets of unoriented edges

This file proves the count with perfect matchings defined directly as
sets of unordered vertex pairs. In particular, reversing every edge or
permuting the edges does not multiply the number of matchings.
-/

namespace A403080.Edges

open Finset
variable {n k : ℕ}

abbrev EdgeSet (n : ℕ) := Finset (Sym2 (Square n))

/-- All edges are allowed, and each vertex has exactly one neighbor. -/
def PerfectSet (E : EdgeSet n) : Prop :=
  (∀ p q, s(p,q) ∈ E → Adj (raw p) (raw q)) ∧
  (∀ p, ∃! q, s(p,q) ∈ E)

def Slanted (e : Sym2 (Square n)) : Prop :=
  ∃ p q : Square n, e = s(p,q) ∧ p.1.val+1 = q.1.val ∧ p.2.val+1 = q.2.val

noncomputable def diagCount (E : EdgeSet n) : ℕ := by
  classical
  exact (E.filter Slanted).card

abbrev Matchings (n k : ℕ) := {E : EdgeSet n // PerfectSet E ∧ diagCount E = 2*k}

def edgesOf (f : Square n → Square n) : EdgeSet n := univ.image (fun p => s(p,f p))

theorem member {f : Square n → Square n} (hf : Perfect f) (p q : Square n) :
    s(p,q) ∈ edgesOf f ↔ f p = q := by
  rw [edgesOf, mem_image]
  constructor
  · rintro ⟨r,_,hr⟩
    rcases Sym2.eq_iff.mp hr with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · rfl
    · exact hf.1 _
  · rintro rfl
    exact ⟨p,mem_univ _,rfl⟩

theorem edges_perfect {f : Square n → Square n} (hf : Perfect f) :
    PerfectSet (edgesOf f) := by
  constructor
  · intro p q hp
    rw [← (member hf p q).mp hp]
    exact hf.2 _
  · intro p
    refine ⟨f p,(member hf _ _).mpr rfl,?_⟩
    exact fun y hy => ((member hf _ _).mp hy).symm

theorem edges_diagonals {f : Square n → Square n} (hf : Perfect f) :
    diagonals f = diagCount (edgesOf f) := by
  classical
  unfold diagonals diagCount
  apply Finset.card_bij (fun p _ => s(p,f p))
  · intro p hp
    exact mem_filter.mpr ⟨(member hf _ _).mpr rfl, p, f p, rfl, (mem_filter.mp hp).2⟩
  · intro p hp q hq he
    rcases Sym2.eq_iff.mp he with h | h
    · exact h.1
    · have h₁ := (mem_filter.mp hp).2.1
      have h₂ := (mem_filter.mp hq).2.1
      rw [h.2] at h₁
      rw [← h.1] at h₂
      omega
  · intro e he
    obtain ⟨he,p,q,hpq,h₁,h₂⟩ := mem_filter.mp he
    subst e
    have hfq := (member hf p q).mp he
    subst q
    exact ⟨p,mem_filter.mpr ⟨mem_univ _,h₁,h₂⟩,rfl⟩

theorem exists_partner {E : EdgeSet n} (h : PerfectSet E) :
    ∃ f : Square n → Square n, Perfect f ∧ edgesOf f = E := by
  let f := fun p => Classical.choose (h.2 p)
  have ht (p : Square n) : s(p, f p) ∈ E := (Classical.choose_spec (h.2 p)).1
  have hu (p q : Square n) (h' : s(p,q) ∈ E) : q = f p :=
    (Classical.choose_spec (h.2 p)).2 q h'
  have hf : Perfect f := by
    refine ⟨?_,fun p => h.1 _ _ (ht p)⟩
    intro p
    apply Eq.symm
    apply hu
    rw [Sym2.eq_swap]
    exact ht p
  refine ⟨f,hf,?_⟩
  ext e
  induction e using Sym2.ind with
  | _ p q =>
    rw [member hf]
    exact ⟨fun he => he ▸ ht p,fun he => (hu p q he).symm⟩

def forget (F : Family n k) : Matchings n k :=
  ⟨edgesOf F.val, edges_perfect F.property.1,
    (edges_diagonals F.property.1).symm.trans F.property.2⟩

theorem forget_bijective (n k : ℕ) : Function.Bijective (@forget n k) := by
  constructor
  · intro f g h
    have he : edgesOf f.val = edgesOf g.val := congrArg Subtype.val h
    apply Subtype.ext
    funext p
    apply (member f.property.1 _ _).mp
    rw [he]
    exact (member g.property.1 _ _).mpr rfl
  · intro E
    obtain ⟨f,hf,he⟩ := exists_partner E.property.1
    have hd := edges_diagonals hf
    rw [he] at hd
    exact ⟨⟨f,hf,hd.trans E.property.2⟩,Subtype.ext he⟩

/-- The two notions of counting agree at every coefficient, not just the top. -/
theorem matching_count (n k : ℕ) : Nat.card (Matchings n k) = T n k :=
  (Nat.card_congr (Equiv.ofBijective forget (forget_bijective n k))).symm

theorem conjecture_edges (n : ℕ) : Nat.card (Matchings n (n*(n-1))) =
    if n%2 = 0 then n.factorial^2 else (n-1).factorial*(n+1).factorial := by
  rw [matching_count, conjecture]

end A403080.Edges

-- A403080/Examples.lean
/-! # Check against the final entry of each of the eleven published rows.
Source: Dawid Ryłko, OEIS A403080, b-file, rows 0 to 10.
This check depends on the theorem. The theorem does not depend on the table. -/

namespace A403080

def published : List ℕ :=
  [1, 2, 4, 48, 576, 17280, 518400, 29030400, 1625702400, 146313216000, 13168189440000]

theorem check_rows : (List.range 11).map (fun n => T n (n*(n-1))) = published := by
  simp only [conjecture]
  decide +kernel

end A403080

#check A403080.original_statement
#print axioms A403080.maximum
#print axioms A403080.conjecture
#print axioms A403080.original_statement
#print axioms A403080.Edges.conjecture_edges
#print axioms A403080.check_rows

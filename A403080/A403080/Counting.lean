module

public import A403080.Lines
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Finset.Range

/-! # Exactly one representative per edge, and the equality case of the bound -/

@[expose] public section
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

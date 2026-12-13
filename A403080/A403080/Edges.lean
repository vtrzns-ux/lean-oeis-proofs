module

public import A403080
public import Mathlib.Data.Sym.Sym2

/-!
# A second statement using finite sets of unoriented edges

This file proves the count with perfect matchings defined directly as
sets of unordered vertex pairs. In particular, reversing every edge or
permuting the edges does not multiply the number of matchings.
-/

@[expose] public section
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

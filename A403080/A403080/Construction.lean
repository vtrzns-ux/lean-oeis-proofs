module

public import A403080.Fill

/-! # Every valid list of position pairs gives a saturated matching -/

@[expose] public section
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

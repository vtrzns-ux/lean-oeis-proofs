module

public import A403080.Lines

/-!
# Forced groups of three consecutive lines

Each pair of lines 4r and 4r+2 sends its unique hole to line 4r+1.
The order of the two target positions records which line hits which one.
-/

@[expose] public section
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

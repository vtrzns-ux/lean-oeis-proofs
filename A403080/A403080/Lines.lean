module

public import A403080.Geometry

/-!
# Matchings along the lines

A tiling is an involutive partner function on the board, written in line
coordinates. Fixing points outside the board makes the extension unique.
A "hole" is a vertex matched to another line by an ordinary grid edge.
-/

@[expose] public section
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

module
public import Midpoint.Entry
public import Midpoint.Binary

/-! Exact eventual periodicity for both midpoint height sequences. -/

@[expose] public section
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

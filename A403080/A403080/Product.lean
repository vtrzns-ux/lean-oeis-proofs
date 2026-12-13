module

public import A403080.Bijection
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Nat.Factorial.BigOperators
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.SetTheory.Cardinal.Finite

/-! # Multiplying the numbers of choices gives a product of two factorials -/

@[expose] public section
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

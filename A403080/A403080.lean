module

public import A403080.Product
public import A403080.Grid

/-!
# OEIS A403080 — the top coefficient for the 2n × 2n triangular grid

The conjecture of Dawid Ryłko in https://oeis.org/A403080 states the two
values of T(n,n(n-1)) below. See "original_statement" for a version whose
statement does not depend on any locally defined notion of matching.
-/

@[expose] public section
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

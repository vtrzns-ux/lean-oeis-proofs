module
public import A402822
public import Midpoint.Maps

/-!
Statement using exactly the chain of OEIS sequence numbers.
The arithmetic definitions of A402820 and the increasing rank enumeration
are proved equivalent to the two tree calculations.
-/

@[expose] public section
namespace Midpoint

def viaRank822 (n : Nat) : Int := A402820 (A014486 (A122241 n))
def viaRank823 (n : Nat) : Int := A402820 (A014486 (A122244 n))

theorem rank_path_822 : viaRank822 = A402822 := by
  funext n
  rw [viaRank822, A122242_rank]
  rfl

theorem rank_path_823 : viaRank823 = A402823 := by
  funext n
  rw [viaRank823, A122245_rank]
  rfl

/-- Answer for A402822, including all admissible starts and lengths. -/
theorem answer_822 :
    (∀ n, 1 ≤ n → (A402820 (A014486 (A122241 n)) = 1 ↔ n % 2 = 1)) ∧
    (∀ N p, (0 < p ∧ ∀ n, N ≤ n →
      A402820 (A014486 (A122241 (n+p))) = A402820 (A014486 (A122241 n))) ↔
      665 ≤ N ∧ 0 < p ∧ 4 ∣ p) := by
  change (∀ n, 1 ≤ n → (viaRank822 n = 1 ↔ n % 2 = 1)) ∧
    (∀ N p, PeriodFrom viaRank822 N p ↔ 665 ≤ N ∧ 0 < p ∧ 4 ∣ p)
  rw [rank_path_822]
  exact ⟨A402822_eq_one_iff, A402822_periods⟩

/-- Answer for A402823, including all admissible starts and lengths. -/
theorem answer_823 :
    (∀ n, 1 ≤ n → (A402820 (A014486 (A122244 n)) = 1 ↔ n % 2 = 1)) ∧
    (∀ N p, (0 < p ∧ ∀ n, N ≤ n →
      A402820 (A014486 (A122244 (n+p))) = A402820 (A014486 (A122244 n))) ↔
      651 ≤ N ∧ 0 < p ∧ 4 ∣ p) := by
  change (∀ n, 1 ≤ n → (viaRank823 n = 1 ↔ n % 2 = 1)) ∧
    (∀ N p, PeriodFrom viaRank823 N p ↔ 651 ≤ N ∧ 0 < p ∧ 4 ∣ p)
  rw [rank_path_823]
  exact ⟨A402823_eq_one_iff, A402823_periods⟩

/-- A joint consequence. Shifting the second row by 14 aligns the phases. -/
theorem aligned (n : Nat) (hn : 651 ≤ n) : A402822 (n+14) = A402823 n := by
  rw [A402822_tail _ (by omega), A402823_tail _ hn,
    show (n+14)%2 = n%2 by omega]
  have h : (n+14)%4 = 0 ↔ n%4 = 2 := by omega
  simp only [h]

theorem last_exceptions :
    A402822 664 = 4 ∧ A402822 668 = 2 ∧ A402823 650 = 4 ∧ A402823 654 = 2 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [height_822]; exact exception_height .a
  · rw [A402822_tail _ (by decide)]; rfl
  · rw [height_823]; exact exception_height .b
  · rw [A402823_tail _ (by decide)]; rfl

end Midpoint

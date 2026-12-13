module

public import A403338
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.Linarith

/-!
# 与 OEIS 列出的 17 个初值逐项比对

本文件只做额外的题面核对，主证明与推广均不依赖这些数据。
下列有限表可以直接用内核做乘法检验，不需要计算无穷和。
-/

@[expose] public section
open PowerSeries
namespace A403338

/-- 从 n = 0 到 n = 16。数据源为 OEIS A403338 第 9 版的 S, T, U 三行。 -/
def firstTerms : List ℤ :=
  [1, -244140624, -14085427824, -14329568448, -28414996272, 3095683812000,
    3067512956352, 29475367318656, 32557453984080, 62075321726832,
    91551421467360, 150587645234112, -373054221658944, -258091787505888,
    -722710783638144, -3318240695230080, -4253643104966064]

private def sample (n : ℕ) : ℤ := firstTerms[n]?.getD 0

private def e (n : ℕ) : ℤ :=
  if n = 0 ∨ n = 5 ∨ n = 7 then 1
  else if n = 1 ∨ n = 2 ∨ n = 12 ∨ n = 15 then -1 else 0

private lemma prefix_denominator {i : ℕ} (hi : i < 17) : coeff i denominator = e i := by
  rw [denominator_eq]
  by_cases hn : i ∈ Set.range pentagonal
  · obtain ⟨k, rfl⟩ := hn
    have ht := two_mul_natCast_pentagonal k
    have hu : (pentagonal k : ℤ) ≤ 16 := by omega
    have h₁ : -3 ≤ k := by
      by_contra! hb
      have : k ≤ -4 := by omega
      nlinarith [sq_nonneg (k+4)]
    have h₂ : k ≤ 3 := by
      by_contra! hb
      have : 4 ≤ k := by omega
      nlinarith [sq_nonneg (k-4)]
    rw [coeff_pentagonalSeries_pentagonal, Int.cast_id]
    interval_cases k <;> rw [pentagonal_def] <;> decide
  · rw [coeff_pentagonalSeries_eq_zero ℤ hn]
    have ne (k : ℤ) {n : ℕ} (h : (k * (3*k-1) / 2).toNat = n) : i ≠ n :=
      fun hi => hn ⟨k, (pentagonal_def k).trans (h.trans hi.symm)⟩
    have h0 : i ≠ 0 := ne 0 (by decide)
    have h1 : i ≠ 1 := ne 1 (by decide)
    have h2 : i ≠ 2 := ne (-1) (by decide)
    have h5 : i ≠ 5 := ne 2 (by decide)
    have h7 : i ≠ 7 := ne (-2) (by decide)
    have h12 : i ≠ 12 := ne 3 (by decide)
    have h15 : i ≠ 15 := ne (-3) (by decide)
    simp [e, h0, h1, h2, h5, h7, h12, h15]

set_option maxRecDepth 4096 in
private lemma finite_convolution : ∀ i : Fin 17,
    (∑ z ∈ Finset.antidiagonal i.val, sample z.1 * e z.2) =
      e i.val * (1 + 24*(i.val : ℤ))^6 := by
  decide +kernel

/-- 将有限卷积等式提升到原定义的商级数。 -/
theorem first_seventeen (n : ℕ) (hn : n < 17) : a n = firstTerms[n]?.getD 0 := by
  let S : ℤ⟦X⟧ := PowerSeries.mk sample
  have hmul (i : ℕ) (hi : i < 17) :
      coeff i (S * denominator) = coeff i (numerator 6) := by
    rw [coeff_mul, numerator_coeff, prefix_denominator hi]
    refine Eq.trans ?_ (finite_convolution ⟨i, hi⟩)
    apply Finset.sum_congr rfl
    intro z hz
    have hi' := Finset.mem_antidiagonal.mp hz
    rw [prefix_denominator (show z.2 < 17 by omega)]
    simp only [S, coeff_mk]
  have h : coeff n (series 6) = coeff n ((S * denominator) * denominator.invOfUnit 1) := by
    rw [series, coeff_mul, coeff_mul]
    apply Finset.sum_congr rfl
    intro z hz
    have hi := Finset.mem_antidiagonal.mp hz
    rw [hmul z.1 (by omega)]
  rw [mul_assoc, mul_invOfUnit denominator 1 denominator_unit, mul_one] at h
  simpa only [a, term, S, coeff_mk, sample] using h

theorem initial_values : (List.range 17).map a = firstTerms := by
  calc
    _ = (List.range 17).map sample := by
      apply List.map_congr_left
      intro i hi
      exact first_seventeen i (List.mem_range.mp hi)
    _ = _ := by decide

end A403338

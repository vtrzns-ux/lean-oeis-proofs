module

public import Mathlib.Combinatorics.Enumerative.Pentagonal.PowerSeries
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.Topology.Instances.Int
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum

/-!
# OEIS A403338 的整除性与最大公约数

原题见 https://oeis.org/A403338 。核心结论为 divisible、sharp 和 original_sharp。
在整数形式幂级数环中，直接从 OEIS A403338 列出的无穷和与无穷积出发。
Mathlib 的 pentagonal k 采用减号，所以原式的 k(3k+1)/2 写成 pentagonal (-k)。
m 表示权重指数的一半，原题取 m = 6。
-/

@[expose] public section

open PowerSeries PowerSeries.WithPiTopology

noncomputable section

namespace A403338

/-- 欧拉乘积 ∏_{j ≥ 1} (1 - X^j)。 -/
def denominator : ℤ⟦X⟧ := ∏' j : ℕ, (1 - X ^ (j + 1) : ℤ⟦X⟧)

/-- T_{2m}，求和遍历所有整数。 -/
def numerator (m : ℕ) : ℤ⟦X⟧ :=
  ∑' k : ℤ, C ((k.negOnePow : ℤ) * (6*k + 1)^(2*m)) * X ^ pentagonal (-k)

/-- 商级数。分母常数项等于 1，故其逆仍在 ℤ⟦X⟧ 内。 -/
def series (m : ℕ) : ℤ⟦X⟧ := numerator m * denominator.invOfUnit 1

/-- 商级数的第 n 项。 -/
def term (m n : ℕ) : ℤ := coeff n (series m)

/-- OEIS A403338，包含下标 0。 -/
def a : ℕ → ℤ := term 6

theorem denominator_eq : denominator = pentagonalSeries ℤ :=
  tprod_one_sub_X_pow ℤ

theorem denominator_coeff (k : ℤ) :
    coeff (pentagonal (-k)) denominator = (k.negOnePow : ℤ) := by
  rw [denominator_eq, coeff_pentagonalSeries_pentagonal, Int.negOnePow_neg, Int.cast_id]

theorem denominator_zero : coeff 0 denominator = 1 := by
  simpa [pentagonal_def] using denominator_coeff 0

theorem denominator_unit : constantCoeff denominator = (↑(1 : ℤˣ) : ℤ) := by
  rw [← coeff_zero_eq_constantCoeff_apply, denominator_zero]
  rfl

theorem series_mul (m : ℕ) : series m * denominator = numerator m := by
  rw [series, mul_assoc, invOfUnit_mul denominator 1 denominator_unit, mul_one]

theorem weight_identity (k : ℤ) :
    (6*k+1)^2 = 1 + 24 * (pentagonal (-k) : ℤ) := by
  linear_combination -12 * two_mul_natCast_pentagonal_neg k

/-- 证明该双向无穷和确实收敛，并逐项给出系数。 -/
theorem numerator_hasSum (m : ℕ) :
    HasSum (fun k : ℤ => C ((k.negOnePow : ℤ) * (6*k+1)^(2*m)) * X ^ pentagonal (-k))
      (PowerSeries.mk fun n => coeff n denominator * (1 + 24 * (n : ℤ))^m) := by
  let W := PowerSeries.mk fun n => coeff n denominator * (1 + 24 * (n : ℤ))^m
  let f := fun n : ℕ => monomial n (coeff n W)
  have hf : HasSum f W := W.hasSum_of_monomials_self
  have hs : HasSum (f ∘ pentagonal) W := by
    apply (pentagonal_injective.hasSum_iff (f := f) ?_).mpr hf
    intro n hn
    simp only [f, W, coeff_mk, denominator_eq, coeff_pentagonalSeries_eq_zero ℤ hn,
      zero_mul, map_zero]
  have hneg := (Equiv.neg ℤ).hasSum_iff.mpr hs
  have he : (f ∘ pentagonal) ∘ ⇑(Equiv.neg ℤ) =
      (fun k : ℤ => C ((k.negOnePow : ℤ) * (6*k+1)^(2*m)) * X ^ pentagonal (-k)) := by
    funext k
    change monomial (pentagonal (-k)) (coeff (pentagonal (-k)) W) = _
    rw [monomial_eq_C_mul_X_pow]
    simp only [W, coeff_mk, denominator_coeff, pow_mul, weight_identity]
  rw [he] at hneg
  exact hneg

theorem numerator_coeff (m n : ℕ) :
    coeff n (numerator m) = coeff n denominator * (1 + 24 * (n : ℤ))^m := by
  rw [numerator, (numerator_hasSum m).tsum_eq, coeff_mk]

theorem term_zero (m : ℕ) : term m 0 = 1 := by
  have h : constantCoeff (numerator m) = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply, numerator_coeff, denominator_zero]
    simp
  simp [term, series, coeff_zero_eq_constantCoeff_apply, h]

/-- 两个整数级数相乘时，左因子所有系数的公因子会保留。 -/
private theorem dvd_mul_coeff {d : ℤ} {P : ℤ⟦X⟧} (h : ∀ n, d ∣ coeff n P)
    (Q : ℤ⟦X⟧) (n : ℕ) : d ∣ coeff n (P * Q) := by
  rw [coeff_mul]
  exact Finset.dvd_sum fun i _ => dvd_mul_of_dvd_left (h i.1) _

/-- 扣掉常数项后，乘上或除以欧拉乘积均不改变公因子集合。 -/
theorem common_iff_diff (m d : ℕ) :
    (∀ n : ℕ, 0 < n → (d : ℤ) ∣ term m n) ↔
    (∀ n : ℕ, (d : ℤ) ∣ coeff n (numerator m - denominator)) := by
  have h₁ : (series m - 1) * denominator = numerator m - denominator := by
    rw [sub_mul, series_mul, one_mul]
  have h₂ : (numerator m - denominator) * denominator.invOfUnit 1 = series m - 1 := by
    rw [sub_mul, mul_invOfUnit denominator 1 denominator_unit, series]
  constructor
  · intro h n
    rw [← h₁]
    apply dvd_mul_coeff
    intro i
    rw [map_sub, coeff_one]
    by_cases hi : i = 0
    · subst i
      rw [ite_eq_left rfl, show coeff 0 (series m) = 1 from term_zero m, sub_self]
      exact dvd_zero _
    · rw [ite_eq_right hi, sub_zero]
      exact h i (Nat.pos_of_ne_zero hi)
  · intro h n hn
    have ht := dvd_mul_coeff h (denominator.invOfUnit 1) n
    rw [h₂, map_sub, coeff_one, ite_eq_right hn.ne', sub_zero] at ht
    exact ht

theorem diff_coeff (m n : ℕ) :
    coeff n (numerator m - denominator) =
      coeff n denominator * ((1 + 24 * (n : ℤ))^m - 1) := by
  rw [map_sub, numerator_coeff, mul_sub, mul_one]

/-- 这个等价式同时给出整除性和其最优性的判据。 -/
theorem common_iff_weights (m d : ℕ) :
    (∀ n : ℕ, 0 < n → (d : ℤ) ∣ term m n) ↔
    (∀ k : ℤ, (d : ℤ) ∣ (6*k + 1)^(2*m) - 1) := by
  rw [common_iff_diff]
  constructor
  · intro h k
    have ht := h (pentagonal (-k))
    rw [diff_coeff, denominator_coeff, (Units.isUnit _).dvd_mul_left,
      ← weight_identity k, ← pow_mul] at ht
    exact ht
  · intro h n
    rw [diff_coeff]
    by_cases hn : n ∈ Set.range pentagonal
    · obtain ⟨k, rfl⟩ := hn
      apply dvd_mul_of_dvd_right
      simpa only [pow_mul, weight_identity, neg_neg] using h (-k)
    · rw [denominator_eq, coeff_pentagonalSeries_eq_zero ℤ hn, zero_mul]
      exact dvd_zero _

/-! ## 原题的初等证明与最优性 -/

/-- 先立方，再平方。每一步只用整系数恒等式。 -/
theorem sixth_power (r : ℤ) : (144 : ℤ) ∣ (1 + 24*r)^6 - 1 := by
  let u := r + 24*r^2 + 192*r^3
  have h : (1 + 24*r)^3 = 1 + 72*u := by unfold u; ring
  rw [show 6 = 3*2 by decide, pow_mul, h]
  exact ⟨u + 36*u^2, by ring⟩

/-- 对每个正整数 n，OEIS A403338 的第 n 项均被 144 整除。 -/
theorem divisible (n : ℕ) (hn : 0 < n) : (144 : ℤ) ∣ a n := by
  change ((144 : ℕ) : ℤ) ∣ term 6 n
  apply (common_iff_diff 6 144).mpr _ n hn
  intro i
  rw [diff_coeff]
  exact dvd_mul_of_dvd_right (sixth_power i) _

/-- 常数项为 1，故不能把 n=0 算进去。 -/
theorem a_zero : a 0 = 1 := term_zero 6

theorem excluded_zero : ¬ (144 : ℤ) ∣ a 0 := by rw [a_zero]; decide

/-- k = -1, 1, 2 分别产生 5^12-1、7^12-1 和 13^12-1。
它们的最大公约数恰为 144，因此没有更大的公因子。 -/
theorem sharp (d : ℕ) : (∀ n : ℕ, 0 < n → (d : ℤ) ∣ a n) ↔ d ∣ 144 := by
  constructor
  · intro h
    have hw := (common_iff_weights 6 d).mp h
    have hd := Nat.dvd_gcd (Int.dvd_gcd (hw (-1)) (hw 1)) (Int.natCast_dvd.mp (hw 2))
    have hg : Nat.gcd (Int.gcd ((6*(-1)+1)^(2*6) - 1) ((6*1+1)^(2*6) - 1))
        (Int.natAbs ((6*2+1)^(2*6) - 1)) = 144 := by decide
    exact hg ▸ hd
  · intro h n hn
    exact dvd_trans (Int.natCast_dvd_natCast.mpr h) (divisible n hn)

/-- 用通常的自然数序关系表述最优性。 -/
theorem greatest : IsGreatest {d : ℕ | ∀ n : ℕ, 0 < n → (d : ℤ) ∣ a n} 144 := by
  refine ⟨(sharp 144).mpr dvd_rfl, ?_⟩
  intro d hd
  exact Nat.le_of_dvd (by decide) ((sharp d).mp hd)

/-- 直接写出原题的两个无限式。这个等式也核对了五边形数的符号与幂次。 -/
theorem original_formula :
    series 6 * (∏' j : ℕ, (1 - X ^ (j+1) : ℤ⟦X⟧)) =
      ∑' k : ℤ, C ((k.negOnePow : ℤ) * (6*k+1)^12) * X ^ (k*(3*k+1)/2).toNat := by
  simpa only [denominator, numerator, pentagonal_neg, show 2*6 = 12 by decide]
    using series_mul 6

/-- 这个结论不需要提及本项目定义的任何数列或辅助谓词。 -/
theorem original_sharp (d : ℕ) :
    (∀ n : ℕ, 0 < n → (d : ℤ) ∣ coeff n
      ((∑' k : ℤ, C ((k.negOnePow : ℤ) * (6*k+1)^12) * X ^ (k*(3*k+1)/2).toNat) *
       (∏' j : ℕ, (1 - X ^ (j+1) : ℤ⟦X⟧)).invOfUnit 1)) ↔ d ∣ 144 := by
  simpa only [a, term, series, denominator, numerator, pentagonal_neg, show 2*6 = 12 by decide]
    using sharp d

end A403338

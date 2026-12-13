module

public import A403338
public import Mathlib.NumberTheory.Multiplicity
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Tactic.Positivity

/-!
# 所有正偶次幂的精确公因子

令 m > 0。将题中的 12 换成 2m 后，最大公约数为
2^(3 + ν₂(m)) · 3^(1 + ν₃(m))。
原题的初等证明在 A403338.lean 中，独立于这里的指数提升论证。
-/

@[expose] public section

namespace A403338

/-- 24 乘以 m 中仅由素数 2 和 3 组成的部分。仅在 m > 0 时作为最大公约数。 -/
def modulus (m : ℕ) : ℕ := 2^(3 + m.factorization 2) * 3^(1 + m.factorization 3)

private lemma valuation_nat {m p : ℕ} (hm : 0 < m) (hp : p.Prime) :
    emultiplicity p m = (m.factorization p : ℕ∞) := by
  rw [Nat.factorization_def m hp]
  exact (Nat.finiteMultiplicity_iff.mpr ⟨hp.ne_one, hm⟩).emultiplicity_eq_multiplicity

private lemma val_two_24 : emultiplicity (2 : ℤ) 24 = ((3 : ℕ) : ℕ∞) :=
  emultiplicity_eq_of_dvd_of_not_dvd (by decide) (by decide)

private lemma val_three_24 : emultiplicity (3 : ℤ) 24 = ((1 : ℕ) : ℕ∞) :=
  emultiplicity_eq_of_dvd_of_not_dvd (by decide) (by decide)

/-- 1+24r 与 1 模 4 同余，故可用指数提升引理的二进制版本。 -/
private lemma lift_two {m : ℕ} (hm : 0 < m) (r : ℤ) :
    emultiplicity (2 : ℤ) ((1 + 24*r)^m - 1) =
      emultiplicity (2 : ℤ) (24*r) + (m.factorization 2 : ℕ∞) := by
  have h := Int.two_pow_sub_pow' (x := 1 + 24*r) (y := 1) m (by omega) (by omega)
  rw [one_pow, show 1 + 24*r - 1 = 24*r by ring] at h
  rw [← valuation_nat hm Nat.prime_two, ← Int.natCast_emultiplicity 2 m]
  exact h

private lemma lift_three {m : ℕ} (hm : 0 < m) (r : ℤ) :
    emultiplicity (3 : ℤ) ((1 + 24*r)^m - 1) =
      emultiplicity (3 : ℤ) (24*r) + (m.factorization 3 : ℕ∞) := by
  have h := Int.emultiplicity_pow_sub_pow (x := 1 + 24*r) (y := 1)
    Nat.prime_three ⟨1, rfl⟩ (by norm_num; omega) (by norm_num; omega) m
  rw [one_pow, show 1 + 24*r - 1 = 24*r by ring, valuation_nat hm Nat.prime_three] at h
  exact h

theorem modulus_dvd_weight {m : ℕ} (hm : 0 < m) (r : ℤ) :
    (modulus m : ℤ) ∣ (1 + 24*r)^m - 1 := by
  have h₂ : (2 : ℤ)^(3 + m.factorization 2) ∣ (1 + 24*r)^m - 1 := by
    rw [pow_dvd_iff_le_emultiplicity, lift_two hm, Nat.cast_add, ← val_two_24]
    exact add_le_add (emultiplicity_le_emultiplicity_of_dvd_right (dvd_mul_right 24 r)) le_rfl
  have h₃ : (3 : ℤ)^(1 + m.factorization 3) ∣ (1 + 24*r)^m - 1 := by
    rw [pow_dvd_iff_le_emultiplicity, lift_three hm, Nat.cast_add, ← val_three_24]
    exact add_le_add (emultiplicity_le_emultiplicity_of_dvd_right (dvd_mul_right 24 r)) le_rfl
  rw [Int.natCast_dvd, modulus]
  apply (Nat.coprime_pow_primes _ _ Nat.prime_two Nat.prime_three (by decide)).mul_dvd_of_dvd_of_dvd
  · rw [← Int.natCast_dvd, Nat.cast_pow, Nat.cast_ofNat]
    exact h₂
  · rw [← Int.natCast_dvd, Nat.cast_pow, Nat.cast_ofNat]
    exact h₃

theorem family_divisible {m : ℕ} (hm : 0 < m) (n : ℕ) (hn : 0 < n) :
    (modulus m : ℤ) ∣ term m n := by
  apply (common_iff_diff m (modulus m)).mpr _ n hn
  intro i
  rw [diff_coeff]
  exact dvd_mul_of_dvd_right (modulus_dvd_weight hm i) _

/-- 对每个 p > 3 的素数，选 k 使 6k+1 等于 p 或 -p。 -/
private lemma multiple_of_prime {p : ℕ} (hp : p.Prime) (hp₂ : p ≠ 2) (hp₃ : p ≠ 3) :
    ∃ k : ℤ, (p : ℤ) ∣ 6*k+1 := by
  have h₂ := Nat.odd_iff.mp (hp.odd_of_ne_two hp₂)
  have h₃ : ¬ 3 ∣ p := by
    intro h
    have := (Nat.dvd_prime hp).mp h
    omega
  rcases (show p % 6 = 1 ∨ p % 6 = 5 by omega) with h | h
  · exact ⟨(p : ℤ)/6, 1, by omega⟩
  · exact ⟨-(((p : ℤ)+1)/6), -1, by omega⟩

/-- 6·(-1)+1 = -5 给出 (1+24)^m-1，恰好达到 2 和 3 两处的下界。
每个更大的素数都有另一个 k 使对应差值模该素数等于 -1。 -/
theorem family_sharp {m : ℕ} (hm : 0 < m) (d : ℕ) :
    (∀ n : ℕ, 0 < n → (d : ℤ) ∣ term m n) ↔ d ∣ modulus m := by
  constructor
  · intro h
    have hw := (common_iff_weights m d).mp h
    have htest : (d : ℤ) ∣ (1 + 24*(1 : ℤ))^m - 1 := by
      have ht := hw (-1)
      rw [pow_mul, show (6*(-1)+1 : ℤ)^2 = 1 + 24*1 by decide] at ht
      exact ht
    rw [Nat.dvd_iff_prime_pow_dvd_dvd]
    intro p e hp he
    have hpe : (p : ℤ)^e ∣ (d : ℤ) := by exact_mod_cast he
    have hv := pow_dvd_iff_le_emultiplicity.mp (hpe.trans htest)
    by_cases hp₂ : p = 2
    · subst p
      rw [Nat.cast_ofNat, lift_two hm, mul_one, val_two_24, ← Nat.cast_add] at hv
      exact dvd_mul_of_dvd_left (pow_dvd_pow 2 (by exact_mod_cast hv)) _
    by_cases hp₃ : p = 3
    · subst p
      rw [Nat.cast_ofNat, lift_three hm, mul_one, val_three_24, ← Nat.cast_add] at hv
      exact dvd_mul_of_dvd_right (pow_dvd_pow 3 (by exact_mod_cast hv)) _
    by_cases he0 : e = 0
    · simp [he0]
    exfalso
    obtain ⟨k, hk⟩ := multiple_of_prime hp hp₂ hp₃
    have hpD : (p : ℤ) ∣ (d : ℤ) := (dvd_pow_self _ he0).trans hpe
    have hpW : (p : ℤ) ∣ (6*k+1)^(2*m) := dvd_pow hk (by omega)
    have hp1 : (p : ℤ) ∣ 1 := (dvd_sub_right hpW).mp (hpD.trans (hw k))
    exact hp.ne_one (Nat.eq_one_of_dvd_one (by exact_mod_cast hp1))
  · intro hd n hn
    exact dvd_trans (Int.natCast_dvd_natCast.mpr hd) (family_divisible hm n hn)

theorem family_greatest {m : ℕ} (hm : 0 < m) :
    IsGreatest {d : ℕ | ∀ n : ℕ, 0 < n → (d : ℤ) ∣ term m n} (modulus m) := by
  refine ⟨(family_sharp hm _).mpr dvd_rfl, ?_⟩
  intro d hd
  exact Nat.le_of_dvd (by unfold modulus; positivity) ((family_sharp hm _).mp hd)

end A403338

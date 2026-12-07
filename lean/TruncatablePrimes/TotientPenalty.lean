import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Totient
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace TruncatablePrimes

/-- Sum of the reciprocals of the distinct prime divisors. -/
noncomputable def primeReciprocalSum (b : ℕ) : ℝ :=
  ∑ p ∈ b.primeFactors, 1 / (p : ℝ)

/-- The logarithmic cost of adjusting the left count by the totient ratio. -/
noncomputable def totientPenalty (b : ℕ) : ℝ :=
  Real.log ((b : ℝ) / (b.totient : ℝ))

private theorem primeFactorTermPos {b p : ℕ} (hp : p ∈ b.primeFactors) :
    0 < 1 - 1 / (p : ℝ) := by
  have hpReal : (1 : ℝ) < p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt
  have hPositive : (0 : ℝ) < p := by linarith
  apply sub_pos.mpr
  exact (div_lt_iff₀ hPositive).mpr (by simpa using hpReal)

theorem totientPenalty_eq_sum {b : ℕ} (hb : 0 < b) :
    totientPenalty b = ∑ p ∈ b.primeFactors, -Real.log (1 - 1 / (p : ℝ)) := by
  have hProduct :
      (b.totient : ℝ) = (b : ℝ) * ∏ p ∈ b.primeFactors, (1 - 1 / (p : ℝ)) := by
    simpa only [Rat.cast_natCast, Rat.cast_mul, Rat.cast_prod, Rat.cast_sub, Rat.cast_one,
      Rat.cast_inv, one_div] using
      congrArg (fun q : ℚ => (q : ℝ)) (Nat.totient_eq_mul_prod_factors b)
  have hbReal : (b : ℝ) ≠ 0 := by exact_mod_cast hb.ne'
  have hRatio : (b.totient : ℝ) / (b : ℝ) =
      ∏ p ∈ b.primeFactors, (1 - 1 / (p : ℝ)) :=
    (div_eq_iff hbReal).mpr (hProduct.trans (mul_comm _ _))
  unfold totientPenalty
  rw [show (b : ℝ) / (b.totient : ℝ) = ((b.totient : ℝ) / (b : ℝ))⁻¹ by rw [inv_div],
    Real.log_inv, hRatio, Real.log_prod _ _ (fun p hp => (primeFactorTermPos hp).ne')]
  rw [Finset.sum_neg_distrib]

private theorem oneDivLePrimeFactorTerm {b p : ℕ} (hp : p ∈ b.primeFactors) :
    1 / (p : ℝ) ≤ -Real.log (1 - 1 / (p : ℝ)) := by
  linarith [Real.log_le_sub_one_of_pos (primeFactorTermPos hp)]

theorem oneDivLeTotientPenalty {b p : ℕ} (hb : 0 < b) (hp : p ∈ b.primeFactors) :
    1 / (p : ℝ) ≤ totientPenalty b := by
  rw [totientPenalty_eq_sum hb]
  exact (oneDivLePrimeFactorTerm hp).trans
    (Finset.single_le_sum (fun q hq => (div_nonneg zero_le_one (Nat.cast_nonneg q)).trans
      (oneDivLePrimeFactorTerm hq)) hp)

private theorem negLogOneSubLe {u : ℝ} (hu : 0 ≤ u) (hThird : u ≤ 1 / 3) :
    -Real.log (1 - u) ≤ 3 / 2 * u := by
  have hPositive : 0 < 1 - u := by linarith
  have hInverse : (1 - u)⁻¹ - 1 = u / (1 - u) := by field_simp; ring
  calc
    _ ≤ (1 - u)⁻¹ - 1 := by linarith [Real.one_sub_inv_le_log_of_pos hPositive]
    _ = _ := hInverse
    _ ≤ _ := (div_le_iff₀ hPositive).mpr (by
      nlinarith [mul_nonneg hu (sub_nonneg.mpr hThird)])

theorem totientPenaltyLe {b : ℕ} (hb : 0 < b) (hLarge : ∀ p ∈ b.primeFactors, 3 ≤ p) :
    totientPenalty b ≤ 3 / 2 * primeReciprocalSum b := by
  rw [totientPenalty_eq_sum hb, primeReciprocalSum, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro p hp
  have hpReal : (3 : ℝ) ≤ p := by exact_mod_cast hLarge p hp
  exact negLogOneSubLe (by positivity) (one_div_le_one_div_of_le (by norm_num) hpReal)


end TruncatablePrimes

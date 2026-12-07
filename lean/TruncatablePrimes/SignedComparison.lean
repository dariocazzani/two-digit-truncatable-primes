import TruncatablePrimes.Finite
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Totient
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace TruncatablePrimes

noncomputable def rightMainTerm (x : ℝ) : ℝ := 1 + 3 * x / 2 + 7 * x ^ 2 / 2 + 45 * x ^ 3 / 4

noncomputable def leftMainTerm (x : ℝ) : ℝ := 1 + 3 * x / 2 + 3 * x ^ 2 + 33 * x ^ 3 / 4

noncomputable def signCorrection (x : ℝ) : ℝ := x ^ 2 / 2 + 9 * x ^ 3 / 4

noncomputable def comparisonError (C : ℝ) : ℝ := 70 + 10 * C + 4 * (7 / 2 + 2 * C) ^ 2

private theorem logRatioLinearization {right left : ℝ}
    (hRight : 0 < right) (hLeft : 0 < left) :
    |Real.log (right / left) - (right - left) / left|
      ≤ (right - left) ^ 2 / (right * left) := by
  have hUpper := Real.log_le_sub_one_of_pos (div_pos hRight hLeft)
  have hLower := Real.log_le_sub_one_of_pos (div_pos hLeft hRight)
  have hLogInv : Real.log (left / right) = -Real.log (right / left) := by
    rw [Real.log_div hLeft.ne' hRight.ne', Real.log_div hRight.ne' hLeft.ne']
    ring
  have hLinear : right / left - 1 = (right - left) / left := by
    field_simp
  rw [hLogInv] at hLower
  rw [hLinear] at hUpper
  rw [abs_of_nonpos (sub_nonpos.mpr hUpper)]
  calc
    _ ≤ (left / right - 1) + (right - left) / left := by linarith
    _ = _ := by field_simp; ring

/-- The truncated polynomials obtained from the right and left normalized window counts
give a logarithmic ratio with a fourth-order error. -/
private theorem signedLogRatioOfNormalizedEstimates {x C right left : ℝ}
    (hx : 0 ≤ x) (hx₁ : x ≤ 1) (hC : 0 ≤ C) (hSmall : C * x ^ 4 ≤ 1 / 2)
    (hRight : |right - rightMainTerm x| ≤ C * x ^ 4)
    (hLeft : |left - leftMainTerm x| ≤ C * x ^ 4) :
    0 < right ∧ 0 < left ∧
      |Real.log (right / left) - signCorrection x| ≤ comparisonError C * x ^ 4 := by
  let pRight := rightMainTerm x
  let pLeft := leftMainTerm x
  let target := signCorrection x
  change |right - pRight| ≤ C * x ^ 4 at hRight
  change |left - pLeft| ≤ C * x ^ 4 at hLeft
  have hpRight : 1 ≤ pRight := by
    dsimp [pRight, rightMainTerm]
    nlinarith [pow_nonneg hx 3]
  have hpLeft : 1 ≤ pLeft := by
    dsimp [pLeft, leftMainTerm]
    nlinarith [pow_nonneg hx 3]
  have hr : 1 / 2 ≤ right := by linarith [(abs_le.mp hRight).1]
  have hl : 1 / 2 ≤ left := by linarith [(abs_le.mp hLeft).1]
  have hrPos : 0 < right := by linarith
  have hlPos : 0 < left := by linarith
  have hx₃₂ : x ^ 3 ≤ x ^ 2 := pow_right_anti₀ hx hx₁ (by decide)
  have hx₄₂ : x ^ 4 ≤ x ^ 2 := pow_right_anti₀ hx hx₁ (by decide)
  have hx₅₄ : x ^ 5 ≤ x ^ 4 := pow_right_anti₀ hx hx₁ (by decide)
  have hx₆₄ : x ^ 6 ≤ x ^ 4 := pow_right_anti₀ hx hx₁ (by decide)
  have hTarget : |target| ≤ 3 := by
    have hx₂₀ : x ^ 2 ≤ 1 := by
      simpa using pow_right_anti₀ hx hx₁ (show 0 ≤ 2 by decide)
    have hNonneg : 0 ≤ target := by
      dsimp [target, signCorrection]
      positivity
    rw [abs_of_nonneg hNonneg]
    dsimp [target, signCorrection]
    linarith
  have hPolyDiff : |pRight - pLeft| ≤ 7 / 2 * x ^ 2 := by
    have hDiff : pRight - pLeft = x ^ 2 / 2 + 3 * x ^ 3 := by
      dsimp [pRight, pLeft, rightMainTerm, leftMainTerm]
      ring
    rw [hDiff, abs_of_nonneg (by positivity)]
    linarith
  have hDiff : |right - left| ≤ (7 / 2 + 2 * C) * x ^ 2 := by
    calc
      _ = |(right - pRight) + ((pRight - pLeft) - (left - pLeft))| := by ring_nf
      _ ≤ |right - pRight| + (|pRight - pLeft| + |left - pLeft|) :=
        (abs_add_le _ _).trans (add_le_add_left (abs_sub _ _) _)
      _ ≤ C * x ^ 4 + (7 / 2 * x ^ 2 + C * x ^ 4) :=
        add_le_add hRight (add_le_add hPolyDiff hLeft)
      _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left hx₄₂ hC]
  have hProduct : 1 / 4 ≤ right * left := by
    calc
      _ = (1 / 2 : ℝ) * (1 / 2) := by norm_num
      _ ≤ _ := mul_le_mul hr hl (by norm_num) hrPos.le
  have hLog :
      |Real.log (right / left) - (right - left) / left|
        ≤ 4 * (7 / 2 + 2 * C) ^ 2 * x ^ 4 := by
    refine (logRatioLinearization hrPos hlPos).trans ?_
    have hDiffSq : (right - left) ^ 2 ≤ (7 / 2 + 2 * C) ^ 2 * x ^ 4 := by
      have hSquare := pow_le_pow_left₀ (abs_nonneg (right - left)) hDiff 2
      rw [sq_abs, mul_pow, ← pow_mul] at hSquare
      exact hSquare
    calc
      _ ≤ ((7 / 2 + 2 * C) ^ 2 * x ^ 4) / (right * left) :=
        div_le_div_of_nonneg_right hDiffSq (mul_nonneg hrPos.le hlPos.le)
      _ ≤ ((7 / 2 + 2 * C) ^ 2 * x ^ 4) / (1 / 4) :=
        div_le_div_of_nonneg_left (by positivity) (by norm_num) hProduct
      _ = _ := by ring
  have hPolyResidual : |pRight - pLeft - pLeft * target| ≤ 35 * x ^ 4 := by
    have hResidual : pRight - pLeft - pLeft * target =
        -(39 / 8 * x ^ 4 + 87 / 8 * x ^ 5 + 297 / 16 * x ^ 6) := by
      dsimp [pRight, pLeft, target, rightMainTerm, leftMainTerm, signCorrection]
      ring
    rw [hResidual, abs_neg, abs_of_nonneg (by positivity)]
    nlinarith [pow_nonneg hx 4]
  have hCross : |(left - pLeft) * target| ≤ 3 * (C * x ^ 4) := by
    rw [abs_mul, mul_comm 3]
    exact mul_le_mul hLeft hTarget (abs_nonneg _) (by positivity)
  have hResidual : |right - left - left * target| ≤ (35 + 5 * C) * x ^ 4 := by
    calc
      _ = |(pRight - pLeft - pLeft * target) +
          ((right - pRight) - ((left - pLeft) + (left - pLeft) * target))| := by ring_nf
      _ ≤ |pRight - pLeft - pLeft * target| +
          (|right - pRight| + (|left - pLeft| + |(left - pLeft) * target|)) := by
        exact (abs_add_le _ _).trans
          (add_le_add_left ((abs_sub _ _).trans (add_le_add_left (abs_add_le _ _) _)) _)
      _ ≤ _ := by
        linarith [add_le_add hPolyResidual (add_le_add hRight (add_le_add hLeft hCross))]
  have hApprox : |(right - left) / left - target| ≤ (70 + 10 * C) * x ^ 4 := by
    have hEquality : (right - left) / left - target = (right - left - left * target) / left := by
      field_simp
    rw [hEquality, abs_div, abs_of_pos hlPos]
    calc
      _ ≤ ((35 + 5 * C) * x ^ 4) / left := div_le_div_of_nonneg_right hResidual hlPos.le
      _ ≤ ((35 + 5 * C) * x ^ 4) / (1 / 2) :=
        div_le_div_of_nonneg_left (by positivity) (by norm_num) hl
      _ = _ := by ring
  refine ⟨hrPos, hlPos, ?_⟩
  change |Real.log (right / left) - target| ≤ comparisonError C * x ^ 4
  unfold comparisonError
  calc
    _ = |(Real.log (right / left) - (right - left) / left) +
        ((right - left) / left - target)| := by ring_nf
    _ ≤ _ := (abs_add_le _ _).trans (by linarith [add_le_add hLog hApprox])

/-- Undo the common normalization and the totient adjustment of the left count. -/
private theorem signedLogRatioOfCountEstimates {x C base totient scale right left : ℝ}
    (hx : 0 ≤ x) (hx₁ : x ≤ 1) (hC : 0 ≤ C) (hSmall : C * x ^ 4 ≤ 1 / 2)
    (hBase : 0 < base) (hTotient : 0 < totient) (hScale : 0 < scale)
    (hRight : |right / scale - rightMainTerm x| ≤ C * x ^ 4)
    (hLeft : |left * (totient / base) / scale - leftMainTerm x| ≤ C * x ^ 4) :
    0 < right ∧ 0 < left ∧
      |Real.log (right / left) + Real.log (base / totient) - signCorrection x|
        ≤ comparisonError C * x ^ 4 := by
  obtain ⟨hRightNorm, hLeftNorm, hError⟩ :=
    signedLogRatioOfNormalizedEstimates hx hx₁ hC hSmall hRight hLeft
  have hRightPos : 0 < right := by
    by_contra! h
    exact (not_lt_of_ge (div_nonpos_of_nonpos_of_nonneg h hScale.le)) hRightNorm
  have hLeftPos : 0 < left := by
    by_contra! h
    have hAdjusted := mul_nonpos_of_nonpos_of_nonneg h (div_nonneg hTotient.le hBase.le)
    exact (not_lt_of_ge (div_nonpos_of_nonpos_of_nonneg hAdjusted hScale.le)) hLeftNorm
  have hRatio : right / scale / (left * (totient / base) / scale) =
      right / left * (base / totient) := by
    field_simp
  rw [hRatio, Real.log_mul (div_ne_zero hRightPos.ne' hLeftPos.ne')
    (div_ne_zero hBase.ne' hTotient.ne')] at hError
  exact ⟨hRightPos, hLeftPos, hError⟩

/-- The manuscript's common leading scale for the two normalized counts. -/
noncomputable def comparisonScale (b : ℕ) : ℝ :=
  (b : ℝ) ^ 2 / (2 * Real.log (b : ℝ) ^ 2)

/-- The expansion variable (1/\log b). -/
noncomputable def inverseLog (b : ℕ) : ℝ := (Real.log (b : ℝ))⁻¹

/-- For a base with the two fourth-order bounds from Section 3, deduce the signed
comparison of the actual two-digit prime counts. The prime estimates providing
the two bounds and controlling the exceptional bases are explicit hypotheses
of the application, outside this deduction. -/
theorem signedComparison (b : ℕ) (hb : 2 ≤ b) (hLog : 1 ≤ Real.log (b : ℝ)) {C : ℝ}
    (hC : 0 ≤ C) (hSmall : C * inverseLog b ^ 4 ≤ 1 / 2)
    (hRight : |(rightCount b : ℝ) / comparisonScale b -
        rightMainTerm (inverseLog b)| ≤ C * inverseLog b ^ 4)
    (hLeft : |(leftCount b : ℝ) * ((b.totient : ℝ) / (b : ℝ)) / comparisonScale b -
        leftMainTerm (inverseLog b)| ≤ C * inverseLog b ^ 4) :
    0 < rightCount b ∧ 0 < leftCount b ∧
      |Real.log ((rightCount b : ℝ) / (leftCount b : ℝ)) +
        Real.log ((b : ℝ) / (b.totient : ℝ)) - signCorrection (inverseLog b)|
        ≤ comparisonError C * inverseLog b ^ 4 := by
  have hbNat : 0 < b := by omega
  have hbReal : (0 : ℝ) < b := by exact_mod_cast hbNat
  have hφ : (0 : ℝ) < b.totient := by exact_mod_cast Nat.totient_pos.mpr hbNat
  have hLogPos : 0 < Real.log (b : ℝ) := by linarith
  have hScale : 0 < comparisonScale b := by
    unfold comparisonScale
    positivity
  obtain ⟨hR, hL, hCompare⟩ := signedLogRatioOfCountEstimates
    (inv_nonneg.mpr hLogPos.le) (inv_le_one_of_one_le₀ hLog) hC hSmall
    hbReal hφ hScale hRight hLeft
  exact ⟨by exact_mod_cast hR, by exact_mod_cast hL, hCompare⟩

end TruncatablePrimes

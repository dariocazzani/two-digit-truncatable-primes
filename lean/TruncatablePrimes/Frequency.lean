import TruncatablePrimes.SignedComparison
import TruncatablePrimes.TotientPenalty
import Mathlib.Data.Finset.SymmDiff
import Mathlib.Data.Real.Archimedean

namespace TruncatablePrimes

open scoped symmDiff

/-- Bases in the given finite set with strictly more right truncations. -/
def rightWinningBases (bases : Finset ℕ) : Finset ℕ :=
  bases.filter fun b => leftCount b < rightCount b

/-- Bases in the given finite set with equal counts. -/
def tiedBases (bases : Finset ℕ) : Finset ℕ :=
  bases.filter fun b => leftCount b = rightCount b

private theorem frequencyBoundOfSigns (bases rough exceptions tail : Finset ℕ)
    (hRoughWithin : rough ⊆ bases)
    (hRight : ∀ b ∈ rough, b ∉ exceptions → b ∉ tail → leftCount b < rightCount b)
    (hLeft : ∀ b ∈ bases, b ∉ rough → b ∉ exceptions → rightCount b < leftCount b) :
    (rightWinningBases bases ∆ rough).card ≤ exceptions.card + tail.card ∧
      (tiedBases bases).card ≤ exceptions.card + tail.card := by
  have hClassify : ∀ b ∈ bases, b ∉ exceptions ∪ tail →
      (b ∈ rightWinningBases bases ↔ b ∈ rough) ∧ leftCount b ≠ rightCount b := by
    intro b hb hOutside
    have hNoException : b ∉ exceptions := fun h => hOutside (Finset.mem_union_left _ h)
    by_cases hRough : b ∈ rough
    · have hNoTail : b ∉ tail := fun h => hOutside (Finset.mem_union_right _ h)
      have h := hRight b hRough hNoException hNoTail
      have hWin : b ∈ rightWinningBases bases := Finset.mem_filter.mpr ⟨hb, h⟩
      exact ⟨iff_of_true hWin hRough, ne_of_lt h⟩
    · have h := hLeft b hb hRough hNoException
      have hNoWin : b ∉ rightWinningBases bases :=
        fun hWin => (not_lt_of_gt h) (Finset.mem_filter.mp hWin).2
      exact ⟨iff_of_false hNoWin hRough, ne_of_gt h⟩
  have hDiff : rightWinningBases bases ∆ rough ⊆ exceptions ∪ tail := by
    intro b hb
    by_contra hOutside
    rcases Finset.mem_symmDiff.mp hb with h | h
    · have hbBase := (Finset.mem_filter.mp h.1).1
      exact h.2 ((hClassify b hbBase hOutside).1.mp h.1)
    · exact h.2 ((hClassify b (hRoughWithin h.1) hOutside).1.mpr h.1)
  have hTies : tiedBases bases ⊆ exceptions ∪ tail := by
    intro b hb
    by_contra hOutside
    obtain ⟨hbBase, hbTie⟩ := Finset.mem_filter.mp hb
    exact (hClassify b hbBase hOutside).2 hbTie
  have hUnion := Finset.card_union_le exceptions tail
  exact ⟨(Finset.card_le_card hDiff).trans hUnion, (Finset.card_le_card hTies).trans hUnion⟩

private theorem signsOfCorrectionBand {right left : ℕ} {penalty lower upper : ℝ}
    (hRight : 0 < right) (hLeft : 0 < left)
    (hLower : lower < Real.log ((right : ℝ) / (left : ℝ)) + penalty)
    (hUpper : Real.log ((right : ℝ) / (left : ℝ)) + penalty < upper) :
    (penalty ≤ lower → left < right) ∧ (upper ≤ penalty → right < left) := by
  have hr : (0 : ℝ) < right := by exact_mod_cast hRight
  have hl : (0 : ℝ) < left := by exact_mod_cast hLeft
  rw [Real.log_div hr.ne' hl.ne'] at hLower hUpper
  constructor
  · intro h
    have hlog : Real.log (left : ℝ) < Real.log (right : ℝ) := by linarith
    exact_mod_cast (Real.log_lt_log_iff hl hr).mp hlog
  · intro h
    have hlog : Real.log (right : ℝ) < Real.log (left : ℝ) := by linarith
    exact_mod_cast (Real.log_lt_log_iff hr hl).mp hlog

private theorem correctionBand {H h corrected : ℝ}
    (hH : 16 ≤ H) (hLo : H ≤ h) (hHi : h ≤ H + 1)
    (hError : |corrected - signCorrection h⁻¹| ≤ 1 / (32 * H ^ 2)) :
    (3 / 8) / H ^ 2 < corrected ∧ corrected < 1 / H ^ 2 := by
  have hHp : 0 < H := by linarith
  have hhp : 0 < h := hHp.trans_le hLo
  have hH2p : 0 < H ^ 2 := by positivity
  have hh2p : 0 < h ^ 2 := by positivity
  have hHsq : H ^ 2 ≤ h ^ 2 := pow_le_pow_left₀ hHp.le hLo _
  have hs : h ≤ (17 / 16) * H := by linarith
  have hsq := pow_le_pow_left₀ hhp.le hs 2
  have hbnd : h ^ 2 ≤ (6 / 5) * H ^ 2 := by nlinarith [sq_nonneg H]
  have hlo :
      (5 / 12) / H ^ 2 ≤ (1 / 2) / h ^ 2 := by
    apply (div_le_div_iff₀ hH2p hh2p).mpr
    linarith
  have hhi :
      (1 / 2) / h ^ 2 ≤ (1 / 2) / H ^ 2 := by
    apply (div_le_div_iff₀ hh2p hH2p).mpr
    linarith
  have hcubic : (9 / 4) / h ^ 3 ≤ (9 / 64) / h ^ 2 := by
    apply (div_le_div_iff₀ (by positivity) hh2p).mpr
    have hmul := mul_le_mul_of_nonneg_right (hH.trans hLo) hh2p.le
    nlinarith
  have hcuH : (9 / 64) / h ^ 2 ≤ (9 / 64) / H ^ 2 := by
    apply (div_le_div_iff₀ hh2p hH2p).mpr
    linarith
  have hequiv : signCorrection h⁻¹ = (1 / 2) / h ^ 2 + (9 / 4) / h ^ 3 := by
    unfold signCorrection
    field_simp
  have herr : 1 / (32 * H ^ 2) = (1 / 32) / H ^ 2 := by field_simp
  rw [hequiv, herr] at hError
  obtain ⟨hErrLo, hErrHi⟩ := abs_le.mp hError
  have hMarginLo : (3 / 8) / H ^ 2 < (5 / 12 - 1 / 32) / H ^ 2 :=
    (div_lt_div_iff_of_pos_right hH2p).mpr (by norm_num)
  have hMarginHi : (1 / 2 + 9 / 64 + 1 / 32) / H ^ 2 < 1 / H ^ 2 :=
    (div_lt_div_iff_of_pos_right hH2p).mpr (by norm_num)
  rw [sub_div] at hMarginLo
  rw [add_div, add_div] at hMarginHi
  constructor
  · have : 0 ≤ (9 / 4) / h ^ 3 := by positivity
    linarith
  · linarith

/-- Bases in the given finite set without prime divisors at or below the cutoff. -/
noncomputable def roughBases (bases : Finset ℕ) (cutoff : ℝ) : Finset ℕ :=
  bases.filter fun b => ∀ p ∈ b.primeFactors, cutoff < (p : ℝ)

/-- The rough bases whose reciprocal prime-factor sum exceeds the Section 4 threshold. -/
noncomputable def roughReciprocalTail (bases : Finset ℕ) (H : ℝ) : Finset ℕ :=
  (roughBases bases (H ^ 2)).filter fun b => 1 / (4 * H ^ 2) < primeReciprocalSum b

/-- Outside the analytic exceptions and the reciprocal tail, right winners are
exactly the rough bases, and there are no ties. The conclusion bounds the
number of disagreements and ties in the given finite set. -/
theorem frequencyReduction (bases exceptions : Finset ℕ) {H : ℝ} (hH : 16 ≤ H)
    (hRange : ∀ b ∈ bases, H ≤ Real.log (b : ℝ) ∧ Real.log (b : ℝ) ≤ H + 1)
    (hEstimate : ∀ b ∈ bases, b ∉ exceptions → 0 < rightCount b ∧ 0 < leftCount b ∧
      |Real.log ((rightCount b : ℝ) / (leftCount b : ℝ)) + totientPenalty b -
        signCorrection (inverseLog b)| ≤ 1 / (32 * H ^ 2)) :
    (rightWinningBases bases ∆ roughBases bases (H ^ 2)).card ≤
        exceptions.card + (roughReciprocalTail bases H).card ∧
      (tiedBases bases).card ≤ exceptions.card + (roughReciprocalTail bases H).card := by
  have hSq : (2 : ℝ) < H ^ 2 := by
    have h := pow_le_pow_left₀ (show (0 : ℝ) ≤ 16 by norm_num) hH 2
    linarith
  have signs (b : ℕ) (hb : b ∈ bases) (hExc : b ∉ exceptions) :
      0 < b ∧
        (totientPenalty b ≤ (3 / 8) / H ^ 2 → leftCount b < rightCount b) ∧
        (1 / H ^ 2 ≤ totientPenalty b → rightCount b < leftCount b) := by
    obtain ⟨hLo, hHi⟩ := hRange b hb
    obtain ⟨hR, hL, hError⟩ := hEstimate b hb hExc
    have hPositive : 0 < b := by
      by_contra! h
      have hb0 : b = 0 := by omega
      simp [hb0] at hLo
      linarith
    obtain ⟨hLower, hUpper⟩ := correctionBand hH hLo hHi hError
    exact ⟨hPositive, signsOfCorrectionBand hR hL hLower hUpper⟩
  apply frequencyBoundOfSigns bases _ exceptions _ (Finset.filter_subset _ _)
  · intro b hRough hExc hTail
    obtain ⟨hb, hPrimeFactors⟩ := Finset.mem_filter.mp hRough
    obtain ⟨hbPos, hRight, _⟩ := signs b hb hExc
    have hSum : primeReciprocalSum b ≤ 1 / (4 * H ^ 2) := by
      apply le_of_not_gt
      intro h
      exact hTail (Finset.mem_filter.mpr ⟨hRough, h⟩)
    have hLarge (p : ℕ) (hp : p ∈ b.primeFactors) : 3 ≤ p := by
      have hpReal : (2 : ℝ) < p := hSq.trans (hPrimeFactors p hp)
      exact Nat.succ_le_of_lt (by exact_mod_cast hpReal)
    apply hRight
    calc
      totientPenalty b ≤ 3 / 2 * primeReciprocalSum b := totientPenaltyLe hbPos hLarge
      _ ≤ (3 / 2) * (1 / (4 * H ^ 2)) := mul_le_mul_of_nonneg_left hSum (by norm_num)
      _ = (3 / 8) / H ^ 2 := by ring
  · intro b hb hNotRough hExc
    obtain ⟨hbPos, _, hLeft⟩ := signs b hb hExc
    have : ¬ ∀ p ∈ b.primeFactors, H ^ 2 < (p : ℝ) :=
      fun h => hNotRough (Finset.mem_filter.mpr ⟨hb, h⟩)
    push_neg at this
    obtain ⟨p, hp, hpSmall⟩ := this
    have hpPos : (0 : ℝ) < p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos
    exact hLeft ((one_div_le_one_div_of_le hpPos hpSmall).trans (oneDivLeTotientPenalty hbPos hp))

/-- Integer bases in the half-open interval \([B,2B)\). -/
noncomputable def dyadicBases (B : ℝ) : Finset ℕ := Finset.Ico ⌈B⌉₊ ⌈2 * B⌉₊

theorem memDyadicBases {B : ℝ} {b : ℕ} :
    b ∈ dyadicBases B ↔ B ≤ (b : ℝ) ∧ (b : ℝ) < 2 * B := by
  rw [dyadicBases, Finset.mem_Ico, Nat.ceil_le, Nat.lt_ceil]

/-- Apply the finite reduction to the dyadic interval and the fourth-order
error in the signed comparison theorem. -/
theorem dyadicFrequencyReduction (B : ℝ) (hB : 0 < B) (hH : 16 ≤ Real.log B)
    (exceptions : Finset ℕ) {K : ℝ} (hK : 0 ≤ K) (hSmall : 32 * K ≤ Real.log B ^ 2)
    (hEstimate : ∀ b ∈ dyadicBases B, b ∉ exceptions → 0 < rightCount b ∧ 0 < leftCount b ∧
      |Real.log ((rightCount b : ℝ) / (leftCount b : ℝ)) + totientPenalty b -
        signCorrection (inverseLog b)| ≤ K * inverseLog b ^ 4) :
    let bases := dyadicBases B
    let H := Real.log B
    (rightWinningBases bases ∆ roughBases bases (H ^ 2)).card ≤
        exceptions.card + (roughReciprocalTail bases H).card ∧
      (tiedBases bases).card ≤ exceptions.card + (roughReciprocalTail bases H).card := by
  let H := Real.log B
  have hHPos : 0 < H := by dsimp [H]; linarith
  have hRange (b : ℕ) (hb : b ∈ dyadicBases B) :
      H ≤ Real.log (b : ℝ) ∧ Real.log (b : ℝ) ≤ H + 1 := by
    obtain ⟨hLoReal, hHiReal⟩ := memDyadicBases.mp hb
    refine ⟨Real.log_le_log hB hLoReal, ?_⟩
    calc
      _ ≤ Real.log (2 * B) := Real.log_le_log (hB.trans_le hLoReal) hHiReal.le
      _ = Real.log 2 + H := Real.log_mul (by norm_num) hB.ne'
      _ ≤ H + 1 := by linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
  have hErrorAtH : K * H⁻¹ ^ 4 ≤ 1 / (32 * H ^ 2) := by
    rw [inv_pow, ← div_eq_mul_inv]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    calc
      _ = (32 * K) * H ^ 2 := by ring
      _ ≤ H ^ 2 * H ^ 2 := mul_le_mul_of_nonneg_right hSmall (sq_nonneg H)
      _ = _ := by ring
  apply frequencyReduction (dyadicBases B) exceptions hH hRange
  intro b hb hExc
  obtain ⟨hRight, hLeft, hError⟩ := hEstimate b hb hExc
  have hLo := (hRange b hb).1
  have hLogPos := hHPos.trans_le hLo
  have hInv : inverseLog b ≤ H⁻¹ := (inv_le_inv₀ hLogPos hHPos).mpr hLo
  have hInvNonneg : 0 ≤ inverseLog b := inv_nonneg.mpr hLogPos.le
  have hPow := pow_le_pow_left₀ hInvNonneg hInv 4
  exact ⟨hRight, hLeft, hError.trans ((mul_le_mul_of_nonneg_left hPow hK).trans hErrorAtH)⟩

/-- Each base in the reciprocal tail contributes at least the threshold to the sum. -/
theorem reciprocalTailBound (bases : Finset ℕ) (H : ℝ) :
    ((roughReciprocalTail bases H).card : ℝ) / (4 * H ^ 2) ≤
      ∑ b ∈ roughBases bases (H ^ 2), primeReciprocalSum b := by
  calc
    _ = ∑ _b ∈ roughReciprocalTail bases H, 1 / (4 * H ^ 2) := by
      simp [nsmul_eq_mul, div_eq_mul_inv]
    _ ≤ ∑ b ∈ roughReciprocalTail bases H, primeReciprocalSum b :=
      Finset.sum_le_sum fun _ hb => (Finset.mem_filter.mp hb).2.le
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (by
      intro b _ _
      exact Finset.sum_nonneg fun p _ => div_nonneg zero_le_one (Nat.cast_nonneg p))

end TruncatablePrimes

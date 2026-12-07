import TruncatablePrimes.Frequency
import Mathlib.Analysis.PSeries

namespace TruncatablePrimes

private theorem dyadicBasesCardLe {B : ℝ} (hB : 0 < B) : ((dyadicBases B).card : ℝ) ≤ 2 * B := by
  have hCeilPos : 0 < ⌈B⌉₊ := Nat.lt_ceil.mpr (by simpa only [Nat.cast_zero] using hB)
  have hLower : (1 : ℝ) ≤ (⌈B⌉₊ : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hCeilPos
  have hEndpoints : ⌈B⌉₊ ≤ ⌈2 * B⌉₊ := Nat.ceil_mono (by linarith)
  rw [dyadicBases, Nat.card_Ico, Nat.cast_sub hEndpoints]
  linarith [Nat.ceil_lt_add_one (show 0 ≤ 2 * B by positivity)]

/-- Rough integers in the dyadic interval divisible by the given prime. -/
noncomputable def roughMultiples (B cutoff : ℝ) (p : ℕ) : Finset ℕ :=
  (roughBases (dyadicBases B) cutoff).filter fun b => p ∈ b.primeFactors

private theorem mulMemRoughMultiplesIff (B cutoff : ℝ) {p : ℕ} (hB : 0 < B)
    (hp : p.Prime) (hcutoff : cutoff < (p : ℝ)) (m : ℕ) :
    p * m ∈ roughMultiples B cutoff p ↔ m ∈ roughBases (dyadicBases (B / (p : ℝ))) cutoff := by
  have hpReal : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hScale : p * m ∈ dyadicBases B ↔ m ∈ dyadicBases (B / (p : ℝ)) := by
    simp only [memDyadicBases, Nat.cast_mul]
    rw [show 2 * (B / (p : ℝ)) = (2 * B) / (p : ℝ) by ring,
      div_le_iff₀ hpReal, lt_div_iff₀ hpReal, mul_comm (m : ℝ) (p : ℝ)]
  have hFactors (hm : m ∈ dyadicBases (B / (p : ℝ))) :
      (p * m).primeFactors = {p} ∪ m.primeFactors := by
    have hmReal : (0 : ℝ) < m := (div_pos hB hpReal).trans_le (memDyadicBases.mp hm).1
    have hmPos : 0 < m := by exact_mod_cast hmReal
    rw [Nat.primeFactors_mul hp.ne_zero hmPos.ne', hp.primeFactors]
  simp only [roughMultiples, roughBases, Finset.mem_filter, hScale]
  constructor
  · rintro ⟨⟨hm, hRough⟩, _⟩
    rw [hFactors hm] at hRough
    exact ⟨hm, fun q hq => hRough q (Finset.mem_union_right _ hq)⟩
  · rintro ⟨hm, hRough⟩
    rw [hFactors hm]
    refine ⟨⟨hm, ?_⟩, Finset.mem_union_left _ (Finset.mem_singleton_self p)⟩
    intro q hq
    rcases Finset.mem_union.mp hq with hq | hq
    · obtain rfl := Finset.mem_singleton.mp hq
      exact hcutoff
    · exact hRough q hq

/-- Multiplication by the prime identifies rough multiples with a scaled rough interval. -/
theorem roughMultiplesCard (B cutoff : ℝ) {p : ℕ} (hB : 0 < B) (hp : p.Prime)
    (hcutoff : cutoff < (p : ℝ)) :
    (roughMultiples B cutoff p).card = (roughBases (dyadicBases (B / (p : ℝ))) cutoff).card := by
  symm
  refine Finset.card_bij (fun m _ => p * m)
    (fun m hm => (mulMemRoughMultiplesIff B cutoff hB hp hcutoff m).mpr hm) ?_ ?_
  · intro m _ n _ h
    exact Nat.eq_of_mul_eq_mul_left hp.pos h
  · intro b hb
    obtain ⟨m, rfl⟩ := Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp hb).2
    exact ⟨m, (mulMemRoughMultiplesIff B cutoff hB hp hcutoff m).mp hb, rfl⟩


/-- Prime divisors that can occur in a rough base in the dyadic interval. -/
noncomputable def roughPrimeCandidates (B cutoff : ℝ) : Finset ℕ :=
  (Finset.range ⌈2 * B⌉₊).filter fun p => p.Prime ∧ cutoff < (p : ℝ)

/-- Reindex the reciprocal weight of the rough bases by their distinct prime divisors. -/
theorem roughReciprocalSum_eq_sum_roughMultiples (B cutoff : ℝ) :
    ∑ b ∈ roughBases (dyadicBases B) cutoff, primeReciprocalSum b =
      ∑ p ∈ roughPrimeCandidates B cutoff, ((roughMultiples B cutoff p).card : ℝ) *
        (1 / (p : ℝ)) := by
  classical
  let bases := roughBases (dyadicBases B) cutoff
  let primes := roughPrimeCandidates B cutoff
  have hFactors (b : ℕ) (hb : b ∈ bases) :
      primes.filter (fun p => p ∈ b.primeFactors) = b.primeFactors := by
    ext p
    rw [Finset.mem_filter]
    refine ⟨And.right, fun hp => ⟨?_, hp⟩⟩
    obtain ⟨hDyadic, hRough⟩ := Finset.mem_filter.mp hb
    have hUpper := (Finset.mem_Ico.mp hDyadic).2
    obtain ⟨hPrime, hDivides, hNonzero⟩ := Nat.mem_primeFactors.mp hp
    change p ∈ (Finset.range ⌈2 * B⌉₊).filter _
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
      ((Nat.le_of_dvd (Nat.pos_of_ne_zero hNonzero) hDivides).trans_lt hUpper),
      hPrime, hRough p hp⟩
  change (∑ b ∈ bases, primeReciprocalSum b) =
    ∑ p ∈ primes, ((roughMultiples B cutoff p).card : ℝ) * (1 / (p : ℝ))
  calc
    _ = ∑ b ∈ bases, ∑ p ∈ primes, if p ∈ b.primeFactors then 1 / (p : ℝ) else 0 := by
      apply Finset.sum_congr rfl
      intro b hb
      rw [← Finset.sum_filter, hFactors b hb, primeReciprocalSum]
    _ = ∑ p ∈ primes, ∑ b ∈ bases, if p ∈ b.primeFactors then 1 / (p : ℝ) else 0 :=
      Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro p _
      rw [← Finset.sum_filter]
      simp [bases, roughMultiples, nsmul_eq_mul]


private theorem reciprocalSquareTail (primes : Finset ℕ) {x : ℝ} (hx : 0 < x)
    (hRange : ∀ p ∈ primes, x < (p : ℝ)) :
    (∑ p ∈ primes, 1 / (p : ℝ) ^ 2) ≤ 2 / x := by
  let last := primes.sup id + 1
  have hSubset : primes ⊆ Finset.Ioo ⌊x⌋₊ last := by
    intro p hp
    have hLo : ⌊x⌋₊ < p := by
      exact_mod_cast (Nat.floor_le hx.le).trans_lt (hRange p hp)
    have hHi : p ≤ primes.sup id := Finset.le_sup (f := id) hp
    exact Finset.mem_Ioo.mpr ⟨hLo, Nat.lt_succ_of_le hHi⟩
  calc
    _ ≤ ∑ p ∈ Finset.Ioo ⌊x⌋₊ last, 1 / (p : ℝ) ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg hSubset (fun _ _ _ => by positivity)
    _ ≤ 2 / ((⌊x⌋₊ : ℕ) + 1 : ℝ) := by
      simpa only [one_div] using sum_Ioo_inv_sq_le (α := ℝ) ⌊x⌋₊ last
    _ ≤ 2 / x := div_le_div_of_nonneg_left (by norm_num) hx (Nat.lt_floor_add_one x).le

/-- Bound the total weight using the rough count on intervals starting at or above
the square root. Larger prime factors contribute at most four times that square root. -/
theorem roughReciprocalWeightBound (B cutoff : ℝ) (hB : 0 < B) {A : ℝ}
    (hRough : ∀ T : ℝ, Real.sqrt B ≤ T →
      ((roughBases (dyadicBases T) cutoff).card : ℝ) ≤ A * T) :
    (∑ b ∈ roughBases (dyadicBases B) cutoff, primeReciprocalSum b) ≤
      A * B * (∑ p ∈ (roughPrimeCandidates B cutoff).filter (fun p : ℕ => (p : ℝ) ≤ Real.sqrt B),
        1 / (p : ℝ) ^ 2) + 4 * Real.sqrt B := by
  classical
  let primes := roughPrimeCandidates B cutoff
  let small := primes.filter (fun p : ℕ => (p : ℝ) ≤ Real.sqrt B)
  let large := primes.filter (fun p : ℕ => Real.sqrt B < (p : ℝ))
  let weight (p : ℕ) : ℝ := ((roughMultiples B cutoff p).card : ℝ) * (1 / (p : ℝ))
  have hSqrtPos : 0 < Real.sqrt B := Real.sqrt_pos.2 hB
  have hSquare : Real.sqrt B ^ 2 = B := Real.sq_sqrt hB.le
  have hPrime (p : ℕ) (hp : p ∈ primes) : p.Prime ∧ cutoff < (p : ℝ) :=
    (Finset.mem_filter.mp hp).2
  have hSplit : (∑ p ∈ small, weight p) + (∑ p ∈ large, weight p) = ∑ p ∈ primes, weight p := by
    simpa only [small, large, not_le] using
      Finset.sum_filter_add_sum_filter_not primes (fun p : ℕ => (p : ℝ) ≤ Real.sqrt B) weight
  have hSmallBound : (∑ p ∈ small, weight p) ≤ A * B * (∑ p ∈ small, 1 / (p : ℝ) ^ 2) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro p hp
    obtain ⟨hpMem, hpSmall⟩ := Finset.mem_filter.mp hp
    obtain ⟨hpPrime, hpCutoff⟩ := hPrime p hpMem
    have hpPos : (0 : ℝ) < p := by exact_mod_cast hpPrime.pos
    have hScale : Real.sqrt B ≤ B / (p : ℝ) := by
      apply (le_div_iff₀ hpPos).mpr
      calc
        _ ≤ Real.sqrt B * Real.sqrt B := mul_le_mul_of_nonneg_left hpSmall hSqrtPos.le
        _ = B := by rw [← pow_two, hSquare]
    dsimp [weight]
    rw [roughMultiplesCard B cutoff hB hpPrime hpCutoff]
    calc
      _ ≤ (A * (B / (p : ℝ))) * (1 / (p : ℝ)) :=
        mul_le_mul_of_nonneg_right (hRough _ hScale) (by positivity)
      _ = _ := by field_simp
  have hLargeBound : (∑ p ∈ large, weight p) ≤ 4 * Real.sqrt B := by
    calc
      _ ≤ 2 * B * (∑ p ∈ large, 1 / (p : ℝ) ^ 2) := by
        rw [Finset.mul_sum]
        apply Finset.sum_le_sum
        intro p hp
        obtain ⟨hpPrime, hpCutoff⟩ := hPrime p (Finset.mem_filter.mp hp).1
        have hpPos : (0 : ℝ) < p := by exact_mod_cast hpPrime.pos
        have hCard : ((roughBases (dyadicBases (B / (p : ℝ))) cutoff).card : ℝ) ≤
            2 * (B / (p : ℝ)) := by
          apply le_trans _ (dyadicBasesCardLe (div_pos hB hpPos))
          exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
        dsimp [weight]
        rw [roughMultiplesCard B cutoff hB hpPrime hpCutoff]
        calc
          _ ≤ (2 * (B / (p : ℝ))) * (1 / (p : ℝ)) :=
            mul_le_mul_of_nonneg_right hCard (by positivity)
          _ = _ := by field_simp
      _ ≤ 2 * B * (2 / Real.sqrt B) := mul_le_mul_of_nonneg_left
        (reciprocalSquareTail large hSqrtPos (fun _ hp => (Finset.mem_filter.mp hp).2)) (by positivity)
      _ = _ := by field_simp; nlinarith [hSquare]
  rw [roughReciprocalSum_eq_sum_roughMultiples]
  change (∑ p ∈ primes, weight p) ≤ _
  rw [← hSplit]
  exact add_le_add hSmallBound hLargeBound

end TruncatablePrimes

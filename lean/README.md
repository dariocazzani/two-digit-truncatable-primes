# Lean companion to the truncatable-primes proof

This package uses Lean 4.24.0 and the Mathlib revision in [lake-manifest.json](lake-manifest.json). With Elan installed, run from this directory:

```sh
lake exe cache get
lake --wfail build
```

The cache is optional and avoids rebuilding Mathlib from source. The build checks the base-ten example and treats warnings, including warnings for admitted proofs, as errors.

| Manuscript step | Lean declaration |
|---|---|
| Count primes before and after the indicated truncation, and convert to digit pairs | [Finite.lean](TruncatablePrimes/Finite.lean), rightCountByDigits and leftCountByDigits |
| A prime final digit of a two-digit prime is coprime to the base | [Finite.lean](TruncatablePrimes/Finite.lean), primeRemainderCoprime |
| Disjoint windows consume their full widths in the exceptional set | [Finite.lean](TruncatablePrimes/Finite.lean), exceptionalCount |
| Derive the signed logarithmic ratio, with the totient term and a fourth-order error | [SignedComparison.lean](TruncatablePrimes/SignedComparison.lean), signedComparison |
| Express the totient penalty using distinct prime factors and bound it by reciprocals | [TotientPenalty.lean](TruncatablePrimes/TotientPenalty.lean), totientPenalty_eq_sum, oneDivLeTotientPenalty and totientPenaltyLe |
| On a dyadic interval, bound the disagreements with the rough-base prediction and the ties | [Frequency.lean](TruncatablePrimes/Frequency.lean), dyadicFrequencyReduction |
| Bound the number of rough bases above the reciprocal-sum threshold by their total weight | [Frequency.lean](TruncatablePrimes/Frequency.lean), reciprocalTailBound |
| Count rough multiples on the scaled interval and add their reciprocal weights prime by prime | [RoughWeights.lean](TruncatablePrimes/RoughWeights.lean), roughMultiplesCard and roughReciprocalSum_eq_sum_roughMultiples |
| Bound the total reciprocal weight using a uniform rough-count bound and an explicit large-prime remainder | [RoughWeights.lean](TruncatablePrimes/RoughWeights.lean), roughReciprocalWeightBound |

The inputs to signedComparison are fourth-order bounds for the two normalized prime counts. Its conclusion uses the actual counts and Euler's totient. The dyadic reduction assumes positive counts and the signed estimate outside a supplied exceptional set. The weighted estimate takes a uniform upper bound of $AT$ for the rough count on $[T,2T)$ whenever $T \ge \sqrt B$. For prime divisors above $\sqrt B$, Lean checks an upper bound of $4\sqrt B$ on their total weight.

The manuscript supplies the normalized estimates, the exceptional-set bound, the rough-base count, and the reciprocal-square estimate for the smaller primes. It also carries out the cumulative dyadic summation and proves the semiprime theorem.

To inspect what the Lean declarations depend on:

```sh
lake env lean --error=warning --stdin <<'EOF'
import TruncatablePrimes
#print axioms TruncatablePrimes.rightCountByDigits
#print axioms TruncatablePrimes.leftCountByDigits
#print axioms TruncatablePrimes.primeRemainderCoprime
#print axioms TruncatablePrimes.exceptionalCount
#print axioms TruncatablePrimes.signedComparison
#print axioms TruncatablePrimes.totientPenalty_eq_sum
#print axioms TruncatablePrimes.oneDivLeTotientPenalty
#print axioms TruncatablePrimes.totientPenaltyLe
#print axioms TruncatablePrimes.frequencyReduction
#print axioms TruncatablePrimes.memDyadicBases
#print axioms TruncatablePrimes.dyadicFrequencyReduction
#print axioms TruncatablePrimes.reciprocalTailBound
#print axioms TruncatablePrimes.roughMultiplesCard
#print axioms TruncatablePrimes.roughReciprocalSum_eq_sum_roughMultiples
#print axioms TruncatablePrimes.roughReciprocalWeightBound
EOF
```

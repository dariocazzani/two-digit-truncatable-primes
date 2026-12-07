import Mathlib.Data.Finset.Prod
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Order.Interval.Finset.Nat

namespace TruncatablePrimes

/-- The right-truncatable primes among integers with exactly two base-\(b\) digits. -/
def rightCount (b : ℕ) : ℕ :=
  ((Finset.Ico b (b * b)).filter fun n => (n / b).Prime ∧ n.Prime).card

/-- The left-truncatable primes among integers with exactly two base-\(b\) digits.
Primality of the last digit excludes zero. -/
def leftCount (b : ℕ) : ℕ :=
  ((Finset.Ico b (b * b)).filter fun n => (n % b).Prime ∧ n.Prime).card

private theorem digitRoundTrip {b a d : ℕ} (hb : 0 < b) (hd : d < b) :
    ((b * a + d) / b, (b * a + d) % b) = (a, d) := by
  refine Prod.ext ?_ ?_
  · exact (Nat.mul_add_div hb _ _).trans (by simp [Nat.div_eq_of_lt hd])
  · rw [Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hd]

private theorem pairBounds {b a d : ℕ} (ha : 1 ≤ a) (hab : a < b) (hdb : d < b) :
    b ≤ b * a + d ∧ b * a + d < b * b := by
  constructor
  · calc
      b = b * 1 := (Nat.mul_one b).symm
      _ ≤ b * a := Nat.mul_le_mul_left b ha
      _ ≤ b * a + d := Nat.le_add_right _ _
  · calc
      b * a + d < b * a + b := Nat.add_lt_add_left hdb _
      _ = b * (a + 1) := (Nat.mul_succ b a).symm
      _ ≤ b * b := Nat.mul_le_mul_left b (Nat.succ_le_of_lt hab)

private theorem countByDigits (b : ℕ) (hb : 0 < b) (accept : ℕ → ℕ → ℕ → Prop)
    [∀ n a d, Decidable (accept n a d)] :
    ((Finset.Ico b (b * b)).filter fun n => accept n (n / b) (n % b)).card =
      (((Finset.Ico 1 b) ×ˢ (Finset.range b)).filter fun ad =>
        accept (b * ad.1 + ad.2) ad.1 ad.2).card := by
  symm
  refine Finset.card_nbij' (fun ad => b * ad.1 + ad.2) (fun n => (n / b, n % b)) ?_ ?_ ?_ ?_
  · rintro ⟨a, d⟩ hdigit
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_Ico,
      Finset.mem_range] at hdigit ⊢
    obtain ⟨⟨⟨ha, hab⟩, hdb⟩, haccept⟩ := hdigit
    have hround := digitRoundTrip (a := a) hb hdb
    have hquot : (b * a + d) / b = a := congrArg Prod.fst hround
    have hrem : (b * a + d) % b = d := congrArg Prod.snd hround
    exact ⟨pairBounds ha hab hdb, by simpa only [hquot, hrem]⟩
  · intro n hn
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ico, Finset.mem_product,
      Finset.mem_range] at hn ⊢
    refine ⟨⟨⟨(Nat.le_div_iff_mul_le hb).2 (by simpa using hn.1.1),
      (Nat.div_lt_iff_lt_mul hb).2 hn.1.2⟩, Nat.mod_lt _ hb⟩, ?_⟩
    simpa only [Nat.div_add_mod] using hn.2
  · rintro ⟨a, d⟩ hdigit
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hdigit
    exact digitRoundTrip hb hdigit.1.2
  · intro n _
    exact Nat.div_add_mod n b

/-- The right count equals the count of digit pairs with a prime leading digit. -/
theorem rightCountByDigits (b : ℕ) (hb : 0 < b) :
    rightCount b =
      (((Finset.Ico 1 b) ×ˢ (Finset.range b)).filter fun ad =>
        ad.1.Prime ∧ (b * ad.1 + ad.2).Prime).card :=
  countByDigits b hb fun n a _ => a.Prime ∧ n.Prime

/-- The left count equals the count of digit pairs with a prime final digit. -/
theorem leftCountByDigits (b : ℕ) (hb : 0 < b) :
    leftCount b =
      (((Finset.Ico 1 b) ×ˢ (Finset.range b)).filter fun ad =>
        ad.2.Prime ∧ (b * ad.1 + ad.2).Prime).card :=
  countByDigits b hb fun n _ d => d.Prime ∧ n.Prime

/-- A prime left-truncation of a prime of at least two digits is a reduced residue. -/
theorem primeRemainderCoprime {b n : ℕ} (hb : 0 < b) (hn : b ≤ n)
    (hprime : n.Prime) (hd : (n % b).Prime) : (n % b).Coprime b := by
  apply hd.coprime_iff_not_dvd.mpr
  intro hdiv
  have hsum : n % b ∣ b * (n / b) + n % b :=
    Nat.dvd_add (hdiv.trans (Nat.dvd_mul_right _ _)) (dvd_refl _)
  have hnDiv : n % b ∣ n := by
    simpa only [Nat.div_add_mod] using hsum
  rcases (Nat.dvd_prime hprime).mp hnDiv with h | h
  · exact hd.ne_one h
  · exact (not_lt_of_ge hn) (h ▸ Nat.mod_lt n hb)

/-- Disjoint digit-block windows with no good start account for their full widths
in a finite exceptional set. -/
theorem exceptionalCount {b width : ℕ} (hb : 0 < b) (hwidth : width ≤ b)
    (bad exceptional : Finset ℕ)
    (allExceptional : ∀ p ∈ bad, ∀ s < width, b * p + s ∈ exceptional) :
    bad.card * width ≤ exceptional.card := by
  let windows := bad ×ˢ Finset.range width
  let start : ℕ × ℕ → ℕ := fun ps => b * ps.1 + ps.2
  have hinj : Set.InjOn start windows := by
    rintro ⟨p, s⟩ hp ⟨q, t⟩ hq heq
    have hs : s < b := (Finset.mem_range.mp (Finset.mem_product.mp hp).2).trans_le hwidth
    have ht : t < b := (Finset.mem_range.mp (Finset.mem_product.mp hq).2).trans_le hwidth
    simpa only [start, digitRoundTrip hb hs, digitRoundTrip hb ht] using
      congrArg (fun x : ℕ => (x / b, x % b)) heq
  calc
    bad.card * width = windows.card := by simp [windows]
    _ = (windows.image start).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ exceptional.card := by
      apply Finset.card_le_card
      intro x hx
      obtain ⟨⟨p, s⟩, hps, rfl⟩ := Finset.mem_image.mp hx
      exact allExceptional p (Finset.mem_product.mp hps).1 s
        (Finset.mem_range.mp (Finset.mem_product.mp hps).2)

example : rightCount 10 = 9 ∧ leftCount 10 = 11 := by decide

end TruncatablePrimes

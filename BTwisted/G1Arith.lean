import BTwisted.G1Mobius
import BTwisted.Defs

/-!
# The arithmetic constant `A_b = ρ(|b|) / ζ(2)`

`∑_e μ(e) gcd(d, e) / e² = (6/π²) ∏_{p ∣ d} p/(p+1)` (Euler products), and
`∑_{d ∣ B} φ(d)/d ∏_{p ∣ d} p/(p+1) = ∏_{p^e ∥ B} (1 + e (p-1)/(p+1)) = ρ(B)`.
-/

open Real Finset ArithmeticFunction

namespace BTwisted

lemma ad_zero (d : ℕ) : ad d 0 = 0 := by unfold ad; simp

lemma ad_one (d : ℕ) : ad d 1 = 1 := by unfold ad; simp

lemma ad_mul (d : ℕ) {m n : ℕ} (h : Nat.Coprime m n) : ad d (m * n) = ad d m * ad d n := by
  rcases Nat.eq_zero_or_pos m with hm | hm
  · subst hm; rw [zero_mul, ad_zero, zero_mul]
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn; rw [mul_zero, ad_zero, mul_zero]
  unfold ad
  rw [isMultiplicative_moebius.map_mul_of_coprime h, Nat.Coprime.gcd_mul d h]
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  push_cast
  field_simp

lemma summable_norm_ad {d : ℕ} (hd : 1 ≤ d) : Summable (fun e => ‖ad d e‖) := by
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun e => (abs_ad_le hd e)) ?_
  have := (Real.summable_one_div_nat_pow.2 (by norm_num : 1 < 2)).mul_left (d : ℝ)
  exact this.congr (fun e => by rw [mul_one_div])

lemma tsum_ad_prime_pow (d : ℕ) {p : ℕ} (hp : p.Prime) :
    ∑' k, ad d (p ^ k) = 1 - (Nat.gcd d p : ℝ) / (p : ℝ) ^ 2 := by
  rw [tsum_eq_sum (s := range 2)]
  · rw [Finset.sum_range_succ, Finset.sum_range_one, pow_zero, pow_one, ad_one]
    unfold ad
    rw [moebius_apply_prime hp]
    push_cast; ring
  · intro k hk
    rw [mem_range, not_lt] at hk
    unfold ad
    rw [moebius_apply_prime_pow hp (by omega), if_neg (by omega)]
    simp

/-- The local factor at `p`. -/
lemma hasProd_ad {d : ℕ} (hd : 1 ≤ d) :
    HasProd (fun p : Nat.Primes => 1 - (Nat.gcd d p : ℝ) / (p : ℝ) ^ 2) (∑' e, ad d e) := by
  have := EulerProduct.eulerProduct_hasProd (f := ad d) (ad_one d) (fun h => ad_mul d h)
    (summable_norm_ad hd) (ad_zero d)
  convert this using 2 with p
  exact (tsum_ad_prime_pow d p.2).symm

/-- `n ↦ 1/n²` as a monoid-with-zero hom. -/
noncomputable def invSq : ℕ →*₀ ℝ where
  toFun n := ((n : ℝ) ^ 2)⁻¹
  map_zero' := by simp
  map_one' := by simp
  map_mul' m n := by push_cast; rw [mul_pow, mul_inv]

lemma hasProd_zeta_two :
    HasProd (fun p : Nat.Primes => (1 - ((p : ℝ) ^ 2)⁻¹)⁻¹) (π ^ 2 / 6) := by
  have hs : Summable (fun n => ‖invSq n‖) := by
    have := Real.summable_one_div_nat_pow.2 (by norm_num : 1 < 2)
    refine this.congr (fun n => ?_)
    simp [invSq]
  have := EulerProduct.eulerProduct_completely_multiplicative_hasProd hs
  have e : ∑' n, invSq n = π ^ 2 / 6 := by
    rw [← hasSum_zeta_two.tsum_eq]; congr 1; ext n; simp [invSq]
  rw [e] at this
  exact this

/-- `∑_e μ(e) gcd(d, e)/e² · π²/6 = ∏_{p ∣ d} p/(p+1)`. -/
theorem tsum_ad_eq {d : ℕ} (hd : 1 ≤ d) :
    (∑' e, ad d e) * (π ^ 2 / 6) = ∏ p ∈ d.primeFactors, (p : ℝ) / (p + 1) := by
  have h := (hasProd_ad hd).mul hasProd_zeta_two
  set r' : ℕ → ℝ := fun p => if p ∣ d then (p : ℝ) / (p + 1) else 1
  have hr' : ∀ q, r' q = if q ∣ d then (q : ℝ) / (q + 1) else 1 := fun _ => rfl
  set r : Nat.Primes → ℝ := fun p => r' p
  have hr : (fun p : Nat.Primes => (1 - (Nat.gcd d p : ℝ) / (p : ℝ) ^ 2) *
      (1 - ((p : ℝ) ^ 2)⁻¹)⁻¹) = r := by
    ext p
    have hp := p.2
    have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
    have hne : (1 - ((p : ℝ) ^ 2)⁻¹) ≠ 0 := by
      have : ((p : ℝ) ^ 2)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by nlinarith)
      linarith
    simp only [r]
    have hp0 : (p : ℝ) ≠ 0 := by positivity
    have hpm : (p : ℝ) - 1 ≠ 0 := by linarith
    rw [hr']
    split_ifs with hdvd
    · rw [Nat.gcd_eq_right hdvd]
      have e1 : 1 - (p : ℝ) / (p : ℝ) ^ 2 = ((p : ℝ) - 1) / p := by field_simp
      have e2 : 1 - ((p : ℝ) ^ 2)⁻¹ = ((p : ℝ) - 1) * ((p : ℝ) + 1) / (p : ℝ) ^ 2 := by
        field_simp; ring
      rw [e1, e2]
      have : (p : ℝ) + 1 ≠ 0 := by positivity
      field_simp
    · rw [(Nat.coprime_comm.1 ((Nat.Prime.coprime_iff_not_dvd hp).2 hdvd))]
      rw [Nat.cast_one, one_div]
      exact mul_inv_cancel₀ hne
  rw [hr] at h
  set S : Finset Nat.Primes := d.primeFactors.subtype Nat.Prime
  have h2 : HasProd r (∏ p ∈ S, r p) := by
    apply hasProd_prod_of_ne_finset_one
    intro p hp
    simp only [r]
    rw [hr', if_neg]
    intro hdvd
    apply hp
    exact Finset.mem_subtype.2 (Nat.mem_primeFactors.2 ⟨p.2, hdvd, by omega⟩)
  rw [h.unique h2]
  show ∏ p ∈ d.primeFactors.subtype Nat.Prime, r' (p : ℕ) = _
  rw [Finset.prod_subtype_eq_prod_filter, Finset.filter_true_of_mem
    (fun p hp => Nat.prime_of_mem_primeFactors hp)]
  apply Finset.prod_congr rfl
  intro p hp
  rw [hr', if_pos (Nat.dvd_of_mem_primeFactors hp)]

/-- `φ(d)/d ∏_{p ∣ d} p/(p+1) = ∏_{p ∣ d} (p-1)/(p+1)`. -/
lemma totient_div_mul_prod {d : ℕ} (hd : d ≠ 0) :
    (Nat.totient d : ℝ) / d * ∏ p ∈ d.primeFactors, (p : ℝ) / (p + 1) =
      ∏ p ∈ d.primeFactors, ((p : ℝ) - 1) / (p + 1) := by
  have h := Nat.totient_mul_prod_primeFactors d
  have h' : (Nat.totient d : ℝ) * ∏ p ∈ d.primeFactors, (p : ℝ) =
      d * ∏ p ∈ d.primeFactors, ((p : ℝ) - 1) := by
    have := congrArg (fun x : ℕ => (x : ℝ)) h
    simp only [Nat.cast_mul, Nat.cast_prod] at this
    rw [this]
    congr 1
    apply Finset.prod_congr rfl
    intro p hp
    rw [Nat.cast_sub (Nat.prime_of_mem_primeFactors hp).one_le, Nat.cast_one]
  have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd
  have hP : ∏ p ∈ d.primeFactors, (p : ℝ) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 (fun p hp => by
      exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero)
  have e1 : ∏ p ∈ d.primeFactors, (p : ℝ) / (p + 1) =
      (∏ p ∈ d.primeFactors, (p : ℝ)) / ∏ p ∈ d.primeFactors, ((p : ℝ) + 1) :=
    Finset.prod_div_distrib _ _
  have e2 : ∏ p ∈ d.primeFactors, ((p : ℝ) - 1) / (p + 1) =
      (∏ p ∈ d.primeFactors, ((p : ℝ) - 1)) / ∏ p ∈ d.primeFactors, ((p : ℝ) + 1) :=
    Finset.prod_div_distrib _ _
  rw [e1, e2]
  have hQ : ∏ p ∈ d.primeFactors, ((p : ℝ) + 1) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 (fun p _ => by positivity)
  field_simp
  linear_combination h'

/-- `∑_{d ∣ B} ∏_{p ∣ d} h(p) = ∏_{p^e ∥ B} (1 + e h(p))`. -/
lemma sum_divisors_prod_primeFactors (h : ℕ → ℝ) {B : ℕ} (hB : B ≠ 0) :
    ∑ d ∈ B.divisors, ∏ p ∈ d.primeFactors, h p =
      ∏ p ∈ B.primeFactors, (1 + (B.factorization p : ℝ) * h p) := by
  set u : ArithmeticFunction ℝ := prodPrimeFactors h
  set F : ArithmeticFunction ℝ :=
    u * ((ArithmeticFunction.zeta : ArithmeticFunction ℕ) : ArithmeticFunction ℝ)
  have hF : F.IsMultiplicative :=
    (IsMultiplicative.prodPrimeFactors h).mul isMultiplicative_zeta.natCast
  have hFB : F B = ∑ d ∈ B.divisors, ∏ p ∈ d.primeFactors, h p := by
    simp only [F, coe_mul_zeta_apply]
    apply Finset.sum_congr rfl
    intro d hd
    simp only [u]
    rw [prodPrimeFactors_apply (Nat.ne_of_gt (Nat.pos_of_mem_divisors hd))]
  rw [← hFB, IsMultiplicative.multiplicative_factorization F hF hB, Finsupp.prod,
    Nat.support_factorization]
  apply Finset.prod_congr rfl
  intro p hp
  have hpp := Nat.prime_of_mem_primeFactors hp
  simp only [F, coe_mul_zeta_apply, Nat.sum_divisors_prime_pow hpp]
  rw [Finset.sum_range_succ']
  simp only [pow_zero, u]
  rw [prodPrimeFactors_apply one_ne_zero, Nat.primeFactors_one, Finset.prod_empty]
  have : ∀ i ∈ range (B.factorization p),
      (ArithmeticFunction.prodPrimeFactors h : ArithmeticFunction ℝ) (p ^ (i + 1)) = h p := by
    intro i _
    rw [prodPrimeFactors_apply (pow_ne_zero _ hpp.ne_zero), Nat.primeFactors_prime_pow
      (by omega) hpp, Finset.prod_singleton]
  rw [Finset.sum_congr rfl this, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  ring

/-- **`A_b = ρ(|b|) · 6/π²`.** -/
theorem Ab_eq {b : ℤ} (hb : b ≠ 0) : Ab b = rho b.natAbs * (6 / π ^ 2) := by
  set B := b.natAbs
  have hB : B ≠ 0 := Int.natAbs_ne_zero.2 hb
  have hπ : (π ^ 2 / 6) ≠ 0 := by positivity
  have key : ∀ d ∈ B.divisors, (Nat.totient d : ℝ) / d * ∑' e, ad d e =
      (∏ p ∈ d.primeFactors, ((p : ℝ) - 1) / (p + 1)) * (6 / π ^ 2) := by
    intro d hd
    have hd0 : d ≠ 0 := Nat.ne_of_gt (Nat.pos_of_mem_divisors hd)
    have h1 := tsum_ad_eq (Nat.one_le_iff_ne_zero.2 hd0)
    have h2 : ∑' e, ad d e = (∏ p ∈ d.primeFactors, (p : ℝ) / (p + 1)) * (6 / π ^ 2) := by
      field_simp at h1 ⊢
      linarith
    rw [h2, ← mul_assoc, totient_div_mul_prod hd0]
  unfold Ab
  rw [Finset.sum_congr rfl key, ← Finset.sum_mul, sum_divisors_prod_primeFactors _ hB]
  unfold rho
  congr 1
  apply Finset.prod_congr rfl
  intro p _
  ring

end BTwisted

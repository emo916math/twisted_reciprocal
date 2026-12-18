import BTwisted.G1Assembly
import BTwisted.G1Arith
import BTwisted.G1Elliptic
import BTwisted.G1PsiVE

/-!
# The leading constant of step (IV)

`κ_{n,ι} ρ(|b|) |b|^{-n(3n+1)/4} = psiVE · J_{(n-1)/2} · c∞ · A_b / 2`.
-/

open Real

namespace BTwisted

/-- The leading constant `κ_{n,sgn b} ρ(|b|) |b|^{-n(3n+1)/4}` of (1.3). -/
noncomputable def mainConst (n : ℕ) (b : ℤ) : ℝ :=
  kappa n b.sign * rho b.natAbs * (|(b : ℝ)|) ^ (-((n : ℝ) * (3 * n + 1) / 4))

/-- The quadratic parameters for `n = N + 1`. -/
noncomputable def qP (N : ℕ) {b : ℤ} (hb : b ≠ 0) : QParams where
  α := qα N b
  β := qβ N b
  b := b
  hα := qα_pos (by exact_mod_cast hb)
  hβ := qβ_pos (by exact_mod_cast hb)
  hb := by exact_mod_cast hb

lemma two_mul_sum_range (c m : ℕ) :
    2 * ∑ i ∈ Finset.range m, (c + i + 1) = 2 * m * c + m * (m + 1) := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, mul_add, ih]; ring

/-- `∏ √cᵢ = t^{2n} (√2)^n t^{2S}`, where `|b| = t⁴`. -/
lemma prod_sqrt_cw (n : ℕ) {b t : ℝ} (ht : 0 < t) (hbt : |b| = t ^ 4) :
    ∏ i : Fin (n + 1), √(cw n b i) =
      t ^ (2 * n) * √2 ^ n * t ^ (2 * ∑ i ∈ Finset.range n, (n + i + 1)) := by
  have hsq : ∀ k : ℕ, √(|b| ^ k) = t ^ (2 * k) := by
    intro k
    rw [hbt, ← pow_mul, show 4 * k = (2 * k) * 2 by ring, pow_mul,
      Real.sqrt_sq (by positivity)]
  rw [Fin.prod_univ_succ]
  have h0 : √(cw n b ((0 : Fin (n + 1)) : ℕ)) = t ^ (2 * n) := by
    simp only [cw, Fin.val_zero, if_pos]; exact hsq n
  have h1 : ∀ i : Fin n, √(cw n b ((i.succ : Fin (n + 1)) : ℕ)) = √2 * t ^ (2 * (n + i + 1)) := by
    intro i
    simp only [cw, Fin.val_succ]
    rw [if_neg (by omega), Real.sqrt_mul (by norm_num), hsq]
    ring_nf
  rw [h0, Finset.prod_congr rfl (fun i _ => h1 i), Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, Finset.prod_pow_eq_pow_sum,
    Fin.sum_univ_eq_sum_range (fun i => 2 * (n + i + 1)), ← Finset.mul_sum]
  ring

/-- **The constant**. -/
theorem mainConst_eq {N : ℕ} (hN : 1 ≤ N) {b : ℤ} (hb : b ≠ 0) :
    mainConst (N + 1) b = psiVE (N + 1) b * Jγ ((N : ℝ) / 2) * (qP N hb).cInf * Ab b / 2 := by
  set n := N + 1 with hn
  set B := |(b : ℝ)| with hB_def
  have hB1 : 1 ≤ B := one_le_abs_int hb
  have hB0 : 0 < B := by linarith
  set t := B ^ (1 / 4 : ℝ) with ht_def
  have ht : 0 < t := rpow_pos_of_pos hB0 _
  have ht4 : B = t ^ 4 := by
    rw [ht_def, ← rpow_natCast, ← rpow_mul hB0.le]; norm_num
  set s := √2 with hs_def
  have hs : 0 < s := by positivity
  have hs2 : s ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  set ι : ℝ := (b.sign : ℝ) with hι_def
  have hι : ι = 1 ∨ ι = -1 := by
    rcases lt_or_gt_of_ne hb with h | h
    · right; simp [ι, Int.sign_eq_neg_one_of_neg h]
    · left; simp [ι, Int.sign_eq_one_of_pos h]
  have hbι : (qP N hb).b = ι * |(qP N hb).b| := by
    show (b : ℝ) = ι * |(b : ℝ)|
    rcases lt_or_gt_of_ne hb with h | h
    · have : (b : ℝ) < 0 := by exact_mod_cast h
      simp [ι, Int.sign_eq_neg_one_of_neg h, abs_of_neg this]
    · have : (0 : ℝ) < b := by exact_mod_cast h
      simp [ι, Int.sign_eq_one_of_pos h, abs_of_pos this]
  rw [psiVE_mul_J hN hB1, (qP N hb).cInf_eq hι hbι, Ab_eq hb]
  show _ = ballVol (N + 1) * (√(qα N b) * √(qβ N b)) / (2 * ∏ i : Fin (N + 2), √(cw (N + 1) b i)) *
    (2 / √(B * qα N b) * ellipticK ((1 - ι) / 2 - qβ N b / (4 * B * qα N b))) *
    (rho b.natAbs * (6 / π ^ 2)) / 2
  unfold mainConst kappa
  have hm : (1 - ι) / 2 - qβ N b / (4 * B * qα N b) = (1 - ((b.sign : ℤ) : ℝ)) / 2 -
      (2 * ((n / 2 : ℕ) : ℝ) + 1) / (2 * (((n + 1) / 2 : ℕ) : ℝ)) := by
    have hqM := qM_pos (show 1 ≤ N + 1 by omega)
    rw [← hι_def, hn]
    unfold qα qβ qA qM at *
    simp only [← hB_def]
    have hpow : B ^ (N + 1 + 1) = B * B ^ (N + 1) := by ring
    rw [hpow]
    field_simp
    ring
  rw [hm]
  set K := ellipticK ((1 - ((b.sign : ℤ) : ℝ)) / 2 -
      (2 * ((n / 2 : ℕ) : ℝ) + 1) / (2 * (((n + 1) / 2 : ℕ) : ℝ)))
  set ρ := rho b.natAbs
  set S := ∑ i ∈ Finset.range n, (n + i + 1)
  have hS : 2 * S = n * (3 * n + 1) := by
    have := two_mul_sum_range n n
    simp only [S]; rw [this]; ring
  have hProd : ∏ i : Fin (N + 2), √(cw (N + 1) b i) = t ^ (2 * n) * s ^ n * t ^ (2 * S) :=
    prod_sqrt_cw n ht (by rw [← ht4])
  have hBy : B ^ (-((n : ℝ) * (3 * n + 1) / 4)) = (t ^ (2 * S))⁻¹ := by
    rw [ht4, ← rpow_natCast t 4, ← rpow_mul ht.le]
    have : ((4 : ℕ) : ℝ) * -((n : ℝ) * (3 * n + 1) / 4) = -((2 * S : ℕ) : ℝ) := by
      rw [hS]; push_cast; ring
    rw [this, rpow_neg ht.le, rpow_natCast]
  have h2n : (2 : ℝ) ^ ((n : ℝ) / 2) = s ^ n := by
    rw [show (n : ℝ) / 2 = (1 / 2) * n by ring, rpow_mul (by norm_num), ← sqrt_eq_rpow,
      rpow_natCast]
  have hqM := qM_pos (show 1 ≤ N + 1 by omega)
  have hqA := qA_pos (N + 1)
  have hsqrtB : √B = t ^ 2 := by
    rw [ht4, show t ^ 4 = (t ^ 2) ^ 2 by ring, sqrt_sq (by positivity)]
  have hBα : √(B * qα N b) = √B * √(qα N b) := sqrt_mul hB0.le _
  have hβ : √(qβ N b) = s * t ^ (2 * (n + 1)) / √(qM n) := by
    unfold qβ
    rw [sqrt_div (by positivity), sqrt_mul (by norm_num), ← hB_def, ht4, ← pow_mul,
      show 4 * (N + 1 + 1) = (2 * (n + 1)) * 2 by omega, pow_mul, sqrt_sq (by positivity)]
  have h2qM : √(2 * (((n + 1) / 2 : ℕ) : ℝ)) = s * √(qM n) := sqrt_mul (by norm_num) _
  have hα := sqrt_pos.2 (qα_pos (N := N) (b := b) (by exact_mod_cast hb))
  have hsqM : 0 < √(qM n) := sqrt_pos.2 hqM
  rw [hProd, hBy, h2n, hBα, hsqrtB, hβ, h2qM]
  have hπ : 0 < π := pi_pos
  field_simp
  rw [hs2, hn]
  ring

/-- **Step (IV)**: the weighted conic sum. -/
theorem psi_sum_asymptotic' (n : ℕ) (hn : 2 ≤ n) {b : ℤ} (hb : b ≠ 0) :
    ∃ K₀ C : ℝ, ∀ (H : ℝ) (R : ℕ), 2 ≤ H → K₀ * H ≤ R →
      |∑ p ∈ conicBox b R, psi n b (p.1 / H) (p.2 / H) - mainConst n b * H * Real.log H|
        ≤ C * H := by
  obtain ⟨N, rfl⟩ : ∃ N, n = N + 1 := ⟨n - 1, by omega⟩
  have hN : 1 ≤ N := by omega
  set P := qP N hb
  have hγ : 0 < (N : ℝ) / 2 := by
    have : (1 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  obtain ⟨K₀, C, h⟩ := P.weighted_sum_asymptotic (b := b) rfl hb hγ
  set V := psiVE (N + 1) b
  have hV : 0 ≤ V := psiVE_nonneg _ _
  refine ⟨K₀, V * C, fun H R hH hR => ?_⟩
  have hb1 : 1 ≤ |(b : ℝ)| := one_le_abs_int hb
  have hpt : ∀ p : ℤ × ℤ, psi (N + 1) b (p.1 / H) (p.2 / H) = V * P.wt ((N : ℝ) / 2) H p := by
    intro p
    rw [psi_closed_form (by omega) hb1, qform_eq]
    simp only [Nat.add_sub_cancel]
    rw [mul_comm]
    rfl
  rw [Finset.sum_congr rfl (fun p _ => hpt p), ← Finset.mul_sum, mainConst_eq hN hb]
  have e : V * ∑ p ∈ conicBox b R, P.wt ((N : ℝ) / 2) H p -
      V * Jγ ((N : ℝ) / 2) * P.cInf * Ab b / 2 * H * Real.log H =
      V * (∑ p ∈ conicBox b R, P.wt ((N : ℝ) / 2) H p -
        Jγ ((N : ℝ) / 2) * P.cInf * Ab b / 2 * H * Real.log H) := by ring
  rw [e, abs_mul, abs_of_nonneg hV]
  have := mul_le_mul_of_nonneg_left (h H R hH hR) hV
  rw [← mul_assoc] at this
  exact this

end BTwisted

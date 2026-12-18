import Mathlib

/-!
# The numerical estimate in the proof of Lemma 4.5

With `R = qℓ` and the effective pointed moduli `a_± = ℓ₁^±`, `b_± = ℓ₂^±` (or `√ℓ₁`, `√ℓ₂` for
nonsquare `b`), the dual sums give a factor
`(4 + q/L)^{m-4} ∏_± (4 + Kq a_±/L)(4 + Kq b_±/L)`. We show that it is `≪ √q (1 + √(R/H))`,
under polynomial forms of the hypotheses `R ≤ H^{1+δ}`, `a_± ≪ H`, `b_± ≪ H^{7/8}`.
-/

namespace BTwisted

/-- Elementary bound for one sign: `(4 + α)(4 + β) ≤ 16 (1 + 2α + αβ)` when `0 ≤ β ≤ α`. -/
lemma two_factor_le {α β : ℝ} (hβ : 0 ≤ β) (hβα : β ≤ α) :
    (4 + α) * (4 + β) ≤ 16 * (1 + 2 * α + α * β) := by
  nlinarith

/-- `x ≤ c √y` from `x² ≤ c² y`. -/
lemma le_mul_sqrt {x y c : ℝ} (hx : 0 ≤ x) (hc : 0 ≤ c) (h : x ^ 2 ≤ c ^ 2 * y) :
    x ≤ c * Real.sqrt y := by
  have hy : 0 ≤ c ^ 2 * y := le_trans (sq_nonneg x) h
  calc x = Real.sqrt (x ^ 2) := (Real.sqrt_sq hx).symm
    _ ≤ Real.sqrt (c ^ 2 * y) := Real.sqrt_le_sqrt h
    _ = c * Real.sqrt y := by rw [Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc]

set_option maxHeartbeats 1000000 in
theorem numerics_core (m : ℕ) (hm : 4 ≤ m) (K : ℝ) (hK : 1 ≤ K) :
    ∃ C : ℝ, 0 < C ∧ ∀ (H q ℓ L ap am bp bm : ℝ), 1 ≤ H → 1 ≤ q → 1 ≤ ℓ → H ≤ L →
      1 ≤ ap → 1 ≤ am → 1 ≤ bp → 1 ≤ bm → ap * am ≤ ℓ → bp ≤ ap → bm ≤ am →
      ap ≤ K * H → am ≤ K * H →
      (q * ℓ) ^ 3 * bp ≤ K * H ^ 4 → (q * ℓ) ^ 3 * bm ≤ K * H ^ 4 →
      (q * ℓ) ^ 4 ≤ H ^ 5 → (q * ℓ) ^ (2 * m - 1) ≤ H ^ (2 * m) →
      (4 + q / L) ^ (m - 4) * ((4 + K * q * ap / L) * (4 + K * q * bp / L)) *
        ((4 + K * q * am / L) * (4 + K * q * bm / L)) ≤
        C * Real.sqrt q * (1 + Real.sqrt (q * ℓ / H)) := by
  set c₁ : ℝ := 5 ^ m * K ^ 4
  set c₂ : ℝ := 5 ^ (m - 4) * 256 * (1 + 4 * K ^ 2 + 2 * K ^ 3 + 4 * K ^ 2 + 4 * K ^ 3 + K ^ 4)
  refine ⟨c₁ + c₂, by positivity, ?_⟩
  intro H q ℓ L ap am bp bm hH hq hℓ hL hap ham hbp hbm haa hbpa hbma hapH hamH hRbp hRbm hR4 hRm
  have hH0 : 0 < H := by linarith
  have hL0 : 0 < L := by linarith
  set R := q * ℓ with hRdef
  have hR1 : 1 ≤ R := by nlinarith
  set u := q / H with hu
  have hu0 : 0 ≤ u := by positivity
  have hqL : q / L ≤ u := div_le_div_of_nonneg_left (by linarith) hH0 hL
  -- replace `L` by `H`
  have hfac : ∀ a : ℝ, 0 ≤ a → 4 + K * q * a / L ≤ 4 + K * u * a := by
    intro a ha
    have : K * q * a / L = K * a * (q / L) := by ring
    rw [this, show K * u * a = K * a * u by ring]
    have : 0 ≤ K * a := by positivity
    nlinarith
  set αp := K * u * ap
  set αm := K * u * am
  set βp := K * u * bp
  set βm := K * u * bm
  have hαp : 0 ≤ αp := by positivity
  have hαm : 0 ≤ αm := by positivity
  have hβp : 0 ≤ βp := by positivity
  have hβm : 0 ≤ βm := by positivity
  have hLHS : (4 + q / L) ^ (m - 4) * ((4 + K * q * ap / L) * (4 + K * q * bp / L)) *
        ((4 + K * q * am / L) * (4 + K * q * bm / L)) ≤
      (4 + u) ^ (m - 4) * ((4 + αp) * (4 + βp)) * ((4 + αm) * (4 + βm)) := by
    have h1 := hfac ap (by linarith)
    have h2 := hfac bp (by linarith)
    have h3 := hfac am (by linarith)
    have h4 := hfac bm (by linarith)
    have h0 : (4 + q / L) ^ (m - 4) ≤ (4 + u) ^ (m - 4) :=
      pow_le_pow_left₀ (by positivity) (by linarith) _
    have hpos : ∀ a : ℝ, 0 ≤ a → 0 ≤ 4 + K * q * a / L := fun a ha => by positivity
    exact mul_le_mul (mul_le_mul h0 (mul_le_mul h1 h2 (hpos _ (by linarith))
            (by positivity)) (by apply mul_nonneg <;> exact hpos _ (by linarith)) (by positivity))
            (mul_le_mul h3 h4 (hpos _ (by linarith)) (by positivity))
            (by apply mul_nonneg <;> exact hpos _ (by linarith)) (by positivity)
  refine hLHS.trans ?_
  have hsq : 1 ≤ Real.sqrt q := by rw [Real.le_sqrt (by norm_num) (by linarith)]; simpa using hq
  have hT : 0 ≤ Real.sqrt (R / H) := Real.sqrt_nonneg _
  have hapℓ : ap ≤ ℓ := le_trans (le_mul_of_one_le_right (by linarith) ham) haa
  have hamℓ : am ≤ ℓ := le_trans (le_mul_of_one_le_left (by linarith) hap) haa
  rcases le_or_gt 1 u with hu1 | hu1
  · -- `q ≥ H`
    have h4u : 4 + u ≤ 5 * u := by linarith
    have hKu : 1 ≤ K * u := by nlinarith
    have h4a : ∀ a : ℝ, 1 ≤ a → 4 + K * u * a ≤ 5 * (K * u * a) := by
      intro a ha
      have : 1 ≤ K * u * a := le_trans hKu (le_mul_of_one_le_right (by positivity) ha)
      linarith
    have hprod : (4 + u) ^ (m - 4) * ((4 + αp) * (4 + βp)) * ((4 + αm) * (4 + βm)) ≤
        (5 * u) ^ (m - 4) * ((5 * αp) * (5 * βp)) * ((5 * αm) * (5 * βm)) := by
      gcongr
      · exact h4a ap hap
      · exact h4a bp hbp
      · exact h4a am ham
      · exact h4a bm hbm
    refine hprod.trans ?_
    have e : (5 * u) ^ (m - 4) * ((5 * αp) * (5 * βp)) * ((5 * αm) * (5 * βm)) =
        c₁ * (u ^ m * ((ap * am) * (bp * bm))) := by
      simp only [c₁, αp, αm, βp, βm]
      rw [show (5 : ℝ) ^ m = 5 ^ (m - 4) * 5 ^ 4 by rw [← pow_add, Nat.sub_add_cancel hm],
        show u ^ m = u ^ (m - 4) * u ^ 4 by rw [← pow_add, Nat.sub_add_cancel hm], mul_pow]
      ring
    rw [e]
    have hX : u ^ m * ((ap * am) * (bp * bm)) ≤ Real.sqrt q := by
      have hbb : bp * bm ≤ ℓ := (mul_le_mul hbpa hbma (by linarith) (by linarith)).trans haa
      have h1 : u ^ m * ((ap * am) * (bp * bm)) ≤ u ^ m * ℓ ^ 2 := by
        have : (ap * am) * (bp * bm) ≤ ℓ ^ 2 := by
          rw [sq]; exact mul_le_mul haa hbb (by positivity) (by linarith)
        exact mul_le_mul_of_nonneg_left this (by positivity)
      refine h1.trans ?_
      have h2 := le_mul_sqrt (x := u ^ m * ℓ ^ 2) (y := q) (c := 1) (by positivity) zero_le_one ?_
      · simpa using h2
      · rw [one_pow, one_mul, mul_pow, ← pow_mul, hu, div_pow]
        rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
        have hm1 : 1 ≤ 2 * m - 1 := by omega
        have hℓp : ℓ ^ 4 ≤ ℓ ^ (2 * m - 1) := pow_le_pow_right₀ hℓ (by omega)
        have hq2 : q ^ (m * 2) = q * q ^ (2 * m - 1) := by
          rw [← pow_succ']; congr 1; omega
        calc q ^ (m * 2) * (ℓ ^ 2) ^ 2 = q * (q ^ (2 * m - 1) * ℓ ^ 4) := by rw [hq2]; ring
          _ ≤ q * (q ^ (2 * m - 1) * ℓ ^ (2 * m - 1)) := by gcongr
          _ = q * R ^ (2 * m - 1) := by rw [hRdef, mul_pow]
          _ ≤ q * H ^ (2 * m) := by gcongr
          _ = q * H ^ (m * 2) := by rw [mul_comm m 2]
    calc c₁ * (u ^ m * ((ap * am) * (bp * bm))) ≤ c₁ * Real.sqrt q := by gcongr
      _ ≤ (c₁ + c₂) * Real.sqrt q * (1 + Real.sqrt (R / H)) := by
          have hc2 : 0 ≤ c₂ := by positivity
          have hS0 : 0 ≤ Real.sqrt q := by positivity
          have e1 : c₁ * Real.sqrt q ≤ (c₁ + c₂) * Real.sqrt q :=
            mul_le_mul_of_nonneg_right (by linarith) hS0
          exact e1.trans (le_mul_of_one_le_right (by positivity) (by linarith))
  · -- `q ≤ H`
    have hqH : q ≤ H := by rw [hu, div_lt_one hH0] at hu1; linarith
    have h1 : (4 + u) ^ (m - 4) ≤ 5 ^ (m - 4) := pow_le_pow_left₀ (by positivity) (by linarith) _
    have hβαp : βp ≤ αp := by simp only [βp, αp]; gcongr
    have hβαm : βm ≤ αm := by simp only [βm, αm]; gcongr
    have hp := two_factor_le hβp hβαp
    have hm' := two_factor_le hβm hβαm
    set S := Real.sqrt q
    set T := Real.sqrt (R / H)
    -- bounds for the individual terms
    have hb1 : ∀ a : ℝ, 1 ≤ a → a ≤ ℓ → a ≤ K * H → K * u * a ≤ K ^ 2 * S * T := by
      intro a ha haℓ haH
      have := le_mul_sqrt (x := K * u * a) (y := q * (R / H)) (c := K ^ 2) (by positivity)
        (by positivity) ?_
      · rw [Real.sqrt_mul (by linarith)] at this; simpa [S, T, mul_assoc] using this
      · rw [hu, hRdef]
        rw [show (K * (q / H) * a) ^ 2 = K ^ 2 * (q * (q * a ^ 2)) / H ^ 2 by ring,
          show (K ^ 2) ^ 2 * (q * (q * ℓ / H)) = K ^ 4 * (q * (q * ℓ * H)) / H ^ 2 by
            field_simp]
        apply div_le_div_of_nonneg_right _ (by positivity)
        have : q * a ^ 2 ≤ K * (q * ℓ * H) := by
          calc q * a ^ 2 = q * a * a := by ring
            _ ≤ q * ℓ * (K * H) := by gcongr <;> nlinarith
            _ = K * (q * ℓ * H) := by ring
        have hK2 : K ^ 2 ≤ K ^ 4 := pow_le_pow_right₀ hK (by norm_num)
        calc K ^ 2 * (q * (q * a ^ 2)) ≤ K ^ 2 * (q * (K * (q * ℓ * H))) := by gcongr
          _ = K ^ 3 * (q * (q * ℓ * H)) := by ring
          _ ≤ K ^ 4 * (q * (q * ℓ * H)) :=
              mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hK (by norm_num)) (by positivity)
    have hb2 : ∀ a b' : ℝ, 1 ≤ b' → b' ≤ a → a ≤ ℓ → R ^ 3 * b' ≤ K * H ^ 4 →
        (K * u * a) * (K * u * b') ≤ K ^ 3 * S := by
      intro a b' hb' hba haℓ hRb
      have ha0 : 0 ≤ a := by linarith
      have hb0' : 0 ≤ b' := by linarith
      apply le_mul_sqrt (by positivity) (by positivity)
      rw [hu]
      have hqa : q * a ≤ R := by rw [hRdef]; exact mul_le_mul_of_nonneg_left haℓ (by linarith)
      have hqb : q * b' ≤ R := by
        rw [hRdef]; exact mul_le_mul_of_nonneg_left (hba.trans haℓ) (by linarith)
      have : (K * (q / H) * a * (K * (q / H) * b')) ^ 2 = K ^ 4 * (q * ((q * a) ^ 2 * (q * b') * b')) / H ^ 4 := by
        field_simp
      rw [this, div_le_iff₀ (pow_pos hH0 4)]
      have h3 : (q * a) ^ 2 * (q * b') * b' ≤ R ^ 3 * b' := by
        have hb0 : 0 ≤ b' := by linarith
        calc (q * a) ^ 2 * (q * b') * b' ≤ R ^ 2 * R * b' := by
              apply mul_le_mul_of_nonneg_right _ hb0
              exact mul_le_mul (pow_le_pow_left₀ (by positivity) hqa 2) hqb (by positivity)
                (by positivity)
          _ = R ^ 3 * b' := by ring
      calc K ^ 4 * (q * ((q * a) ^ 2 * (q * b') * b')) ≤ K ^ 4 * (q * (K * H ^ 4)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (h3.trans hRb) (by linarith))
              (by positivity)
        _ ≤ (K ^ 3) ^ 2 * q * H ^ 4 := by
            have : K ^ 5 ≤ K ^ 6 := pow_le_pow_right₀ hK (by norm_num)
            nlinarith [show 0 ≤ q * H ^ 4 by positivity]
    have hR2 : q * R ^ 2 ≤ H ^ 4 := by
      have h' : (q * R ^ 2) ^ 2 ≤ (H ^ 4) ^ 2 := by
        calc (q * R ^ 2) ^ 2 = q ^ 2 * R ^ 4 := by ring
          _ ≤ H ^ 2 * H ^ 5 := by gcongr
          _ ≤ (H ^ 4) ^ 2 := by
              rw [← pow_add, ← pow_mul]; exact pow_le_pow_right₀ hH (by norm_num)
      exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num)).1 h'
    have hb3 : αp * αm ≤ K ^ 2 * S := by
      apply le_mul_sqrt (by positivity) (by positivity)
      simp only [αp, αm, hu]
      have : (K * (q / H) * ap * (K * (q / H) * am)) ^ 2 = K ^ 4 * (q ^ 4 * (ap * am) ^ 2) / H ^ 4 := by
        field_simp
      rw [this, div_le_iff₀ (pow_pos hH0 4)]
      have h4 : q ^ 4 * (ap * am) ^ 2 ≤ q * H ^ 4 := by
        calc q ^ 4 * (ap * am) ^ 2 ≤ q ^ 4 * ℓ ^ 2 := by gcongr
          _ = q * (q * R ^ 2) := by rw [hRdef]; ring
          _ ≤ q * H ^ 4 := by gcongr
      calc K ^ 4 * (q ^ 4 * (ap * am) ^ 2) ≤ K ^ 4 * (q * H ^ 4) := by gcongr
        _ = (K ^ 2) ^ 2 * q * H ^ 4 := by ring
    have hR3 : q * R ^ 4 ≤ H ^ 6 := by
      calc q * R ^ 4 ≤ H * H ^ 5 := by gcongr
        _ = H ^ 6 := by ring
    have hb4 : ∀ b' : ℝ, b' ≤ ℓ → 0 ≤ b' → αp * αm * (K * u * b') ≤ K ^ 3 * S := by
      intro b' hbℓ hb0
      apply le_mul_sqrt (by positivity) (by positivity)
      simp only [αp, αm, hu]
      have : (K * (q / H) * ap * (K * (q / H) * am) * (K * (q / H) * b')) ^ 2 =
          K ^ 6 * (q ^ 6 * (ap * am * b') ^ 2) / H ^ 6 := by field_simp
      rw [this, div_le_iff₀ (pow_pos hH0 6)]
      have h5 : q ^ 6 * (ap * am * b') ^ 2 ≤ q * H ^ 6 := by
        calc q ^ 6 * (ap * am * b') ^ 2 ≤ q ^ 6 * (ℓ * ℓ) ^ 2 := by
              apply mul_le_mul_of_nonneg_left _ (by positivity)
              exact pow_le_pow_left₀ (by positivity) (mul_le_mul haa hbℓ hb0 (by linarith)) 2
          _ = q * (q * R ^ 4) := by rw [hRdef]; ring
          _ ≤ q * H ^ 6 := by gcongr
      calc K ^ 6 * (q ^ 6 * (ap * am * b') ^ 2) ≤ K ^ 6 * (q * H ^ 6) := by gcongr
        _ = (K ^ 3) ^ 2 * q * H ^ 6 := by ring
    have hb5 : αp * βp * (αm * βm) ≤ K ^ 4 * S := by
      apply le_mul_sqrt (by positivity) (by positivity)
      simp only [αp, αm, βp, βm, hu]
      have : (K * (q / H) * ap * (K * (q / H) * bp) * (K * (q / H) * am * (K * (q / H) * bm))) ^ 2 =
          K ^ 8 * (q ^ 8 * (ap * am * (bp * bm)) ^ 2) / H ^ 8 := by field_simp
      rw [this, div_le_iff₀ (pow_pos hH0 8)]
      have hbb : bp * bm ≤ ℓ := (mul_le_mul hbpa hbma (by linarith) (by linarith)).trans haa
      have h6 : q ^ 8 * (ap * am * (bp * bm)) ^ 2 ≤ q * H ^ 8 := by
        calc q ^ 8 * (ap * am * (bp * bm)) ^ 2 ≤ q ^ 8 * (ℓ * ℓ) ^ 2 := by
              apply mul_le_mul_of_nonneg_left _ (by positivity)
              exact pow_le_pow_left₀ (by positivity) (mul_le_mul haa hbb (by positivity)
                (by linarith)) 2
          _ = q * (q ^ 3 * R ^ 4) := by rw [hRdef]; ring
          _ ≤ q * (H ^ 3 * H ^ 5) := by gcongr
          _ = q * H ^ 8 := by ring
      calc K ^ 8 * (q ^ 8 * (ap * am * (bp * bm)) ^ 2) ≤ K ^ 8 * (q * H ^ 8) := by gcongr
        _ = (K ^ 4) ^ 2 * q * H ^ 8 := by ring
    have hA1 := hb1 ap hap hapℓ hapH
    have hA2 := hb1 am ham hamℓ hamH
    have hB1 := hb2 ap bp hbp hbpa hapℓ hRbp
    have hB2 := hb2 am bm hbm hbma hamℓ hRbm
    have hC1 := hb4 bm (by linarith) (by linarith)
    have hC2 : αp * βp * αm ≤ K ^ 3 * S := by
      have := hb4 bp (by linarith) (by linarith)
      calc αp * βp * αm = αp * αm * (K * u * bp) := by simp only [βp]; ring
        _ ≤ K ^ 3 * S := this
    have hE : (1 + 2 * αp + αp * βp) * (1 + 2 * αm + αm * βm) ≤
        S * (1 + 4 * K ^ 2 + 2 * K ^ 3 + 4 * K ^ 2 + 4 * K ^ 3 + K ^ 4) +
          4 * K ^ 2 * S * T := by
      have expand : (1 + 2 * αp + αp * βp) * (1 + 2 * αm + αm * βm) =
          1 + 2 * αp + 2 * αm + αp * βp + αm * βm + 4 * (αp * αm) + 2 * (αp * αm * βm) +
            2 * (αp * βp * αm) + αp * βp * (αm * βm) := by
        simp only [βm]; ring
      rw [expand]
      have hS0 : 0 ≤ S := Real.sqrt_nonneg _
      have a1 : αp ≤ K ^ 2 * S * T := hA1
      have a2 : αm ≤ K ^ 2 * S * T := hA2
      have b1 : αp * βp ≤ K ^ 3 * S := hB1
      have b2 : αm * βm ≤ K ^ 3 * S := hB2
      have c1 : αp * αm * βm ≤ K ^ 3 * S := hC1
      have hKS : 0 ≤ K ^ 2 * S := by positivity
      linarith [hb3, hC2, hb5]
    have hE0 : 0 ≤ (1 + 2 * αp + αp * βp) * (1 + 2 * αm + αm * βm) := by positivity
    have hstep1 : (4 + u) ^ (m - 4) * ((4 + αp) * (4 + βp)) * ((4 + αm) * (4 + βm)) ≤
        5 ^ (m - 4) * 256 * ((1 + 2 * αp + αp * βp) * (1 + 2 * αm + αm * βm)) := by
      have e : 5 ^ (m - 4) * 256 * ((1 + 2 * αp + αp * βp) * (1 + 2 * αm + αm * βm)) =
          5 ^ (m - 4) * (16 * (1 + 2 * αp + αp * βp)) * (16 * (1 + 2 * αm + αm * βm)) := by ring
      rw [e]
      exact mul_le_mul (mul_le_mul h1 hp (by positivity) (by positivity)) hm' (by positivity)
        (by positivity)
    set Kc : ℝ := 1 + 4 * K ^ 2 + 2 * K ^ 3 + 4 * K ^ 2 + 4 * K ^ 3 + K ^ 4
    have hS0 : 0 ≤ S := Real.sqrt_nonneg _
    have hK' : 4 * K ^ 2 ≤ Kc := by
      simp only [Kc]
      nlinarith [pow_pos (show (0:ℝ) < K by linarith) 3, pow_pos (show (0:ℝ) < K by linarith) 4,
        pow_pos (show (0:ℝ) < K by linarith) 2]
    have hc1 : 0 ≤ c₁ := by positivity
    have hfin : 5 ^ (m - 4) * 256 * (S * Kc + 4 * K ^ 2 * S * T) ≤ (c₁ + c₂) * S * (1 + T) := by
      have h5 : (0 : ℝ) ≤ 5 ^ (m - 4) * 256 := by positivity
      have e2 : c₂ = 5 ^ (m - 4) * 256 * Kc := rfl
      have hST : 0 ≤ S * T := mul_nonneg hS0 hT
      have : S * Kc + 4 * K ^ 2 * S * T ≤ Kc * S * (1 + T) := by
        have : 4 * K ^ 2 * (S * T) ≤ Kc * (S * T) := mul_le_mul_of_nonneg_right hK' hST
        nlinarith
      calc 5 ^ (m - 4) * 256 * (S * Kc + 4 * K ^ 2 * S * T) ≤ 5 ^ (m - 4) * 256 * (Kc * S * (1 + T)) :=
            mul_le_mul_of_nonneg_left this h5
        _ = c₂ * S * (1 + T) := by rw [e2]; ring
        _ ≤ (c₁ + c₂) * S * (1 + T) := by
            apply mul_le_mul_of_nonneg_right _ (by linarith)
            exact mul_le_mul_of_nonneg_right (by linarith) hS0
    exact hstep1.trans ((mul_le_mul_of_nonneg_left hE (by positivity)).trans hfin)

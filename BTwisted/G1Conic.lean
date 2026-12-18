import BTwisted.G1Fiber

/-!
# Section 3, step (III): integer points on the conic `X² - 4bY² = Z²`

`conicBox_card_le'`: the number of `(X, Y) ∈ [-R, R]²` with `X² - 4bY²` a nonzero square is
`O(R log R)`.

Proof: a point with `Y ≠ 0` (choosing the sign of `Z` with `X + Z ≠ 0`) is determined by the
triple `(λ, s, t)`, where `d = gcd(X + Z, 2Y)`, `s = (X + Z)/d`, `t = 2Y/d`, `λ = bd/s`; then
`2bX = λ(s² + bt²)`, `2bY = λst`, `|λ| s² = |b| |X + Z|` and `|λ| t² = |X - Z|`. The triples with
`|λ| s², |λ| t² ≤ N` number at most `∑_{0<|λ|≤N} 9N/|λ| ≤ 18 N (1 + log N)`.
-/

open Polynomial

namespace BTwisted

/-- `(X, Y)` lies on the conic `X² - 4bY² = Z²` with `Z ≠ 0`. -/
def ConicPt (b : ℤ) (p : ℤ × ℤ) : Prop :=
  p.1 ^ 2 - 4 * b * p.2 ^ 2 ≠ 0 ∧ IsSquare (p.1 ^ 2 - 4 * b * p.2 ^ 2)

/-- The integer points of the box `[-R, R]²`. -/
def boxZ2 (R : ℕ) : Finset (ℤ × ℤ) :=
  Finset.Icc (-(R : ℤ)) R ×ˢ Finset.Icc (-(R : ℤ)) R

open Classical in
/-- The points of the conic in the box `[-R, R]²`. -/
noncomputable def conicBox (b : ℤ) (R : ℕ) : Finset (ℤ × ℤ) :=
  (boxZ2 R).filter (ConicPt b)

/-- The parametrization of the conic (equation (3.3)), in the form needed for counting. -/
lemma conic_param {b X Y Z : ℤ} (hb : b ≠ 0) (hY : Y ≠ 0) (hXZ : X + Z ≠ 0)
    (h : X ^ 2 - 4 * b * Y ^ 2 = Z ^ 2) :
    ∃ l s t : ℤ, l ≠ 0 ∧ s ≠ 0 ∧ t ≠ 0 ∧ 2 * b * X = l * (s ^ 2 + b * t ^ 2) ∧
      2 * b * Y = l * s * t ∧ |l| * s ^ 2 = |b| * |X + Z| ∧ |l| * t ^ 2 = |X - Z| := by
  set d : ℤ := (Int.gcd (X + Z) (2 * Y) : ℤ) with hd
  have hd0 : 0 < Int.gcd (X + Z) (2 * Y) := Int.gcd_pos_of_ne_zero_left _ hXZ
  have hdne : d ≠ 0 := by rw [hd]; exact_mod_cast hd0.ne'
  obtain ⟨s, hs⟩ : d ∣ X + Z := Int.gcd_dvd_left _ _
  obtain ⟨t, ht⟩ : d ∣ 2 * Y := Int.gcd_dvd_right _ _
  have hcop : IsCoprime s t := by
    have := Int.isCoprime_iff_gcd_eq_one.2 (Int.gcd_div_gcd_div_gcd hd0)
    rwa [← hd, hs, ht, Int.mul_ediv_cancel_left _ hdne, Int.mul_ediv_cancel_left _ hdne] at this
  have hs0 : s ≠ 0 := by rintro rfl; rw [mul_zero] at hs; exact hXZ hs
  have ht0 : t ≠ 0 := by rintro rfl; rw [mul_zero] at ht; omega
  -- `(X - Z) s = b d t²`
  have key : (X - Z) * s = b * d * t ^ 2 := by
    apply mul_left_cancel₀ hdne
    have e1 : (X - Z) * (X + Z) = b * (2 * Y) ^ 2 := by linear_combination h
    rw [hs, ht] at e1
    linear_combination e1
  obtain ⟨l, hl⟩ : s ∣ b * d := by
    have h2 : s ∣ b * d * t ^ 2 := ⟨X - Z, by rw [← key]; ring⟩
    exact (hcop.pow_right (n := 2)).dvd_of_dvd_mul_right h2
  have hl0 : l ≠ 0 := by
    rintro rfl; rw [mul_zero] at hl; exact mul_ne_zero hb hdne hl
  refine ⟨l, s, t, hl0, hs0, ht0, ?_, ?_, ?_, ?_⟩
  · apply mul_left_cancel₀ hs0
    linear_combination b * s * hs + b * key + (s ^ 2 + b * t ^ 2) * hl
  · linear_combination b * ht + t * hl
  · have : l * s ^ 2 = b * (X + Z) := by linear_combination -s * hl - b * hs
    rw [← abs_mul, ← this, abs_mul, abs_of_nonneg (sq_nonneg s)]
  · have : l * t ^ 2 = X - Z := by
      apply mul_left_cancel₀ hs0
      linear_combination -t ^ 2 * hl - key
    rw [← this, abs_mul, abs_of_nonneg (sq_nonneg t)]

/-! ### Counting the triples -/

/-- The triples `(λ, s, t)` with `λ ≠ 0`, `|λ| s² ≤ N`, `|λ| t² ≤ N`. -/
noncomputable def triples (N : ℕ) : Finset (ℤ × ℤ × ℤ) :=
  ((Finset.Icc (-(N : ℤ)) N).filter (· ≠ 0) ×ˢ (Finset.Icc (-(N : ℤ)) N ×ˢ Finset.Icc (-(N : ℤ)) N)).filter
    (fun q => |q.1| * q.2.1 ^ 2 ≤ N ∧ |q.1| * q.2.2 ^ 2 ≤ N)

lemma card_sq_le {N : ℕ} {l : ℤ} (hl : l ≠ 0) (hlN : |l| ≤ N) :
    (((Finset.Icc (-(N : ℤ)) N).filter (fun s => |l| * s ^ 2 ≤ N)).card : ℝ) ≤
      3 * Real.sqrt (N / |(l : ℝ)|) := by
  have hl1 : (1 : ℝ) ≤ |(l : ℝ)| := by rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hl
  have hlN' : |(l : ℝ)| ≤ N := by rw [← Int.cast_abs]; exact_mod_cast hlN
  set r := Real.sqrt (N / |(l : ℝ)|)
  have hr1 : 1 ≤ r := by
    rw [Real.one_le_sqrt]; rw [le_div_iff₀ (by linarith)]; linarith
  set m := ⌊r⌋₊
  have hsub : (Finset.Icc (-(N : ℤ)) N).filter (fun s => |l| * s ^ 2 ≤ N) ⊆
      Finset.Icc (-(m : ℤ)) m := by
    intro s hs
    rw [Finset.mem_filter] at hs
    have h1 : (s : ℝ) ^ 2 ≤ N / |(l : ℝ)| := by
      rw [le_div_iff₀ (by linarith), mul_comm, ← Int.cast_abs]
      exact_mod_cast hs.2
    have h2 : |(s : ℝ)| ≤ r := Real.abs_le_sqrt h1
    have h3 : (s.natAbs : ℝ) ≤ r := by rw [Nat.cast_natAbs, Int.cast_abs]; exact h2
    have h4 : s.natAbs ≤ m := Nat.le_floor h3
    rw [Finset.mem_Icc]; omega
  have hc := Finset.card_le_card hsub
  rw [Int.card_Icc, show ((m : ℤ) + 1 - -(m : ℤ)).toNat = 2 * m + 1 by omega] at hc
  have hm : (m : ℝ) ≤ r := Nat.floor_le (by linarith)
  calc _ ≤ ((2 * m + 1 : ℕ) : ℝ) := by exact_mod_cast hc
    _ ≤ 3 * r := by push_cast; linarith

lemma sum_inv_abs_le (N : ℕ) :
    ∑ l ∈ (Finset.Icc (-(N : ℤ)) N).filter (· ≠ 0), (1 / |(l : ℝ)|) ≤ 2 * (1 + Real.log N) := by
  have hsub : (Finset.Icc (-(N : ℤ)) N).filter (· ≠ 0) ⊆
      (Finset.Icc 1 N).image (fun k : ℕ => (k : ℤ)) ∪
        (Finset.Icc 1 N).image (fun k : ℕ => -(k : ℤ)) := by
    intro l hl
    rw [Finset.mem_filter, Finset.mem_Icc] at hl
    rw [Finset.mem_union, Finset.mem_image, Finset.mem_image]
    rcases lt_or_gt_of_ne hl.2 with h | h
    · right; exact ⟨l.natAbs, by rw [Finset.mem_Icc]; omega, by omega⟩
    · left; exact ⟨l.natAbs, by rw [Finset.mem_Icc]; omega, by omega⟩
  have hharm : ∑ k ∈ Finset.Icc 1 N, (1 / (k : ℝ)) ≤ 1 + Real.log N := by
    have := harmonic_le_one_add_log N
    rw [harmonic_eq_sum_Icc] at this
    push_cast at this
    simpa [one_div] using this
  calc _ ≤ ∑ l ∈ (Finset.Icc 1 N).image (fun k : ℕ => (k : ℤ)) ∪
          (Finset.Icc 1 N).image (fun k : ℕ => -(k : ℤ)), (1 / |(l : ℝ)|) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ ≤ ∑ l ∈ (Finset.Icc 1 N).image (fun k : ℕ => (k : ℤ)), (1 / |(l : ℝ)|) +
          ∑ l ∈ (Finset.Icc 1 N).image (fun k : ℕ => -(k : ℤ)), (1 / |(l : ℝ)|) :=
        by
          have := Finset.sum_union_inter (s₁ := (Finset.Icc 1 N).image (fun k : ℕ => (k : ℤ)))
            (s₂ := (Finset.Icc 1 N).image (fun k : ℕ => -(k : ℤ))) (f := fun l : ℤ => 1 / |(l : ℝ)|)
          have h0 : 0 ≤ ∑ l ∈ (Finset.Icc 1 N).image (fun k : ℕ => (k : ℤ)) ∩
              (Finset.Icc 1 N).image (fun k : ℕ => -(k : ℤ)), (1 / |(l : ℝ)|) :=
            Finset.sum_nonneg fun _ _ => by positivity
          linarith
    _ = ∑ k ∈ Finset.Icc 1 N, (1 / (k : ℝ)) + ∑ k ∈ Finset.Icc 1 N, (1 / (k : ℝ)) := by
        rw [Finset.sum_image (fun a _ b _ h => by exact_mod_cast h),
          Finset.sum_image (fun a _ b _ h => by simpa using h)]
        simp
    _ ≤ 2 * (1 + Real.log N) := by linarith

lemma triples_card_le (N : ℕ) : ((triples N).card : ℝ) ≤ 18 * N * (1 + Real.log N) := by
  classical
  have hcard : (triples N).card = ∑ l ∈ (Finset.Icc (-(N : ℤ)) N).filter (· ≠ 0),
      ((Finset.Icc (-(N : ℤ)) N).filter (fun s => |l| * s ^ 2 ≤ N)).card ^ 2 := by
    rw [triples, Finset.card_filter, Finset.sum_product]
    apply Finset.sum_congr rfl
    intro l _
    rw [Finset.sum_product, sq, Finset.card_filter, Finset.sum_mul_sum]
    apply Finset.sum_congr rfl; intro s _
    apply Finset.sum_congr rfl; intro t _
    simp only [ite_and, Finset.card_filter]
    split_ifs <;> simp
  rw [hcard]
  push_cast
  calc _ ≤ ∑ l ∈ (Finset.Icc (-(N : ℤ)) N).filter (· ≠ 0), (3 * Real.sqrt (N / |(l : ℝ)|)) ^ 2 := by
        apply Finset.sum_le_sum
        intro l hl
        rw [Finset.mem_filter, Finset.mem_Icc] at hl
        gcongr
        exact card_sq_le hl.2 (abs_le.2 ⟨by linarith, hl.1.2⟩)
    _ = 9 * N * ∑ l ∈ (Finset.Icc (-(N : ℤ)) N).filter (· ≠ 0), (1 / |(l : ℝ)|) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro l _
        rw [mul_pow, Real.sq_sqrt (by positivity)]
        ring
    _ ≤ 9 * N * (2 * (1 + Real.log N)) := by gcongr; exact sum_inv_abs_le N
    _ = 18 * N * (1 + Real.log N) := by ring

/-! ### The conic count -/

lemma conicBox_card_le_aux {b : ℤ} (hb : b ≠ 0) (R : ℕ) :
    ((conicBox b R).card : ℝ) ≤
      (2 * R + 1) + 18 * ((2 + 4 * b.natAbs) * (b.natAbs + 1) * R : ℕ) *
        (1 + Real.log ((2 + 4 * b.natAbs) * (b.natAbs + 1) * R : ℕ)) := by
  classical
  set N : ℕ := (2 + 4 * b.natAbs) * (b.natAbs + 1) * R with hN
  have hsplit := Finset.card_filter_add_card_filter_not (s := conicBox b R)
    (fun p => p.2 = 0)
  -- the points with `Y = 0`
  have h0 : ((conicBox b R).filter (fun p => p.2 = 0)).card ≤ 2 * R + 1 := by
    have hsub : (conicBox b R).filter (fun p => p.2 = 0) ⊆
        (Finset.Icc (-(R : ℤ)) R).image (fun x => (x, (0 : ℤ))) := by
      intro p hp
      rw [Finset.mem_filter] at hp
      obtain ⟨hpb, hp0⟩ := hp
      simp only [conicBox, boxZ2, Finset.mem_filter, Finset.mem_product] at hpb
      rw [Finset.mem_image]
      exact ⟨p.1, hpb.1.1, by ext <;> simp [hp0]⟩
    calc _ ≤ _ := Finset.card_le_card hsub
      _ ≤ (Finset.Icc (-(R : ℤ)) R).card := Finset.card_image_le
      _ = 2 * R + 1 := by rw [Int.card_Icc]; omega
  -- the points with `Y ≠ 0` inject into the triples
  have hP : ∀ p ∈ (conicBox b R).filter (fun p => ¬ p.2 = 0), ∃ q ∈ triples N,
      2 * b * p.1 = q.1 * (q.2.1 ^ 2 + b * q.2.2 ^ 2) ∧ 2 * b * p.2 = q.1 * q.2.1 * q.2.2 := by
    intro p hp
    rw [Finset.mem_filter] at hp
    obtain ⟨hpb, hY⟩ := hp
    simp only [conicBox, boxZ2, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hpb
    obtain ⟨⟨hX, hYb⟩, hne, ⟨r, hr⟩⟩ := hpb
    have hr0 : r ≠ 0 := by rintro rfl; simp at hr; exact hne hr
    set Z := if p.1 + r ≠ 0 then r else -r
    have hXZ : p.1 + Z ≠ 0 := by
      simp only [Z]; split_ifs with h
      · exact h
      · push_neg at h; intro h'; apply hr0; linarith
    have hZ2 : p.1 ^ 2 - 4 * b * p.2 ^ 2 = Z ^ 2 := by
      simp only [Z]; split_ifs <;> rw [hr] <;> ring
    obtain ⟨l, s, t, hl, hs, ht, e1, e2, e3, e4⟩ := conic_param hb hY hXZ hZ2
    refine ⟨(l, s, t), ?_, e1, e2⟩
    -- size bounds
    have hZb : |Z| ≤ (1 + 4 * |b|) * R := by
      have hZ2' : Z ^ 2 ≤ ((1 + 4 * |b|) * R) ^ 2 := by
        rw [← hZ2]
        have hX2 : p.1 ^ 2 ≤ (R : ℤ) ^ 2 := by nlinarith
        have hY2 : p.2 ^ 2 ≤ (R : ℤ) ^ 2 := by nlinarith
        have hb1 : 1 ≤ |b| := Int.one_le_abs hb
        have : -(4 * b * p.2 ^ 2) ≤ 4 * |b| * R ^ 2 := by
          have := neg_abs_le b
          nlinarith [sq_nonneg p.2, abs_nonneg b]
        nlinarith [abs_nonneg b]
      exact abs_le_of_sq_le_sq' hZ2' (by positivity) |> fun h => abs_le.2 h
    have hb1 : 1 ≤ |b| := Int.one_le_abs hb
    have hXZb : |p.1 + Z| ≤ (2 + 4 * |b|) * R := by
      have := abs_add_le p.1 Z; have : |p.1| ≤ R := abs_le.2 ⟨hX.1, hX.2⟩; nlinarith
    have hXZb' : |p.1 - Z| ≤ (2 + 4 * |b|) * R := by
      have := abs_sub p.1 Z; have : |p.1| ≤ R := abs_le.2 ⟨hX.1, hX.2⟩; nlinarith
    have hNZ : (N : ℤ) = (2 + 4 * |b|) * (|b| + 1) * R := by
      rw [hN]; push_cast; ring
    have hlsN : |l| * s ^ 2 ≤ N := by
      rw [e3, hNZ]
      calc |b| * |p.1 + Z| ≤ |b| * ((2 + 4 * |b|) * R) := by gcongr
        _ ≤ _ := by nlinarith [abs_nonneg b, (Nat.cast_nonneg R : (0 : ℤ) ≤ R)]
    have hltN : |l| * t ^ 2 ≤ N := by
      rw [e4, hNZ]
      calc |p.1 - Z| ≤ (2 + 4 * |b|) * R := hXZb'
        _ ≤ _ := by nlinarith [abs_nonneg b, (Nat.cast_nonneg R : (0 : ℤ) ≤ R)]
    have hl1 : 1 ≤ |l| := Int.one_le_abs hl
    have hsq : ∀ u : ℤ, u ≠ 0 → |u| ≤ u ^ 2 := fun u hu => by
      calc |u| = |u| * 1 := (mul_one _).symm
        _ ≤ |u| * |u| := mul_le_mul_of_nonneg_left (Int.one_le_abs hu) (abs_nonneg _)
        _ = u ^ 2 := by rw [← sq, sq_abs]
    have hs1 : 1 ≤ s ^ 2 := le_trans (Int.one_le_abs hs) (hsq s hs)
    have hlN : |l| ≤ N := le_trans (le_mul_of_one_le_right (abs_nonneg _) hs1) hlsN
    have hsN : |s| ≤ N :=
      (hsq s hs).trans ((le_mul_of_one_le_left (sq_nonneg _) hl1).trans hlsN)
    have htN : |t| ≤ N :=
      (hsq t ht).trans ((le_mul_of_one_le_left (sq_nonneg _) hl1).trans hltN)
    unfold triples
    exact Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨Finset.mem_filter.2
      ⟨Finset.mem_Icc.2 (abs_le.1 hlN), hl⟩, Finset.mem_product.2
        ⟨Finset.mem_Icc.2 (abs_le.1 hsN), Finset.mem_Icc.2 (abs_le.1 htN)⟩⟩, hlsN, hltN⟩
  choose! F hF hFe using hP
  have h1 : ((conicBox b R).filter (fun p => ¬ p.2 = 0)).card ≤ (triples N).card := by
    apply Finset.card_le_card_of_injOn F (fun p hp => hF p hp)
    intro p hp p' hp' e
    obtain ⟨e1, e2⟩ := hFe p hp
    obtain ⟨e1', e2'⟩ := hFe p' hp'
    rw [Finset.mem_coe] at hp hp'
    have h2b : (2 * b) ≠ 0 := mul_ne_zero two_ne_zero hb
    ext
    · apply mul_left_cancel₀ h2b; rw [e1, e1', e]
    · apply mul_left_cancel₀ h2b; rw [e2, e2', e]
  have h2 := triples_card_le N
  rw [← hsplit]
  push_cast
  have h0' : (((conicBox b R).filter (fun p => p.2 = 0)).card : ℝ) ≤ 2 * R + 1 := by
    exact_mod_cast h0
  have h1' : (((conicBox b R).filter (fun p => ¬ p.2 = 0)).card : ℝ) ≤ (triples N).card := by
    exact_mod_cast h1
  push_cast at h2
  linarith

/-- **Step (III)**: the conic `X² - 4bY² = Z²` (`Z ≠ 0`) has `O(H log H)` integer points with
`|X|, |Y| ≤ KH`. -/
theorem conicBox_card_le' {b : ℤ} (hb : b ≠ 0) (K : ℝ) :
    ∃ C : ℝ, ∀ (H : ℝ) (R : ℕ), 2 ≤ H → (R : ℝ) ≤ K * H →
      ((conicBox b R).card : ℝ) ≤ C * H * Real.log H := by
  set c : ℝ := (2 + 4 * b.natAbs) * (b.natAbs + 1)
  set K' := max K 1
  have hc1 : 1 ≤ c := by
    have : (0 : ℝ) ≤ b.natAbs := Nat.cast_nonneg _
    nlinarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set L := Real.log (c * K')
  have hL : 0 ≤ L := Real.log_nonneg (by have := le_max_right K 1; nlinarith)
  refine ⟨((2 * K' + 1) + 18 * c * K' * (1 + L)) / Real.log 2 + 18 * c * K', fun H R hH hR => ?_⟩
  have hH0 : 0 < H := by linarith
  have hlogH : Real.log 2 ≤ Real.log H := Real.log_le_log (by norm_num) hH
  have hR' : (R : ℝ) ≤ K' * H := hR.trans (by gcongr; exact le_max_left _ _)
  have hK'1 : 1 ≤ K' := le_max_right _ _
  have := conicBox_card_le_aux hb R
  set N : ℕ := (2 + 4 * b.natAbs) * (b.natAbs + 1) * R
  have hNc : (N : ℝ) = c * R := by simp [N, c]
  have hN : (N : ℝ) ≤ c * K' * H := by
    calc (N : ℝ) = c * R := hNc
      _ ≤ c * (K' * H) := mul_le_mul_of_nonneg_left hR' (by linarith)
      _ = c * K' * H := by ring
  have hlogN : Real.log N ≤ L + Real.log H := by
    rcases Nat.eq_zero_or_pos N with h | h
    · rw [h, Nat.cast_zero, Real.log_zero]
      have := Real.log_nonneg (show (1 : ℝ) ≤ H by linarith); linarith
    · rw [← Real.log_mul (by positivity) hH0.ne']
      exact Real.log_le_log (by exact_mod_cast h) (by rw [mul_assoc] at hN ⊢; linarith)
  have hlogN0 : 0 ≤ 1 + Real.log N := by
    rcases Nat.eq_zero_or_pos N with h | h
    · rw [h]; simp
    · have : (1 : ℝ) ≤ N := by exact_mod_cast h
      linarith [Real.log_nonneg this]
  have hA : (2 * R + 1 : ℝ) ≤ (2 * K' + 1) * H := by nlinarith
  have hB : 18 * (N : ℝ) * (1 + Real.log N) ≤ 18 * c * K' * H * (1 + L + Real.log H) := by
    have : (0 : ℝ) ≤ N := Nat.cast_nonneg _
    calc 18 * (N : ℝ) * (1 + Real.log N) ≤ 18 * (c * K' * H) * (1 + Real.log N) := by gcongr
      _ ≤ 18 * (c * K' * H) * (1 + (L + Real.log H)) := by gcongr
      _ = _ := by ring
  have hdiv : ∀ x : ℝ, 0 ≤ x → x * H ≤ x / Real.log 2 * H * Real.log H := by
    intro x hx
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hlog2]
    have : 0 ≤ x * H := by positivity
    nlinarith
  have h1 := hdiv (2 * K' + 1 + 18 * c * K' * (1 + L)) (by positivity)
  calc _ ≤ _ := this
    _ ≤ (2 * K' + 1) * H + 18 * c * K' * H * (1 + L + Real.log H) := by
        push_cast at hB ⊢; linarith
    _ = (2 * K' + 1 + 18 * c * K' * (1 + L)) * H + 18 * c * K' * H * Real.log H := by ring
    _ ≤ _ := by nlinarith

end BTwisted

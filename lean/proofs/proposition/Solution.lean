import Target

open scoped BigOperators

private noncomputable abbrev poch (a : ℝ) (n : ℕ) : ℝ := (ascPochhammer ℝ n).eval a

private noncomputable def ratio (a b : ℝ) (n : ℕ) : ℝ := poch a n / poch b n

private noncomputable def coef (σ : ℝ) (n : ℕ) : ℝ := poch σ n / n.factorial

private theorem ratio_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (n : ℕ) :
    0 < ratio a b n :=
  div_pos (ascPochhammer_pos n a ha) (ascPochhammer_pos n b hb)

private theorem ratio_step {a b : ℝ} (hb : 0 < b) (n : ℕ) :
    ratio a b (n + 1) = ratio a b n * ((a + n) / (b + n)) := by
  unfold ratio
  simp only [ascPochhammer_succ_eval]
  rw [mul_div_mul_comm]

private theorem ratio_lower {a b : ℝ} (ha : 0 < a) (hab : a < b) (n : ℕ) :
    (a / b) ^ n ≤ ratio a b n := by
  have hb : 0 < b := ha.trans hab
  induction n with
  | zero => simp [ratio, poch]
  | succ n ih =>
    rw [pow_succ, ratio_step hb]
    have hn : 0 ≤ (n : ℝ) := by positivity
    have hloe : a / b ≤ (a + n) / (b + n) := by
      apply (div_le_div_iff₀ hb (by positivity)).mpr
      nlinarith [mul_nonneg hn (sub_nonneg.mpr hab.le)]
    exact mul_le_mul ih hloe (by positivity) (ratio_pos ha hb n).le

private theorem ratio_upper {a b : ℝ} (ha : 0 < a) (hab : a < b) (n : ℕ) :
    ratio a b n ≤ 1 := by
  have hb : 0 < b := ha.trans hab
  induction n with
  | zero => simp [ratio, poch]
  | succ n ih =>
    rw [ratio_step hb]
    have hr : (a + n) / (b + n) ≤ 1 :=
      (div_le_one (by positivity)).mpr (by linarith)
    calc
      ratio a b n * ((a + n) / (b + n)) ≤ 1 * 1 :=
        mul_le_mul ih hr (by positivity) (by norm_num)
      _ = 1 := by norm_num

private theorem ratio_two_strict {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    (a / b) ^ 2 < ratio a b 2 := by
  have hb : 0 < b := ha.trans hab
  have hs : a / b < (a + 1) / (b + 1) := by
    apply (div_lt_div_iff₀ hb (by positivity)).mpr
    nlinarith
  rw [show (2 : ℕ) = 1 + 1 by rfl, ratio_step hb, pow_succ, pow_one]
  have h1 : ratio a b 1 = a / b := by simp [ratio, ascPochhammer_succ_eval]
  rw [h1]
  simpa using mul_lt_mul_of_pos_left hs (div_pos ha hb)

private theorem coef_pos {σ : ℝ} (hσ : 0 < σ) (n : ℕ) : 0 < coef σ n :=
  div_pos (ascPochhammer_pos n σ hσ) (by positivity)

private theorem coef_le_one {σ : ℝ} (hσ : 0 < σ) (hσ1 : σ < 1) (n : ℕ) :
    coef σ n ≤ 1 := by
  unfold coef
  apply (div_le_one (by positivity)).mpr
  induction n with
  | zero => simp [poch]
  | succ n ih =>
    simp only [poch] at ih ⊢
    rw [ascPochhammer_succ_eval, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
    rw [mul_comm ((n : ℝ) + 1)]
    exact mul_le_mul ih (by linarith) (by positivity) (by positivity)

private theorem binomial_coef (σ : ℝ) (n : ℕ) :
    Ring.choose (σ + n - 1) n = coef σ n := by
  rw [Ring.choose_eq_smul, Polynomial.descPochhammer_smeval_eq_ascPochhammer]
  rw [Polynomial.ascPochhammer_smeval_eq_eval]
  rw [show σ + (n : ℝ) - 1 - n + 1 = σ by ring]
  simp [coef, div_eq_mul_inv, smul_eq_mul, mul_comm]

private theorem binomial_sum (σ u : ℝ) (hu : 0 < u) (hu1 : u < 1) :
    (∑' n : ℕ, coef σ n * u ^ n) = 1 / Real.rpow (1 - u) σ := by
  have hball : u ∈ Metric.eball (0 : ℝ) 1 := by
    rw [← ENNReal.ofReal_one, Metric.eball_ofReal]
    simpa [Metric.mem_ball, Real.dist_eq, abs_of_pos hu] using hu1
  have hs := (Real.one_div_one_sub_rpow_hasFPowerSeriesOnBall_zero σ).hasSum hball
  simpa [FormalMultilinearSeries.ofScalars_apply_eq, binomial_coef, smul_eq_mul, mul_comm] using hs.tsum_eq

theorem wishpool_solution : wishpool_target_prop := by
  intro q a b σ x hq hab hσ hσ1 hx1 hx0
  let y : ℝ := -x
  let r : ℝ := ∏ i : Fin q, a i / b i
  have hy : 0 < y := by dsimp [y]; linarith
  have hy1 : y < 1 := by dsimp [y]; linarith
  have hb (i : Fin q) : 0 < b i := (hab i).1.trans (hab i).2
  have hri (i : Fin q) : 0 < a i / b i := div_pos (hab i).1 (hb i)
  have hr : 0 < r := Finset.prod_pos fun i _ => hri i
  have hr1 : r ≤ 1 := by
    unfold r
    have h := Finset.prod_le_prod₀ (s := Finset.univ) (g := fun _ : Fin q => (1 : ℝ))
      (fun i _ => (hri i).le) (fun i _ => (div_le_one (hb i)).mpr (hab i).2.le)
    simpa using h
  have hprodPos (n : ℕ) : 0 < ∏ i, ratio (a i) (b i) n :=
    Finset.prod_pos fun i _ => ratio_pos (hab i).1 (hb i) n
  have hprodUpper (n : ℕ) : (∏ i, ratio (a i) (b i) n) ≤ 1 := by
    have h := Finset.prod_le_prod₀ (s := Finset.univ) (g := fun _ : Fin q => (1 : ℝ))
      (fun i _ => (ratio_pos (hab i).1 (hb i) n).le)
      (fun i _ => ratio_upper (hab i).1 (hab i).2 n)
    simpa using h
  have hprodLower (n : ℕ) : r ^ n ≤ ∏ i, ratio (a i) (b i) n := by
    unfold r
    rw [← Finset.prod_pow]
    exact Finset.prod_le_prod₀ (fun i _ => pow_nonneg (hri i).le n)
      (fun i _ => ratio_lower (hab i).1 (hab i).2 n)
  have hprodStrict : r ^ 2 < ∏ i, ratio (a i) (b i) 2 := by
    unfold r
    rw [← Finset.prod_pow]
    apply Finset.prod_lt_prod_of_nonempty₀
      (fun i _ => pow_pos (hri i) 2)
      (fun i _ => ratio_two_strict (hab i).1 (hab i).2)
    exact ⟨⟨0, hq⟩, Finset.mem_univ _⟩
  let H (n : ℕ) := coef σ n * (∏ i, ratio (a i) (b i) n) * y ^ n
  let L (n : ℕ) := coef σ n * (r * y) ^ n
  have hH : Summable H := by
    apply Summable.of_nonneg_of_le _ _ (summable_geometric_of_lt_one hy.le hy1)
    · intro n
      exact mul_nonneg (mul_nonneg (coef_pos hσ n).le (hprodPos n).le) (by positivity)
    · intro n
      dsimp [H]
      have h := mul_le_mul (coef_le_one hσ hσ1 n) (hprodUpper n)
        (hprodPos n).le (by norm_num : (0 : ℝ) ≤ 1)
      simpa using mul_le_mul_of_nonneg_right h (pow_nonneg hy.le n)
  have hL (n : ℕ) : 0 ≤ L n := mul_nonneg (coef_pos hσ n).le (by positivity)
  have hcompare (n : ℕ) : L n ≤ H n := by
    dsimp [L, H]
    rw [mul_pow, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hprodLower n) (coef_pos hσ n).le) (pow_nonneg hy.le n)
  have hstrict : L 2 < H 2 := by
    dsimp [L, H]
    rw [mul_pow, ← mul_assoc]
    exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hprodStrict (coef_pos hσ 2))
      (pow_pos hy 2)
  have hLt := Summable.tsum_lt_tsum_of_nonneg hL hcompare hstrict hH
  have hu : 0 < r * y := mul_pos hr hy
  have hu1 : r * y < 1 :=
    (mul_le_mul_of_nonneg_right hr1 hy.le).trans_lt (by simpa using hy1)
  have hLeft : (∑' n, L n) = 1 / Real.rpow (1 + x * r) σ := by
    rw [show 1 + x * r = 1 - r * y by dsimp [y]; ring]
    exact binomial_sum σ (r * y) hu hu1
  have hRight : (∑' n, H n) = karpSitnikHypergeometric σ a b y := by
    unfold karpSitnikHypergeometric
    apply tsum_congr
    intro n
    dsimp [H, coef, ratio]
    rw [Finset.prod_div_distrib]
    ring
  rw [hLeft, hRight] at hLt
  exact hLt

import LaueConstant.Main

/-! # Stage-2 groundwork: weak duality, and an unconditional toy instance

`kappaBound_of_dual` reduces the numerical hypothesis `KappaBound k₀` of `T_main` to a pointwise
inequality `∀ y, k₀ ≤ (4π²/3) y² + Re ĝ(y)` for one explicit integrable `g ≤ 1`
(this is what the interval-arithmetic certificate checks).

As an end-to-end test of the pipeline we run it with the one-step function `g = 1_{[-1,1]}`,
for which the pointwise inequality is elementary, and obtain the *unconditional* (but weak)
bounds `κ ≥ 2` and `Λ ≥ 256/(81π²) > 0.32`. -/

open MeasureTheory Real Set

namespace Laue

/-- `|q̂(y)| ≤ ∫ |q|`. -/
lemma norm_ft_le (q : ℝ → ℝ) (y : ℝ) : ‖ft q y‖ ≤ ∫ v, |q v| := by
  have := Real.norm_fourier_le_integral_norm (fun x : ℝ => (q x : ℂ)) y
  simpa [ft] using this

lemma abs_ftRe_le (q : ℝ → ℝ) (y : ℝ) : |ftRe q y| ≤ ∫ v, |q v| :=
  (Complex.abs_re_le_norm _).trans (norm_ft_le q y)

/-- The multiplication formula `∫ f̂ g = ∫ f ĝ`. -/
lemma integral_ft_mul {f g : ℝ → ℝ} (hf : Integrable f) (hg : Integrable g) :
    ∫ y, ft f y * (g y : ℂ) = ∫ x, (f x : ℂ) * ft g x := by
  have hf' : Integrable (fun x : ℝ => (f x : ℂ)) := hf.ofReal
  have hg' : Integrable (fun x : ℝ => (g x : ℂ)) := hg.ofReal
  have := VectorFourier.integral_fourierIntegral_smul_eq_flip (L := innerₗ ℝ)
      Real.continuous_fourierChar continuous_inner hf' hg'
  rw [flip_innerₗ] at this
  simp only [smul_eq_mul] at this
  exact this

/-- The multiplication formula for real parts: `∫ Re f̂ · g = ∫ f · Re ĝ`. -/
lemma integral_ftRe_mul {f g : ℝ → ℝ} (hf : Integrable f) (hg : Integrable g) :
    ∫ y, ftRe f y * g y = ∫ x, f x * ftRe g x := by
  have h := integral_ft_mul hf hg
  have h1 : Integrable (fun y => ft f y * (g y : ℂ)) :=
    hg.ofReal.bdd_mul (continuous_ft hf).aestronglyMeasurable
      (Filter.Eventually.of_forall (norm_ft_le f))
  have h2 : Integrable (fun x => (f x : ℂ) * ft g x) :=
    hf.ofReal.mul_bdd (continuous_ft hg).aestronglyMeasurable
      (Filter.Eventually.of_forall (norm_ft_le g))
  have e1 := Complex.reCLM.integral_comp_comm h1
  have e2 := Complex.reCLM.integral_comp_comm h2
  simp only [Complex.reCLM_apply, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    mul_zero, sub_zero, zero_mul] at e1 e2
  unfold ftRe
  rw [e1, e2, h]

/-- **Weak duality.**  If `g` is integrable, `g ≤ 1`, and
`(4π²/3) y² + Re ĝ(y) ≥ k₀` for all real `y`, then `m(0) + (4π²/3)∫y²m ≥ k₀` for every `m ∈ 𝒫`.
(Proof: `∫ m·Re ĝ = ∫ m̂·g ≤ ∫ m̂ = m(0)`.) -/
theorem kappaBound_of_dual {k₀ : ℝ} {g : ℝ → ℝ} (hg : Integrable g) (hg1 : ∀ x, g x ≤ 1)
    (hΦ : ∀ y, k₀ ≤ 4 * π ^ 2 / 3 * y ^ 2 + ftRe g y) : KappaBound k₀ := by
  intro m hm
  have h1 : ∫ x, ftRe m x * g x = ∫ y, m y * ftRe g y := integral_ftRe_mul hm.integrable hg
  have hint1 : Integrable (fun x => ftRe m x * g x) :=
    hg.bdd_mul hm.continuous_ftRe.aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => by simpa using abs_ftRe_le m x)
  have h2 : ∫ x, ftRe m x * g x ≤ ∫ x, ftRe m x :=
    integral_mono hint1 hm.integrable_ftRe fun x => by
      have := mul_le_mul_of_nonneg_left (hg1 x) (hm.ftRe_nonneg x)
      simpa using this
  have hint2 : Integrable (fun y => m y * ftRe g y) :=
    hm.integrable.mul_bdd (continuous_ftRe hg).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => by simpa using abs_ftRe_le g x)
  have h3 : ∫ y, k₀ * m y ≤ ∫ y, (4 * π ^ 2 / 3 * (y ^ 2 * m y) + m y * ftRe g y) :=
    integral_mono (hm.integrable.const_mul _) ((hm.integrable_sq_mul.const_mul _).add hint2)
      fun y => by
        have := mul_le_mul_of_nonneg_left (hΦ y) (hm.nonneg y)
        simp only; linarith
  rw [integral_const_mul, hm.integral_eq_one, integral_add (hm.integrable_sq_mul.const_mul _) hint2,
    integral_const_mul] at h3
  rw [hm.integral_ftRe] at h2
  unfold secondMoment
  linarith

/-- `Re q̂(y) = ∫ cos(2π v y) q(v) dv`. -/
lemma ftRe_eq_integral_cos {q : ℝ → ℝ} (hq : Integrable q) (y : ℝ) :
    ftRe q y = ∫ v, Real.cos (2 * π * v * y) * q v := by
  have hint : Integrable
      (fun v : ℝ => Complex.exp (↑(-2 * π * v * y) * Complex.I) * (q v : ℂ)) := by
    refine hq.ofReal.bdd_mul (c := 1) (by fun_prop) (Filter.Eventually.of_forall fun v => ?_)
    rw [Complex.norm_exp_ofReal_mul_I]
  have e := Complex.reCLM.integral_comp_comm hint
  simp only [Complex.reCLM_apply] at e
  rw [ftRe, ft_eq_integral, ← e]
  congr 1; ext v
  rw [Complex.mul_re, Complex.exp_ofReal_mul_I_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
    sub_zero]
  have : -2 * π * v * y = -(2 * π * v * y) := by ring
  rw [this, Real.cos_neg]

/-- The box function `1_{[-b,b]}`. -/
noncomputable def box (b : ℝ) : ℝ → ℝ := Set.indicator (Set.Icc (-b) b) (fun _ => 1)

lemma integrable_box (b : ℝ) : Integrable (box b) := by
  unfold box
  rw [integrable_indicator_iff measurableSet_Icc]
  exact integrableOn_const (by simp)

lemma box_le_one (b x : ℝ) : box b x ≤ 1 := by
  unfold box; by_cases h : x ∈ Set.Icc (-b) b <;> simp [h]

lemma integral_box {b : ℝ} (hb : 0 ≤ b) : ∫ x, box b x = 2 * b := by
  unfold box
  rw [integral_indicator measurableSet_Icc]
  simp only [integral_const, MeasurableSet.univ, measureReal_restrict_apply, univ_inter,
    smul_eq_mul, mul_one]
  rw [Real.volume_real_Icc_of_le (by linarith)]; ring

/-- The Fourier transform of the box: `(1_{[-b,b]})^(y) = sin(2πby)/(πy)` for `y ≠ 0`. -/
lemma ftRe_box {b y : ℝ} (hb : 0 ≤ b) (hy : y ≠ 0) :
    ftRe (box b) y = Real.sin (2 * π * b * y) / (π * y) := by
  have hπ : π ≠ 0 := Real.pi_pos.ne'
  rw [ftRe_eq_integral_cos (integrable_box b)]
  have h1 : (fun v => Real.cos (2 * π * v * y) * box b v)
      = Set.indicator (Set.Icc (-b) b) (fun v => Real.cos (2 * π * y * v)) := by
    ext v
    have : 2 * π * v * y = 2 * π * y * v := by ring
    by_cases h : v ∈ Set.Icc (-b) b <;> simp [box, h, this]
  rw [h1, integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith),
    intervalIntegral.integral_comp_mul_left (f := Real.cos) (c := 2 * π * y) (by positivity),
    integral_cos]
  have e1 : 2 * π * y * -b = -(2 * π * b * y) := by ring
  have e2 : 2 * π * y * b = 2 * π * b * y := by ring
  rw [e1, e2, Real.sin_neg, smul_eq_mul]
  field_simp; ring

/-- `sin x ≥ x - x³/6` for `x ≥ 0`. -/
lemma sub_cube_div_six_le_sin {x : ℝ} (hx : 0 ≤ x) : x - x ^ 3 / 6 ≤ Real.sin x := by
  have hmono : Monotone (fun t : ℝ => Real.sin t - t + t ^ 3 / 6) := by
    refine monotone_of_deriv_nonneg (by fun_prop) fun t => ?_
    have hd : HasDerivAt (fun t : ℝ => Real.sin t - t + t ^ 3 / 6)
        (Real.cos t - 1 + 3 * t ^ 2 / 6) t := by
      have := ((Real.hasDerivAt_sin t).sub (hasDerivAt_id' t)).add
        (((hasDerivAt_id' t).pow 3).div_const 6)
      convert this using 1
      simp
    rw [hd.deriv]
    have := Real.one_sub_sq_div_two_le_cos (x := t)
    linarith
  have := hmono hx
  simp only [Real.sin_zero] at this
  norm_num at this
  linarith

/-- The pointwise dual inequality for `g = 1_{[-1,1]}`:
`(4π²/3) y² + ĝ(y) ≥ 2` for every real `y`. -/
lemma dual_ineq_box_one (y : ℝ) : 2 ≤ 4 * π ^ 2 / 3 * y ^ 2 + ftRe (box 1) y := by
  have hπ : 0 < π := Real.pi_pos
  -- reduce to `y ≥ 0` by evenness
  wlog hy : 0 ≤ y generalizing y
  · have := this (-y) (by linarith)
    rwa [ftRe_neg, neg_sq] at this
  rcases hy.eq_or_lt with rfl | hy
  · rw [Laue.ftRe_zero, integral_box (by norm_num)]; norm_num
  · rw [ftRe_box (by norm_num) hy.ne']
    have h := sub_cube_div_six_le_sin (x := 2 * π * 1 * y) (by positivity)
    have hpy : 0 < π * y := by positivity
    rw [← sub_le_iff_le_add', le_div_iff₀ hpy]
    nlinarith [h]

/-- **Unconditional toy certificate**: `κ ≥ 2`, i.e. `m(0) + (4π²/3)∫y²m ≥ 2` for all `m ∈ 𝒫`. -/
theorem kappaBound_two : KappaBound 2 :=
  kappaBound_of_dual (integrable_box 1) (box_le_one 1) dual_ineq_box_one

/-- Unconditional consequence: `c(m) = m(0)² ∫y²m ≥ 8/(9π²)` for every `m ∈ 𝒫`. -/
theorem c_ge_unconditional (m : ℝ → ℝ) (hm : Admissible m) : 8 / (9 * π ^ 2) ≤ c m := by
  have := T_scaling 2 kappaBound_two m hm
  norm_num at this ⊢
  exact this

/-- Unconditional consequence (weak, but with no numerical hypothesis):
`λ(p) ≥ 256/(81π²)` on the Laue class. -/
theorem laue_ge_unconditional (p : ℝ → ℝ) (hp : LaueAdmissible p) :
    256 / (81 * π ^ 2) ≤ laue p := by
  have := laue_ge_of_kappaBound 2 (by norm_num) kappaBound_two p hp
  norm_num at this ⊢
  exact this

/-- Unconditional: Laue's constant satisfies `0.32 < Λ ≤ 1`. -/
theorem laueConstant_gt_unconditional : (32 / 100 : ℝ) < laueConstant := by
  have hπ : 0 < π := Real.pi_pos
  have h1 : (32 / 100 : ℝ) < 256 / (81 * π ^ 2) := by
    rw [lt_div_iff₀ (by positivity)]
    have : π ^ 2 < 3.1416 ^ 2 := pow_lt_pow_left₀ Real.pi_lt_d4 hπ.le (by norm_num)
    nlinarith
  exact h1.trans_le
    (le_csInf laueSet_nonempty (by rintro l ⟨p, hp, rfl⟩; exact laue_ge_unconditional p hp))

end Laue

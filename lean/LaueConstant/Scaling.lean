import LaueConstant.Basic

/-! # Dilations and the scaling lemma `κ ≥ k₀ ⟹ c ≥ k₀³/(9π²)`. -/

open MeasureTheory Real

namespace Laue

variable {m : ℝ → ℝ} {s : ℝ}

@[simp] lemma dilate_zero (s : ℝ) (m : ℝ → ℝ) : dilate s m 0 = s * m 0 := by simp [dilate]

/-- `(m_s)^(y) = m̂(y/s)` for `s > 0`. -/
lemma ft_dilate (m : ℝ → ℝ) (hs : 0 < s) (y : ℝ) : ft (dilate s m) y = ft m (y / s) := by
  rw [ft_eq_integral, ft_eq_integral]
  have key := Measure.integral_comp_mul_left
    (fun u : ℝ => Complex.exp (↑(-2 * π * u * (y / s)) * Complex.I) * (m u : ℂ)) s
  rw [abs_of_pos (inv_pos.mpr hs)] at key
  have h2 : (∫ v : ℝ, Complex.exp (↑(-2 * π * v * y) * Complex.I) * ((dilate s m v : ℝ) : ℂ))
      = (s : ℂ) * ∫ v : ℝ, Complex.exp (↑(-2 * π * (s * v) * (y / s)) * Complex.I)
          * (m (s * v) : ℂ) := by
    rw [← integral_const_mul]
    congr 1; ext v
    have : -2 * π * (s * v) * (y / s) = -2 * π * v * y := by field_simp
    rw [this]; simp only [dilate]; push_cast; ring
  rw [h2, key, Complex.real_smul]
  have hs' : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  push_cast
  rw [← mul_assoc, mul_inv_cancel₀ hs', one_mul]

/-- `∫ x² m_s(x) dx = (∫ x² m(x) dx) / s²` for `s > 0`. -/
lemma secondMoment_dilate (m : ℝ → ℝ) (hs : 0 < s) :
    secondMoment (dilate s m) = secondMoment m / s ^ 2 := by
  unfold secondMoment
  have key := Measure.integral_comp_mul_left (fun u : ℝ => u ^ 2 * m u) s
  rw [abs_of_pos (inv_pos.mpr hs), smul_eq_mul] at key
  have h2 : (∫ x : ℝ, x ^ 2 * dilate s m x) = s⁻¹ * ∫ x : ℝ, (s * x) ^ 2 * m (s * x) := by
    rw [← integral_const_mul]
    congr 1; ext x; simp only [dilate]; field_simp
  rw [h2, key]; field_simp

/-- `c` is invariant under dilations. -/
lemma c_dilate (m : ℝ → ℝ) (hs : 0 < s) : c (dilate s m) = c m := by
  rw [c, c, dilate_zero, secondMoment_dilate m hs]; field_simp

/-- The class `𝒫` is closed under dilations `m ↦ s·m(s·)`, `s > 0`. -/
theorem Admissible.dilate_admissible (h : Admissible m) (hs : 0 < s) : Admissible (dilate s m) := by
  have hft : ft (dilate s m) = fun y => ft m (y / s) := funext (ft_dilate m hs)
  refine
    { continuous := ?_, nonneg := ?_, integrable := ?_, integral_eq_one := ?_,
      integrable_sq_mul := ?_, ft_im := ?_, ft_nonneg := ?_, ft_integrable := ?_ }
  · exact continuous_const.mul (h.continuous.comp (continuous_const.mul continuous_id))
  · intro x; exact mul_nonneg hs.le (h.nonneg _)
  · exact (h.integrable.comp_mul_left' hs.ne').const_mul s
  · have key := Measure.integral_comp_mul_left m s
    rw [abs_of_pos (inv_pos.mpr hs), smul_eq_mul, h.integral_eq_one] at key
    show (∫ x : ℝ, s * m (s * x)) = 1
    rw [integral_const_mul, key]; field_simp
  · have := (h.integrable_sq_mul.comp_mul_left' hs.ne').const_mul s⁻¹
    refine this.congr (Filter.Eventually.of_forall fun x => ?_)
    simp only [dilate]; field_simp
  · intro y; rw [ft_dilate m hs]; exact h.ft_im _
  · intro y; rw [ft_dilate m hs]; exact h.ft_nonneg _
  · rw [hft]; exact h.ft_integrable.comp_div hs.ne'

/-- Elementary optimisation in the scale parameter.  If `M > 0`, `V ≥ 0` and
`k ≤ s·M + a·V/s²` for every `s > 0`, then `k³ ≤ (27/4)·a·M²·V`. -/
lemma cube_le_of_forall_scale {M V a k : ℝ} (hM : 0 < M) (hV : 0 ≤ V) (ha : 0 < a)
    (H : ∀ s : ℝ, 0 < s → k ≤ s * M + a * (V / s ^ 2)) :
    k ^ 3 ≤ 27 / 4 * a * M ^ 2 * V := by
  have hrhs : 0 ≤ 27 / 4 * a * M ^ 2 * V := by positivity
  rcases le_or_gt k 0 with hk | hk
  · have : k ^ 3 ≤ 0 := by
      have := pow_nonneg (neg_nonneg.mpr hk) 3
      nlinarith
    linarith
  rcases hV.eq_or_lt with hV0 | hVpos
  · -- `V = 0`: take `s = k/(2M)` and get `k ≤ k/2`, impossible for `k > 0`.
    exfalso
    have := H (k / (2 * M)) (by positivity)
    rw [← hV0] at this
    have h2 : k / (2 * M) * M = k / 2 := by field_simp
    simp only [zero_div, mul_zero, add_zero] at this
    linarith
  · -- `V > 0`: take `s = (2aV/M)^{1/3}`, where `s·M + aV/s² = (3/2)·s·M`.
    set t : ℝ := 2 * a * V / M with ht
    have htpos : 0 < t := by positivity
    set s : ℝ := t ^ ((3 : ℕ)⁻¹ : ℝ) with hsdef
    have hspos : 0 < s := Real.rpow_pos_of_pos htpos _
    have hs3 : s ^ 3 = t := Real.rpow_inv_natCast_pow htpos.le (by norm_num)
    have hk1 := H s hspos
    have hval : s * M + a * (V / s ^ 2) = 3 / 2 * (s * M) := by
      have hVeq : a * V = s ^ 3 * M / 2 := by rw [hs3, ht]; field_simp
      have : a * (V / s ^ 2) = s * M / 2 := by
        rw [← mul_div_assoc, hVeq]; field_simp
      rw [this]; ring
    rw [hval] at hk1
    have hcube : k ^ 3 ≤ (3 / 2 * (s * M)) ^ 3 := pow_le_pow_left₀ hk.le hk1 3
    have : (3 / 2 * (s * M)) ^ 3 = 27 / 4 * a * M ^ 2 * V := by
      have : (3 / 2 * (s * M)) ^ 3 = 27 / 8 * s ^ 3 * M ^ 3 := by ring
      rw [this, hs3, ht]; field_simp; ring
    linarith

/-- **T_scaling.**  If every `m ∈ 𝒫` satisfies `m(0) + (4π²/3)·∫y²m ≥ k₀`, then every `m ∈ 𝒫`
satisfies `c(m) = m(0)²·∫y²m ≥ k₀³/(9π²)`.  (No sign condition on `k₀` is needed.) -/
theorem T_scaling (k₀ : ℝ)
    (hκ : ∀ m : ℝ → ℝ, Admissible m → k₀ ≤ m 0 + 4 * π ^ 2 / 3 * secondMoment m) :
    ∀ m : ℝ → ℝ, Admissible m → k₀ ^ 3 / (9 * π ^ 2) ≤ c m := by
  intro m hm
  have hπ : 0 < π := Real.pi_pos
  have key : k₀ ^ 3 ≤ 27 / 4 * (4 * π ^ 2 / 3) * m 0 ^ 2 * secondMoment m := by
    refine cube_le_of_forall_scale hm.pos_zero hm.secondMoment_nonneg (by positivity) ?_
    intro s hs
    have := hκ (dilate s m) (hm.dilate_admissible hs)
    rwa [dilate_zero, secondMoment_dilate m hs] at this
  rw [div_le_iff₀ (by positivity), c]
  nlinarith [key]

end Laue

import LaueConstant.Decoupling

/-! # Sanity check: the Gaussian `e^{-πx²}` lies in the class and has `λ = 1`.

This shows that the class `𝒫` (and the Laue class) is non-empty, so that statements quantified
over it are not vacuous, and that the normalisation of `laue` is the literature's (Gaussian
value `1`). -/

open MeasureTheory Real Set

namespace Laue

/-- The Gaussian density `e^{-πx²}` (self-dual for the `e^{-2πixy}` Fourier transform). -/
noncomputable def gauss (x : ℝ) : ℝ := Real.exp (-π * x ^ 2)

/-- Even Gaussian moments: `∫ x^{2k} e^{-πx²} dx = (2k-1)!! / (2π)^k`. -/
theorem integral_pow_mul_gauss (k : ℕ) :
    ∫ x : ℝ, x ^ (2 * k) * Real.exp (-π * x ^ 2) = ((2 * k - 1).doubleFactorial : ℝ) / (2 * π) ^ k := by
  have hπ : 0 < π := Real.pi_pos
  have h1 : (∫ x : ℝ, x ^ (2 * k) * Real.exp (-π * x ^ 2))
      = 2 * ∫ x in Ioi (0 : ℝ), x ^ (2 * k) * Real.exp (-π * x ^ 2) := by
    rw [← integral_comp_abs (f := fun x : ℝ => x ^ (2 * k) * Real.exp (-π * x ^ 2))]
    congr 1; ext x
    rw [pow_mul, pow_mul, sq_abs]
  have h2 : (∫ x in Ioi (0 : ℝ), x ^ (2 * k) * Real.exp (-π * x ^ 2))
      = ∫ x in Ioi (0 : ℝ), x ^ ((2 * k : ℕ) : ℝ) * Real.exp (-π * x ^ (2 : ℝ)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
    simp only [Real.rpow_natCast, Real.rpow_two]
  have h3 := integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := ((2 * k : ℕ) : ℝ)) (b := π)
    (by norm_num) (by have : (0 : ℝ) ≤ ((2 * k : ℕ) : ℝ) := Nat.cast_nonneg _; linarith) hπ
  have h4 : (((2 * k : ℕ) : ℝ) + 1) / 2 = (k : ℝ) + 1 / 2 := by push_cast; ring
  have h4' : -(((2 * k : ℕ) : ℝ) + 1) / 2 = -((k : ℝ) + 1 / 2) := by push_cast; ring
  rw [h1, h2, h3, h4, h4', Real.Gamma_nat_add_half]
  have h5 : π ^ (-((k : ℝ) + 1 / 2)) = (π ^ k)⁻¹ * (√π)⁻¹ := by
    rw [neg_add, Real.rpow_add hπ, Real.rpow_neg hπ.le, Real.rpow_natCast, Real.rpow_neg hπ.le,
      Real.sqrt_eq_rpow]
  rw [h5]
  have hs : √π ≠ 0 := (Real.sqrt_pos.mpr hπ).ne'
  field_simp
  rw [mul_pow, mul_comm]

lemma integrable_pow_mul_gauss (k : ℕ) :
    Integrable (fun x : ℝ => x ^ (2 * k) * Real.exp (-π * x ^ 2)) := by
  have := integrable_rpow_mul_exp_neg_mul_sq Real.pi_pos (s := ((2 * k : ℕ) : ℝ))
    (by have : (0 : ℝ) ≤ ((2 * k : ℕ) : ℝ) := Nat.cast_nonneg _; linarith)
  simpa only [Real.rpow_natCast] using this

lemma integral_gauss : ∫ x, gauss x = 1 := by
  have := integral_gaussian π
  rw [div_self Real.pi_pos.ne', Real.sqrt_one] at this
  exact this

lemma secondMoment_gauss : secondMoment gauss = 1 / (2 * π) := by
  have := integral_pow_mul_gauss 1
  simp only [mul_one, Nat.reduceSub, Nat.doubleFactorial, Nat.cast_one, pow_one] at this
  rw [secondMoment]; exact this

/-- `e^{-πx²}` is its own Fourier transform. -/
lemma ft_gauss (y : ℝ) : ft gauss y = (gauss y : ℂ) := by
  have h := congrFun (fourier_gaussian_pi (b := 1) (by simp)) y
  have e : (fun x : ℝ => ((gauss x : ℝ) : ℂ)) = fun x : ℝ => Complex.exp (-π * 1 * x ^ 2) := by
    funext x; simp [gauss]
  unfold ft
  rw [e, h]
  simp [gauss]

lemma ftRe_gauss : ftRe gauss = gauss := by
  funext y; simp [ftRe, ft_gauss]

/-- The Gaussian `e^{-πx²}` belongs to `𝒫`. -/
theorem gauss_admissible : Admissible gauss where
  continuous := by unfold gauss; fun_prop
  nonneg := fun x => (Real.exp_pos _).le
  integrable := integrable_exp_neg_mul_sq Real.pi_pos
  integral_eq_one := integral_gauss
  integrable_sq_mul := by simpa [gauss] using integrable_pow_mul_gauss 1
  ft_im := fun y => by rw [ft_gauss]; exact Complex.ofReal_im _
  ft_nonneg := fun y => by rw [ft_gauss, Complex.ofReal_re]; exact (Real.exp_pos _).le
  ft_integrable := by
    have : ft gauss = fun y => (gauss y : ℂ) := funext ft_gauss
    rw [this]
    exact (integrable_exp_neg_mul_sq Real.pi_pos).ofReal

/-- The Gaussian belongs to the Laue class (so the class is non-empty). -/
theorem gauss_laueAdmissible : LaueAdmissible gauss :=
  ⟨gauss_admissible, by rw [ftRe_gauss]; exact gauss_admissible.integrable_sq_mul⟩

/-- **Normalisation check**: Laue's functional of the Gaussian equals `1`. -/
theorem laue_gauss : laue gauss = 1 := by
  have hπ : π ≠ 0 := Real.pi_pos.ne'
  rw [gauss_admissible.laue_eq, ftRe_gauss, secondMoment_gauss]
  have h0 : gauss 0 = 1 := by simp [gauss]
  rw [h0]
  field_simp
  ring

/-- `c(gauss) = 1/(2π)`. -/
theorem c_gauss : c gauss = 1 / (2 * π) := by
  rw [c, secondMoment_gauss]; simp [gauss]

/-- The Gaussian is its own adjoint. -/
theorem adjoint_gauss : adjoint gauss = gauss := by
  funext y
  rw [gauss_admissible.adjoint_apply, ftRe_gauss]; simp [gauss]

end Laue

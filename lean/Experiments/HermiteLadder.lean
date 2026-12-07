import LaueConstant.Gaussian

/-!
Experiment for the certificate plan (upper certificate, step U1): Fourier transforms of
`xⁿ e^{-πx²}` by the "ladder" `𝓕(x f) = (i/2π) (𝓕 f)'`, using only Mathlib's
`Real.hasDerivAt_fourier` and `fourier_gaussian_pi`.

Proved here (no sorry):
* `hasDerivAt_fourier_gmon` : `d/dy 𝓕(xⁿ g)(y) = -2πi · 𝓕(xⁿ⁺¹ g)(y)`      (general `n`)
* `fourier_gmon_one`        : `𝓕(x g)(y)  = -i y g(y)`
* `fourier_gmon_two`        : `𝓕(x² g)(y) = (1/(2π) - y²) g(y)`
* `fourier_gmon`            : `𝓕(xⁿ g)(y) = P_n(y) g(y)` for all `n`, with `P₀ = 1`,
                              `P_{n+1} = (i/2π)(P_n' - 2πX P_n)` in `ℂ[X]`  (general theorem)
where `g(x) = e^{-πx²}`.
-/

open MeasureTheory Real Complex
open scoped FourierTransform

namespace Laue

/-- `xⁿ e^{-πx²}` as a complex-valued function. -/
noncomputable def gmon (n : ℕ) (x : ℝ) : ℂ := (x : ℂ) ^ n * cexp (-π * (x : ℂ) ^ 2)

lemma integrable_gmon (n : ℕ) : Integrable (gmon n) := by
  have h := integrable_rpow_mul_exp_neg_mul_sq Real.pi_pos (s := (n : ℝ))
    (by have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith)
  simp only [Real.rpow_natCast] at h
  refine (h.ofReal (𝕜 := ℂ)).congr (Filter.Eventually.of_forall fun x => ?_)
  simp [gmon]

lemma fourier_const_mul (c : ℂ) (f : ℝ → ℂ) (y : ℝ) :
    𝓕 (fun x => c * f x) y = c * 𝓕 f y := by
  simp only [Real.fourier_real_eq_integral_exp_smul, smul_eq_mul]
  rw [← integral_const_mul]; congr 1; ext v; ring

/-- The ladder step: `d/dy 𝓕(xⁿ g)(y) = -2πi · 𝓕(xⁿ⁺¹ g)(y)`. -/
lemma hasDerivAt_fourier_gmon (n : ℕ) (y : ℝ) :
    HasDerivAt (𝓕 (gmon n)) (-2 * π * I * 𝓕 (gmon (n + 1)) y) y := by
  have hx : Integrable (fun x : ℝ => x • gmon n x) := by
    refine (integrable_gmon (n + 1)).congr (Filter.Eventually.of_forall fun x => ?_)
    simp only [gmon, Complex.real_smul]; ring
  have h := Real.hasDerivAt_fourier (integrable_gmon n) hx y
  have e : (fun x : ℝ => (-2 * π * I * x) • gmon n x)
      = fun x : ℝ => (-2 * π * I) * gmon (n + 1) x := by
    funext x; simp only [gmon, smul_eq_mul]; ring
  rw [e, fourier_const_mul] at h
  exact h

lemma fourier_gmon_zero : 𝓕 (gmon 0) = fun y : ℝ => cexp (-π * (y : ℂ) ^ 2) := by
  have h := fourier_gaussian_pi (b := 1) (by simp)
  have e : gmon 0 = fun x : ℝ => cexp (-π * 1 * (x : ℂ) ^ 2) := by
    funext x; simp [gmon]
  rw [e, h]; funext y; simp

lemma hasDerivAt_cgauss (y : ℝ) :
    HasDerivAt (fun y : ℝ => cexp (-π * (y : ℂ) ^ 2))
      (cexp (-π * (y : ℂ) ^ 2) * (-π * (2 * y))) y := by
  have h : HasDerivAt (fun z : ℂ => cexp (-π * z ^ 2))
      (cexp (-π * (y : ℂ) ^ 2) * (-π * (2 * (y : ℂ)))) (y : ℂ) := by
    have := (((hasDerivAt_id' (y : ℂ)).pow 2).const_mul (-(π : ℂ))).cexp
    convert this using 1
    simp
  exact h.comp_ofReal

/-- `𝓕(x e^{-πx²})(y) = -i y e^{-πy²}`. -/
lemma fourier_gmon_one (y : ℝ) : 𝓕 (gmon 1) y = -I * y * cexp (-π * (y : ℂ) ^ 2) := by
  have h1 := hasDerivAt_fourier_gmon 0 y
  rw [fourier_gmon_zero] at h1
  have h2 := h1.unique (hasDerivAt_cgauss y)
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
  have : 𝓕 (gmon 1) y = (cexp (-π * (y : ℂ) ^ 2) * (-π * (2 * y))) / (-2 * π * I) := by
    rw [← h2]; field_simp
  rw [this]; field_simp
  ring_nf; simp [Complex.I_sq]

/-- `𝓕(x² e^{-πx²})(y) = (1/(2π) - y²) e^{-πy²}`. -/
lemma fourier_gmon_two (y : ℝ) :
    𝓕 (gmon 2) y = (1 / (2 * π) - (y : ℂ) ^ 2) * cexp (-π * (y : ℂ) ^ 2) := by
  have h1 := hasDerivAt_fourier_gmon 1 y
  have e : 𝓕 (gmon 1) = fun y : ℝ => -I * y * cexp (-π * (y : ℂ) ^ 2) := funext fourier_gmon_one
  rw [e] at h1
  have hd : HasDerivAt (fun y : ℝ => -I * y * cexp (-π * (y : ℂ) ^ 2))
      (-I * 1 * cexp (-π * (y : ℂ) ^ 2) + -I * y * (cexp (-π * (y : ℂ) ^ 2) * (-π * (2 * y)))) y := by
    have hid : HasDerivAt (fun y : ℝ => -I * (y : ℂ)) (-I * 1) y :=
      ((hasDerivAt_id' (y : ℂ)).const_mul (-I)).comp_ofReal
    exact hid.mul (hasDerivAt_cgauss y)
  have h2 := h1.unique hd
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
  have : 𝓕 (gmon 2) y = (-I * 1 * cexp (-π * (y : ℂ) ^ 2)
      + -I * y * (cexp (-π * (y : ℂ) ^ 2) * (-π * (2 * y)))) / (-2 * π * I) := by
    rw [← h2]; field_simp
  rw [this]; field_simp
  ring_nf

/-- The polynomials `P_n` with `𝓕(xⁿ e^{-πx²})(y) = P_n(y) e^{-πy²}`:
`P₀ = 1`, `P_{n+1} = (i/2π)(P_n' - 2π X P_n)`. -/
noncomputable def ladderPoly : ℕ → Polynomial ℂ
  | 0 => 1
  | n + 1 => Polynomial.C (I / (2 * π)) *
      (Polynomial.derivative (ladderPoly n) - Polynomial.C (2 * π : ℂ) * Polynomial.X * ladderPoly n)

/-- **General ladder theorem**: `𝓕(xⁿ e^{-πx²})(y) = P_n(y) e^{-πy²}` for every `n`. -/
theorem fourier_gmon (n : ℕ) :
    𝓕 (gmon n) = fun y : ℝ => (ladderPoly n).eval (y : ℂ) * cexp (-π * (y : ℂ) ^ 2) := by
  induction n with
  | zero => rw [fourier_gmon_zero]; funext y; simp [ladderPoly]
  | succ n ih =>
    funext y
    have h1 := hasDerivAt_fourier_gmon n y
    rw [ih] at h1
    have hd : HasDerivAt (fun y : ℝ => (ladderPoly n).eval (y : ℂ) * cexp (-π * (y : ℂ) ^ 2))
        ((Polynomial.derivative (ladderPoly n)).eval (y : ℂ) * cexp (-π * (y : ℂ) ^ 2)
          + (ladderPoly n).eval (y : ℂ) * (cexp (-π * (y : ℂ) ^ 2) * (-π * (2 * y)))) y :=
      ((ladderPoly n).hasDerivAt (y : ℂ)).comp_ofReal.mul (hasDerivAt_cgauss y)
    have h2 := h1.unique hd
    have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
    have hne : (-2 * π * I : ℂ) ≠ 0 := by simp [hπ]
    have h3 : 𝓕 (gmon (n + 1)) y = ((Polynomial.derivative (ladderPoly n)).eval (y : ℂ) * cexp (-π * (y : ℂ) ^ 2)
          + (ladderPoly n).eval (y : ℂ) * (cexp (-π * (y : ℂ) ^ 2) * (-π * (2 * y)))) / (-2 * π * I) := by
      rw [← h2]; field_simp
    rw [h3, div_eq_iff hne]
    simp only [ladderPoly, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub,
      Polynomial.eval_X]
    field_simp
    linear_combination (((Polynomial.derivative (ladderPoly n)).eval (y : ℂ)
      - 2 * π * y * (ladderPoly n).eval (y : ℂ))) * Complex.I_sq
end Laue

#print axioms Laue.hasDerivAt_fourier_gmon
#print axioms Laue.fourier_gmon_two
#print axioms Laue.fourier_gmon

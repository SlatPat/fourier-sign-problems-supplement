import LaueConstant.Defs

/-! # Basic facts about the admissible class: evenness, inversion, `p(0) = ∫ p̂ > 0`. -/

open MeasureTheory Real Complex
open scoped FourierTransform ComplexConjugate

namespace Laue

/-- The Fourier transform as an explicit integral. -/
lemma ft_eq_integral (q : ℝ → ℝ) (y : ℝ) :
    ft q y = ∫ v : ℝ, Complex.exp (↑(-2 * π * v * y) * Complex.I) * (q v : ℂ) := by
  simp only [ft, Real.fourier_real_eq_integral_exp_smul, smul_eq_mul]

/-- `q̂(-y) = conj q̂(y)` for real-valued `q`. -/
lemma ft_neg (q : ℝ → ℝ) (y : ℝ) : ft q (-y) = conj (ft q y) := by
  rw [ft_eq_integral, ft_eq_integral, ← integral_conj]
  congr 1; ext v
  simp only [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, Complex.conj_I]
  congr 2; push_cast; ring

/-- The real part of the Fourier transform of a real function is even. -/
lemma ftRe_neg (q : ℝ → ℝ) (y : ℝ) : ftRe q (-y) = ftRe q y := by
  simp [ftRe, ft_neg]

/-- `q̂(0) = ∫ q`. -/
lemma ft_zero (q : ℝ → ℝ) : ft q 0 = ((∫ x, q x : ℝ) : ℂ) := by
  rw [ft_eq_integral, ← integral_complex_ofReal]
  congr 1; ext v; simp

lemma ftRe_zero (q : ℝ → ℝ) : ftRe q 0 = ∫ x, q x := by
  simp [ftRe, ft_zero]

/-- The Fourier transform of an integrable function is continuous. -/
lemma continuous_ft {q : ℝ → ℝ} (hq : Integrable q) : Continuous (ft q) := by
  unfold ft
  exact VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
    (innerSL ℝ).continuous₂ hq.ofReal

lemma continuous_ftRe {q : ℝ → ℝ} (hq : Integrable q) : Continuous (ftRe q) :=
  Complex.continuous_re.comp (continuous_ft hq)

/-- Linearity: `(q/a)^ = q̂/a`. -/
lemma ft_div_const (q : ℝ → ℝ) (a : ℝ) (y : ℝ) :
    ft (fun x => q x / a) y = ft q y / a := by
  rw [ft_eq_integral, ft_eq_integral, ← integral_div]
  congr 1; ext v; push_cast; ring

namespace Admissible

variable {p : ℝ → ℝ}

/-- For `p ∈ 𝒫` the Fourier transform is the real function `ftRe p`. -/
lemma ft_eq (h : Admissible p) (y : ℝ) : ft p y = (ftRe p y : ℂ) :=
  Complex.ext (by simp [ftRe]) (by simp [h.ft_im y])

lemma ftRe_nonneg (h : Admissible p) (y : ℝ) : 0 ≤ ftRe p y := h.ft_nonneg y

lemma integrable_ftRe (h : Admissible p) : Integrable (ftRe p) := h.ft_integrable.re

lemma continuous_ftRe (h : Admissible p) : Continuous (ftRe p) := Laue.continuous_ftRe h.integrable

/-- `p̂(0) = 1`. -/
lemma ftRe_zero (h : Admissible p) : ftRe p 0 = 1 := by
  rw [Laue.ftRe_zero, h.integral_eq_one]

/-- Fourier inversion: `(p̂)^(x) = p(-x)`. -/
lemma ft_ftRe_eq_neg (h : Admissible p) (x : ℝ) : ft (ftRe p) x = (p (-x) : ℂ) := by
  have hc : Continuous (fun x : ℝ => (p x : ℂ)) := Complex.continuous_ofReal.comp h.continuous
  have hinv := hc.fourierInv_fourier_eq h.integrable.ofReal h.ft_integrable
  have h1 : (𝓕 (fun x : ℝ => (p x : ℂ))) = fun y => (ftRe p y : ℂ) := funext h.ft_eq
  have h2 := congrFun hinv (-x)
  rw [Real.fourierInv_eq_fourier_neg, neg_neg, h1] at h2
  exact h2

/-- `p ∈ 𝒫` is even (because `p̂` is real). -/
lemma even (h : Admissible p) (x : ℝ) : p (-x) = p x := by
  have h1 := h.ft_ftRe_eq_neg x
  have h2 := h.ft_ftRe_eq_neg (-x)
  rw [ft_neg, h1, neg_neg, Complex.conj_ofReal] at h2
  exact_mod_cast h2

/-- Fourier inversion for `p ∈ 𝒫`: `(p̂)^ = p`. -/
lemma ft_ftRe (h : Admissible p) (x : ℝ) : ft (ftRe p) x = (p x : ℂ) := by
  rw [h.ft_ftRe_eq_neg, h.even]

lemma ftRe_ftRe (h : Admissible p) : ftRe (ftRe p) = p := by
  funext x; simp [ftRe, h.ft_ftRe x]

/-- `∫ p̂ = p(0)`. -/
lemma integral_ftRe (h : Admissible p) : ∫ y, ftRe p y = p 0 := by
  have := h.ft_ftRe 0
  rw [ft_zero] at this
  exact_mod_cast this

/-- `p(0) > 0`. -/
lemma pos_zero (h : Admissible p) : 0 < p 0 := by
  rw [← h.integral_ftRe, integral_pos_iff_support_of_nonneg h.ftRe_nonneg h.integrable_ftRe]
  have hopen : IsOpen (Function.support (ftRe p)) := h.continuous_ftRe.isOpen_support
  refine hopen.measure_pos volume ⟨0, ?_⟩
  simp [h.ftRe_zero]

lemma secondMoment_nonneg (h : Admissible p) : 0 ≤ secondMoment p :=
  integral_nonneg fun x => mul_nonneg (sq_nonneg x) (h.nonneg x)

lemma c_nonneg (h : Admissible p) : 0 ≤ c p :=
  mul_nonneg (sq_nonneg _) h.secondMoment_nonneg

/-- The mean of `p ∈ 𝒫` is `0`. -/
lemma mean_eq_zero (h : Admissible p) : mean p = 0 := by
  have h1 : mean p = ∫ x : ℝ, (-x) * p (-x) := by
    unfold mean
    exact (integral_neg_eq_self (fun x : ℝ => x * p x) volume).symm
  have h2 : (∫ x : ℝ, (-x) * p (-x)) = - mean p := by
    unfold mean
    rw [← integral_neg]
    congr 1; ext x; rw [h.even]; ring
  linarith

/-- For `p ∈ 𝒫`, `Var(p) = ∫ x² p(x) dx`. -/
lemma variance_eq (h : Admissible p) : variance p = secondMoment p := by
  simp [variance, secondMoment, h.mean_eq_zero]

end Admissible

end Laue

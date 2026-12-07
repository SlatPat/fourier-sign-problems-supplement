import LaueConstant.Decoupling
import LaueConstant.Scaling

/-! # Agreement with the literature's (characteristic-function) convention

In the literature (Dreier 1996; Gneiting 1997; Dreier–Ehm–Gneiting–Richards 2001) a density `p`
with non-negative integrable characteristic function `φ(t) = ∫ e^{itx} p(x) dx` has the
*adjoint density* `p̃ = φ / ∫φ`, and Laue's constant is `Λ = inf σ² σ̃²`, the infimum of the
product of the variances of `p` and `p̃`.

Here we define these objects literally (`charFn`, `adjointLit`, `laueLit`) and prove that
`laueLit p = laue p` on the admissible class, where `laue` is the `e^{-2πixy}`-convention formula
of `Defs.lean`. -/

open MeasureTheory Real
open scoped ComplexConjugate

namespace Laue

/-- The characteristic function `φ(t) = ∫ e^{itx} p(x) dx` of a density `p`
(probabilists' convention). -/
noncomputable def charFn (p : ℝ → ℝ) (t : ℝ) : ℂ :=
  ∫ x : ℝ, Complex.exp (↑(t * x) * Complex.I) * (p x : ℂ)

/-- The adjoint density of the literature, `p̃(t) = φ(t) / ∫ φ(s) ds`
(for `p ∈ 𝒫` the characteristic function `φ` is real and non-negative). -/
noncomputable def adjointLit (p : ℝ → ℝ) (t : ℝ) : ℝ := (charFn p t).re / ∫ s, (charFn p s).re

/-- Laue's functional exactly as in the literature: the product `σ² σ̃²` of the variance of `p`
and the variance of its adjoint density `p̃ = φ/∫φ`. -/
noncomputable def laueLit (p : ℝ → ℝ) : ℝ := variance p * variance (adjointLit p)

/-- `φ(t) = p̂(-t/(2π))`. -/
lemma charFn_eq_ft (p : ℝ → ℝ) (t : ℝ) : charFn p t = ft p (-(t / (2 * π))) := by
  rw [charFn, ft_eq_integral]
  congr 1; ext x
  have : -2 * π * x * -(t / (2 * π)) = t * x := by field_simp
  rw [this]

lemma re_charFn (p : ℝ → ℝ) (t : ℝ) : (charFn p t).re = ftRe p (t / (2 * π)) := by
  rw [charFn_eq_ft]; exact ftRe_neg p _

/-- For `p ∈ 𝒫` the characteristic function is real: `φ(t) = p̂(t/(2π))`. -/
lemma Admissible.charFn_eq {p : ℝ → ℝ} (h : Admissible p) (t : ℝ) :
    charFn p t = (ftRe p (t / (2 * π)) : ℂ) := by
  rw [charFn_eq_ft, h.ft_eq, ftRe_neg]

/-- The literature's adjoint density is the dilation by `1/(2π)` of the adjoint density
`p̂/∫p̂` of the `e^{-2πixy}` convention: `p̃_lit(t) = (2π)⁻¹ p̃(t/(2π))`. -/
lemma Admissible.adjointLit_eq {p : ℝ → ℝ} (h : Admissible p) :
    adjointLit p = dilate (1 / (2 * π)) (adjoint p) := by
  have hπ : 0 < π := Real.pi_pos
  have hint : (∫ s, (charFn p s).re) = 2 * π * p 0 := by
    have h1 : (fun s => (charFn p s).re) = fun s => ftRe p (s / (2 * π)) := funext (re_charFn p)
    rw [h1, Measure.integral_comp_div (ftRe p) (2 * π), h.integral_ftRe,
      abs_of_pos (by positivity), smul_eq_mul]
  funext t
  rw [adjointLit, hint, re_charFn, dilate, h.adjoint_apply]
  have hp0 := h.pos_zero
  have : 1 / (2 * π) * t = t / (2 * π) := by ring
  rw [this]; field_simp

/-- The literature's adjoint density is again in `𝒫`. -/
theorem LaueAdmissible.adjointLit_admissible {p : ℝ → ℝ} (h : LaueAdmissible p) :
    Admissible (adjointLit p) := by
  rw [h.admissible.adjointLit_eq]
  exact h.adjoint_admissible.dilate_admissible (by positivity)

/-- **Agreement with the literature.**  For `p` in the Laue class, the product of variances
`Var(p)·Var(p̃)` (with `p̃ = φ/∫φ` the adjoint density in the characteristic-function convention)
equals the formula `laue p = 4π² (∫x²p)(∫y²p̂)/(p(0)p̂(0))`. -/
theorem LaueAdmissible.laueLit_eq_laue {p : ℝ → ℝ} (h : LaueAdmissible p) :
    laueLit p = laue p := by
  have ha := h.admissible
  have hπ : 0 < π := Real.pi_pos
  have hp0 := ha.pos_zero
  rw [laueLit, ha.variance_eq, h.adjointLit_admissible.variance_eq, ha.adjointLit_eq,
    secondMoment_dilate _ (by positivity), ha.secondMoment_adjoint, ha.laue_eq]
  field_simp
  ring

/-- The finite-adjoint-variance condition, in the literature's terms. -/
theorem laueAdmissible_iff {p : ℝ → ℝ} :
    LaueAdmissible p ↔ Admissible p ∧ Integrable (fun t : ℝ => t ^ 2 * adjointLit p t) := by
  have hπ : 0 < π := Real.pi_pos
  constructor
  · intro h
    exact ⟨h.admissible, h.adjointLit_admissible.integrable_sq_mul⟩
  · rintro ⟨ha, hint⟩
    refine ⟨ha, ?_⟩
    have hp0 := ha.pos_zero
    rw [ha.adjointLit_eq] at hint
    -- `t² · (2π)⁻¹ p̃(t/(2π))` integrable ⟹ (substituting `t = 2π y`) `y² p̂(y)` integrable
    have h1 := (hint.comp_mul_left' (R := 2 * π) (by positivity)).const_mul (p 0 / (2 * π))
    refine h1.congr (Filter.Eventually.of_forall fun y => ?_)
    simp only [dilate]
    rw [ha.adjoint_apply]
    have : 1 / (2 * π) * (2 * π * y) = y := by field_simp
    rw [this]; field_simp

end Laue

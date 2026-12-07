import LaueConstant.Basic

/-! # The decoupling identity `λ(p) = 4π² c(p) c(p̃)` and `p̃ ∈ 𝒫`. -/

open MeasureTheory Real

namespace Laue

variable {p : ℝ → ℝ}

/-- The adjoint density is `p̂ / p(0)`. -/
lemma Admissible.adjoint_apply (h : Admissible p) (y : ℝ) : adjoint p y = ftRe p y / p 0 := by
  simp [adjoint, h.integral_ftRe]

lemma Admissible.adjoint_eq (h : Admissible p) : adjoint p = fun y => ftRe p y / p 0 :=
  funext h.adjoint_apply

/-- `p̃(0) = 1 / p(0)`. -/
lemma Admissible.adjoint_zero (h : Admissible p) : adjoint p 0 = 1 / p 0 := by
  rw [h.adjoint_apply, h.ftRe_zero]

/-- The Fourier transform of the adjoint density is `p / p(0)`. -/
lemma Admissible.ft_adjoint (h : Admissible p) (y : ℝ) :
    ft (adjoint p) y = ((p y / p 0 : ℝ) : ℂ) := by
  rw [h.adjoint_eq, ft_div_const, h.ft_ftRe]; push_cast; rfl

lemma Admissible.ftRe_adjoint (h : Admissible p) : ftRe (adjoint p) = fun y => p y / p 0 := by
  funext y; simp only [ftRe, h.ft_adjoint, Complex.ofReal_re]

lemma Admissible.secondMoment_adjoint (h : Admissible p) :
    secondMoment (adjoint p) = secondMoment (ftRe p) / p 0 := by
  unfold secondMoment
  rw [h.adjoint_eq, ← integral_div]
  congr 1; ext y; ring

/-- **`p̃ ∈ 𝒫`**: the adjoint of a density in `𝒫` with finite adjoint variance is again in `𝒫`. -/
theorem LaueAdmissible.adjoint_admissible (h : LaueAdmissible p) : Admissible (adjoint p) := by
  have ha := h.admissible
  have hp0 := ha.pos_zero
  refine
    { continuous := ?_, nonneg := ?_, integrable := ?_, integral_eq_one := ?_,
      integrable_sq_mul := ?_, ft_im := ?_, ft_nonneg := ?_, ft_integrable := ?_ }
  · rw [ha.adjoint_eq]; exact ha.continuous_ftRe.div_const _
  · intro y; rw [ha.adjoint_apply]; exact div_nonneg (ha.ftRe_nonneg y) hp0.le
  · rw [ha.adjoint_eq]; exact ha.integrable_ftRe.div_const _
  · rw [ha.adjoint_eq, integral_div, ha.integral_ftRe, div_self hp0.ne']
  · rw [ha.adjoint_eq]
    have := h.integrable_sq_mul_ft.div_const (p 0)
    refine this.congr (Filter.Eventually.of_forall fun y => ?_)
    simp only; ring
  · intro y; rw [ha.ft_adjoint]; exact Complex.ofReal_im _
  · intro y; rw [ha.ft_adjoint, Complex.ofReal_re]; exact div_nonneg (ha.nonneg y) hp0.le
  · have : ft (adjoint p) = fun y => ((p y / p 0 : ℝ) : ℂ) := funext ha.ft_adjoint
    rw [this]
    exact (ha.integrable.div_const _).ofReal

/-- The adjoint of a density in the Laue class is again in the Laue class. -/
theorem LaueAdmissible.adjoint_laueAdmissible (h : LaueAdmissible p) : LaueAdmissible (adjoint p) := by
  refine ⟨h.adjoint_admissible, ?_⟩
  rw [h.admissible.ftRe_adjoint]
  refine (h.admissible.integrable_sq_mul.div_const (p 0)).congr
    (Filter.Eventually.of_forall fun y => ?_)
  simp only; ring

/-- Taking adjoints is an involution on `𝒫`. -/
theorem LaueAdmissible.adjoint_adjoint (h : LaueAdmissible p) : adjoint (adjoint p) = p := by
  have ha := h.admissible
  have hp0 := ha.pos_zero
  funext y
  rw [h.adjoint_admissible.adjoint_apply, ha.ftRe_adjoint, ha.adjoint_zero]
  field_simp

/-- The closed form of Laue's functional on `𝒫`:
`λ(p) = 4π² (∫ x² p) (∫ y² p̂) / p(0)`. -/
theorem Admissible.laue_eq (h : Admissible p) :
    laue p = 4 * π ^ 2 * secondMoment p * secondMoment (ftRe p) / p 0 := by
  rw [laue, h.ftRe_zero, mul_one]

/-- **Decoupling identity**: `λ(p) = 4π² · c(p) · c(p̃)` for `p ∈ 𝒫`. -/
theorem Admissible.laue_eq_c_mul_c (h : Admissible p) :
    laue p = 4 * π ^ 2 * c p * c (adjoint p) := by
  have hp0 := h.pos_zero
  rw [h.laue_eq, c, c, h.adjoint_zero, h.secondMoment_adjoint]
  field_simp

/-- **T_decouple.**  For `p ∈ 𝒫` with finite adjoint variance: the adjoint density `p̃ = p̂/∫p̂`
lies in `𝒫`, and `λ(p) = 4π² · c(p) · c(p̃)`. -/
theorem T_decouple (p : ℝ → ℝ) (h : LaueAdmissible p) :
    Admissible (adjoint p) ∧ laue p = 4 * π ^ 2 * c p * c (adjoint p) :=
  ⟨h.adjoint_admissible, h.admissible.laue_eq_c_mul_c⟩

end Laue

import Mathlib


-- ======== Defs.lean ========
section FileDefs

/-!
# Laue's constant: definitions

Conventions.  Throughout, the Fourier transform is Mathlib's `𝓕`, i.e.

  `p̂(y) = ∫ p(x) e^{-2πixy} dx`.

The literature on Laue's constant (Laue, Rossberg, Dreier 1996, Gneiting 1997,
Laeng–Morpurgo 1999, Dreier–Ehm–Gneiting–Richards 2001) uses the probabilists'
characteristic function `φ(t) = ∫ e^{itx} p(x) dx`; the two are related by `φ(t) = p̂(-t/(2π))`.
Both conventions are formalised below and are proved equivalent in `LaueConstant/Literature.lean`.
-/
open MeasureTheory Real
open scoped FourierTransform

namespace Laue

/-- The Fourier transform of a real-valued function `p : ℝ → ℝ`, as a complex-valued function,
in Mathlib's convention: `ft p y = ∫ p(x) e^{-2πixy} dx`. -/
noncomputable def ft (p : ℝ → ℝ) : ℝ → ℂ := 𝓕 (fun x : ℝ => (p x : ℂ))

/-- The real part of the Fourier transform of `p`.  For `p` in the admissible class the Fourier
transform is real, so this *is* the Fourier transform (lemma `Admissible.ft_eq`). -/
noncomputable def ftRe (p : ℝ → ℝ) (y : ℝ) : ℝ := (ft p y).re

/-- **The admissible class `𝒫`.**
`Admissible p` says that `p : ℝ → ℝ` is a continuous probability density on `ℝ`
(`p ≥ 0`, `p` Lebesgue integrable, `∫ p = 1`) with finite second moment (`x² p(x)` integrable)
whose Fourier transform `p̂` is real-valued, non-negative, and integrable.

(`p̂` real forces `p` even, see `Admissible.even`; so the mean of `p` is `0` and
`Var(p) = ∫ x² p(x) dx`, see `Admissible.variance_eq`.) -/
structure Admissible (p : ℝ → ℝ) : Prop where
  /-- `p` is continuous. -/
  continuous : Continuous p
  /-- `p ≥ 0`. -/
  nonneg : ∀ x, 0 ≤ p x
  /-- `p` is Lebesgue integrable. -/
  integrable : Integrable p
  /-- `∫ p = 1`. -/
  integral_eq_one : ∫ x, p x = 1
  /-- finite second moment: `x ↦ x² p(x)` is integrable. -/
  integrable_sq_mul : Integrable (fun x : ℝ => x ^ 2 * p x)
  /-- the Fourier transform of `p` is real-valued. -/
  ft_im : ∀ y, (ft p y).im = 0
  /-- the Fourier transform of `p` is non-negative. -/
  ft_nonneg : ∀ y, 0 ≤ (ft p y).re
  /-- the Fourier transform of `p` is integrable. -/
  ft_integrable : Integrable (ft p)

/-- The second moment `∫ x² p(x) dx` (Bochner integral; equal to `0` by convention if
`x² p(x)` is not integrable, which is why integrability is always assumed separately). -/
noncomputable def secondMoment (p : ℝ → ℝ) : ℝ := ∫ x, x ^ 2 * p x

/-- The mean `∫ x p(x) dx` of a density. -/
noncomputable def mean (p : ℝ → ℝ) : ℝ := ∫ x, x * p x

/-- The variance `∫ (x - μ)² p(x) dx`, `μ = mean p`, of a density. -/
noncomputable def variance (p : ℝ → ℝ) : ℝ := ∫ x, (x - mean p) ^ 2 * p x

/-- The scale-invariant functional `c(p) = p(0)² · ∫ x² p(x) dx`. -/
noncomputable def c (p : ℝ → ℝ) : ℝ := p 0 ^ 2 * secondMoment p

/-- The adjoint density in the `e^{-2πixy}` convention: `p̃ = p̂ / ∫ p̂` (and `∫ p̂ = p(0)` by
Fourier inversion, see `Admissible.integral_ftRe`). -/
noncomputable def adjoint (p : ℝ → ℝ) : ℝ → ℝ := fun y => ftRe p y / ∫ t, ftRe p t

/-- The class over which Laue's constant is an infimum: `p ∈ 𝒫` whose adjoint density has a
finite second moment, i.e. `y ↦ y² p̂(y)` is integrable. -/
structure LaueAdmissible (p : ℝ → ℝ) : Prop where
  /-- `p ∈ 𝒫`. -/
  admissible : Admissible p
  /-- the adjoint density has a finite second moment. -/
  integrable_sq_mul_ft : Integrable (fun y : ℝ => y ^ 2 * ftRe p y)

/-- **Laue's functional** in the `e^{-2πixy}` convention (Laeng–Morpurgo 1999):

  `λ(p) = 4π² · (∫ x² p(x) dx) · (∫ y² p̂(y) dy) / (p(0) · p̂(0))`.

For `p ∈ 𝒫` one has `p̂(0) = ∫ p = 1`.  In `LaueConstant/Literature.lean` this is proved equal to
the literature's `Var(p) · Var(p̃)`, where `p̃ = φ/∫φ` is the adjoint density built from the
characteristic function `φ(t) = ∫ e^{itx} p(x) dx`. -/
noncomputable def laue (p : ℝ → ℝ) : ℝ :=
  4 * π ^ 2 * secondMoment p * secondMoment (ftRe p) / (p 0 * ftRe p 0)

/-- **Laue's constant** `Λ = inf { λ(p) : p ∈ 𝒫, ∫ y² p̂(y) dy < ∞ }`. -/
noncomputable def laueConstant : ℝ := sInf {l : ℝ | ∃ p, LaueAdmissible p ∧ laue p = l}

/-- `c* = inf { p(0)² ∫ x² p : p ∈ 𝒫 }`. -/
noncomputable def cStar : ℝ := sInf {l : ℝ | ∃ p, Admissible p ∧ c p = l}

/-- The dilation `m_s(x) = s · m(s x)` of a density. -/
def dilate (s : ℝ) (m : ℝ → ℝ) : ℝ → ℝ := fun x => s * m (s * x)

/-- The numerical hypothesis `κ ≥ k₀`:  every `m ∈ 𝒫` satisfies
`m(0) + (4π²/3) ∫ y² m(y) dy ≥ k₀`.  For `k₀ = 2.3382059` this is the statement proved by the
(interval-arithmetic) dual certificate; it is an explicit hypothesis here. -/
def KappaBound (k₀ : ℝ) : Prop :=
  ∀ m : ℝ → ℝ, Admissible m → k₀ ≤ m 0 + 4 * π ^ 2 / 3 * secondMoment m

end Laue

end FileDefs


-- ======== Basic.lean ========
section FileBasic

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

end FileBasic


-- ======== Decoupling.lean ========
section FileDecoupling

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
    laue p = 2 * π ^ 2 * c p * c (adjoint p) := by
  have hp0 := h.pos_zero
  rw [h.laue_eq, c, c, h.adjoint_zero, h.secondMoment_adjoint]
  field_simp

/-- **T_decouple.**  For `p ∈ 𝒫` with finite adjoint variance: the adjoint density `p̃ = p̂/∫p̂`
lies in `𝒫`, and `λ(p) = 4π² · c(p) · c(p̃)`. -/
theorem T_decouple (p : ℝ → ℝ) (h : LaueAdmissible p) :
    Admissible (adjoint p) ∧ laue p = 4 * π ^ 2 * c p * c (adjoint p) :=
  ⟨h.adjoint_admissible, h.admissible.laue_eq_c_mul_c⟩

end Laue

end FileDecoupling


-- ======== Scaling.lean ========
section FileScaling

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

end FileScaling


-- ======== Gaussian.lean ========
section FileGaussian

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

end FileGaussian


-- ======== Main.lean ========
section FileMain

/-! # The conditional lower bound for Laue's constant. -/

open MeasureTheory Real

namespace Laue

/-- From `κ ≥ k₀ ≥ 0` to `λ(p) ≥ 4k₀⁶/(81π²)` for every `p` in the Laue class. -/
theorem laue_ge_of_kappaBound (k₀ : ℝ) (hk : 0 ≤ k₀) (hκ : KappaBound k₀)
    (p : ℝ → ℝ) (hp : LaueAdmissible p) : 4 * k₀ ^ 6 / (81 * π ^ 2) ≤ laue p := by
  have hπ : 0 < π := Real.pi_pos
  have h1 := T_scaling k₀ hκ p hp.admissible
  have h2 := T_scaling k₀ hκ (adjoint p) hp.adjoint_admissible
  have hK : 0 ≤ k₀ ^ 3 / (9 * π ^ 2) := by positivity
  rw [hp.admissible.laue_eq_c_mul_c]
  have h3 : k₀ ^ 3 / (9 * π ^ 2) * (k₀ ^ 3 / (9 * π ^ 2)) ≤ c p * c (adjoint p) :=
    mul_le_mul h1 h2 hK (hK.trans h1)
  have h4 : 4 * k₀ ^ 6 / (81 * π ^ 2)
      = 4 * π ^ 2 * (k₀ ^ 3 / (9 * π ^ 2) * (k₀ ^ 3 / (9 * π ^ 2))) := by
    field_simp; ring
  have h5 : (0 : ℝ) ≤ 4 * π ^ 2 := by positivity
  calc 4 * k₀ ^ 6 / (81 * π ^ 2)
      = 4 * π ^ 2 * (k₀ ^ 3 / (9 * π ^ 2) * (k₀ ^ 3 / (9 * π ^ 2))) := h4
    _ ≤ 4 * π ^ 2 * (c p * c (adjoint p)) := mul_le_mul_of_nonneg_left h3 h5
    _ = 4 * π ^ 2 * c p * c (adjoint p) := by ring

/-- The purely numerical step: `4·(2.3382059)⁶/(81π²) ≥ 0.817658`. -/
lemma numeric_bound :
    (817658 / 1000000 : ℝ) ≤ 4 * (23382059 / 10000000 : ℝ) ^ 6 / (81 * π ^ 2) := by
  have hπ : 0 < π := Real.pi_pos
  have h1 : π ^ 2 < (3.14159265358979323847 : ℝ) ^ 2 :=
    pow_lt_pow_left₀ Real.pi_lt_d20 hπ.le (by norm_num)
  rw [le_div_iff₀ (by positivity)]
  have h2 : (817658 / 1000000 : ℝ) * (81 * (3.14159265358979323847 : ℝ) ^ 2)
      ≤ 4 * (23382059 / 10000000 : ℝ) ^ 6 := by norm_num
  nlinarith [h1, h2]

/-- Sharpness of the numerical step: `4·(2.3382059)⁶/(81π²) < 0.817659`, so the decoupling
argument cannot give more than `0.817659` from the hypothesis `κ ≥ 2.3382059`. -/
lemma numeric_bound_sharp :
    4 * (23382059 / 10000000 : ℝ) ^ 6 / (81 * π ^ 2) < (817659 / 1000000 : ℝ) := by
  have hπ : 0 < π := Real.pi_pos
  have h1 : (3.14159265358979323846 : ℝ) ^ 2 < π ^ 2 :=
    pow_lt_pow_left₀ Real.pi_gt_d20 (by norm_num) (by norm_num)
  rw [div_lt_iff₀ (by positivity)]
  have h2 : 4 * (23382059 / 10000000 : ℝ) ^ 6
      < (817659 / 1000000 : ℝ) * (81 * (3.14159265358979323846 : ℝ) ^ 2) := by norm_num
  nlinarith [h1, h2]

/-- **T_main (conditional).**  If every `m ∈ 𝒫` satisfies
`m(0) + (4π²/3)·∫y²m(y)dy ≥ 2.3382059`, then every `p ∈ 𝒫` whose adjoint has finite variance
satisfies `λ(p) ≥ 0.817658`.  The hypothesis is exactly the statement proved by the
interval-arithmetic dual certificate (stage 2). -/
theorem T_main
    (hκ : ∀ m : ℝ → ℝ, Admissible m →
      (23382059 / 10000000 : ℝ) ≤ m 0 + 4 * π ^ 2 / 3 * secondMoment m) :
    ∀ p : ℝ → ℝ, LaueAdmissible p → (817658 / 1000000 : ℝ) ≤ laue p := fun p hp =>
  numeric_bound.trans (laue_ge_of_kappaBound _ (by norm_num) hκ p hp)

/-- The weaker round form `λ(p) ≥ 0.8176`. -/
theorem T_main_8176
    (hκ : ∀ m : ℝ → ℝ, Admissible m →
      (23382059 / 10000000 : ℝ) ≤ m 0 + 4 * π ^ 2 / 3 * secondMoment m) :
    ∀ p : ℝ → ℝ, LaueAdmissible p → (8176 / 10000 : ℝ) ≤ laue p := fun p hp =>
  le_trans (by norm_num) (T_main hκ p hp)

/-- Laue's functional is non-negative on the Laue class. -/
lemma LaueAdmissible.laue_nonneg {p : ℝ → ℝ} (hp : LaueAdmissible p) : 0 ≤ laue p := by
  rw [hp.admissible.laue_eq_c_mul_c]
  exact mul_nonneg (mul_nonneg (by positivity) hp.admissible.c_nonneg)
    hp.adjoint_admissible.c_nonneg

/-- The set of values of Laue's functional is non-empty (Gaussian) and bounded below. -/
lemma laueSet_nonempty : {l : ℝ | ∃ p, LaueAdmissible p ∧ laue p = l}.Nonempty :=
  ⟨1, gauss, gauss_laueAdmissible, laue_gauss⟩

lemma laueSet_bddBelow : BddBelow {l : ℝ | ∃ p, LaueAdmissible p ∧ laue p = l} :=
  ⟨0, by rintro l ⟨p, hp, rfl⟩; exact hp.laue_nonneg⟩

/-- Laue's constant is at most `1` (Gaussian). -/
theorem laueConstant_le_one : laueConstant ≤ 1 :=
  csInf_le laueSet_bddBelow ⟨gauss, gauss_laueAdmissible, laue_gauss⟩

/-- `Λ ≤ λ(p)` for every `p` in the Laue class. -/
theorem laueConstant_le {p : ℝ → ℝ} (hp : LaueAdmissible p) : laueConstant ≤ laue p :=
  csInf_le laueSet_bddBelow ⟨p, hp, rfl⟩

/-- **T_main for the constant.**  Under the numerical hypothesis `κ ≥ 2.3382059`,
Laue's constant satisfies `Λ ≥ 0.817658`. -/
theorem laueConstant_ge (hκ : KappaBound (23382059 / 10000000)) :
    (817658 / 1000000 : ℝ) ≤ laueConstant :=
  le_csInf laueSet_nonempty (by rintro l ⟨p, hp, rfl⟩; exact T_main hκ p hp)

/-- The decoupling bound for the constants: `Λ ≥ 4π²·(c*)²`. -/
theorem laueConstant_ge_cStar : 4 * π ^ 2 * cStar ^ 2 ≤ laueConstant := by
  have hbdd : BddBelow {l : ℝ | ∃ p, Admissible p ∧ c p = l} :=
    ⟨0, by rintro l ⟨p, hp, rfl⟩; exact hp.c_nonneg⟩
  have hc0 : 0 ≤ cStar :=
    le_csInf ⟨_, gauss, gauss_admissible, rfl⟩ (by rintro l ⟨p, hp, rfl⟩; exact hp.c_nonneg)
  refine le_csInf laueSet_nonempty ?_
  rintro l ⟨p, hp, rfl⟩
  have h1 : cStar ≤ c p := csInf_le hbdd ⟨p, hp.admissible, rfl⟩
  have h2 : cStar ≤ c (adjoint p) := csInf_le hbdd ⟨_, hp.adjoint_admissible, rfl⟩
  have h5 : (0 : ℝ) ≤ 4 * π ^ 2 := by positivity
  rw [hp.admissible.laue_eq_c_mul_c]
  calc 4 * π ^ 2 * cStar ^ 2 = 4 * π ^ 2 * (cStar * cStar) := by ring
    _ ≤ 4 * π ^ 2 * (c p * c (adjoint p)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul h1 h2 hc0 (hc0.trans h1)) h5
    _ = 4 * π ^ 2 * c p * c (adjoint p) := by ring

/-- The hypothesis `KappaBound k` is a genuine constraint: it forces `k³ ≤ 9π/2`
(test it on the Gaussian). -/
theorem KappaBound.cube_le {k : ℝ} (hκ : KappaBound k) : k ^ 3 ≤ 9 * π / 2 := by
  have hπ : 0 < π := Real.pi_pos
  have h := T_scaling k hκ gauss gauss_admissible
  rw [c_gauss, div_le_iff₀ (by positivity)] at h
  have : 1 / (2 * π) * (9 * π ^ 2) = 9 * π / 2 := by field_simp
  linarith

/-- In particular `κ ≥ 2.42` is false: the hypothesis of `T_main` cannot be replaced by an
arbitrarily strong one. -/
theorem not_kappaBound_242 : ¬ KappaBound (242 / 100) := by
  intro h
  have h1 := h.cube_le
  have h2 := Real.pi_lt_d4
  norm_num at h1
  linarith

end Laue

end FileMain

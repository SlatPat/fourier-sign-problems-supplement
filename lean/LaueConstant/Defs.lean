import Mathlib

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

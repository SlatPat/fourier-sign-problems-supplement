import LaueConstant.Main

/-!
# Polynomial × Gaussian densities `q(2πx²)·e^{-πx²}`

`q` is a list of rational coefficients (constant term first) in the variable `z = 2πx²`.
For `dens q x = q(2πx²) e^{-πx²}` this file proves, for **every** list `q`:

* `ft_dens`        : `𝓕 (dens q) = dens (top q)`, where `top` is an explicit list operator
                     (`top (c :: p) = [c] + W (top p)`, `W Q = -4zQ'' + (4z-2)Q' + (1-z)Q`);
* `integral_dens`  : `∫ (2πx²)^j · dens q = mom j q`, an explicit rational number;
* `laueConstant_le_of_cert` : if `q ≥ 0` on `[0,∞)`, `top q = q` and `mom 0 q = 1`, then
                     `dens q` is in the Laue class and `Λ ≤ laue (dens q) = (mom 1 q)²`.

All hypotheses of the last theorem are finite computations with rational numbers
(the positivity through the certificate checker of `LaueConstant/Upper/Positivity.lean`).
-/

open MeasureTheory Real
open scoped FourierTransform

namespace Laue.Upper

/-! ## Coefficient lists -/

/-- evaluation of a coefficient list (constant term first) at a real point, Horner form -/
def ev : List ℚ → ℝ → ℝ
  | [], _ => 0
  | c :: p, x => (c : ℝ) + x * ev p x

/-- coefficientwise sum -/
def add : List ℚ → List ℚ → List ℚ
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => (a + b) :: add p q

/-- multiplication by a constant -/
def smul (a : ℚ) : List ℚ → List ℚ
  | [] => []
  | c :: p => (a * c) :: smul a p

/-- `derivAux k [p₀, p₁, …] = [k p₀, (k+1) p₁, …]` -/
def derivAux : ℕ → List ℚ → List ℚ
  | _, [] => []
  | k, c :: p => ((k : ℚ) * c) :: derivAux (k + 1) p

/-- derivative: `[p₀, p₁, p₂, …] ↦ [p₁, 2p₂, 3p₃, …]` -/
def deriv : List ℚ → List ℚ
  | [] => []
  | _ :: p => derivAux 1 p

/-- the value of the derivative, by the product rule on the Horner form: `(c + x p)' = p + x p'`
(only used to prove `hasDerivAt_ev`). -/
def dv : List ℚ → ℝ → ℝ
  | [], _ => 0
  | _ :: p, x => ev p x + x * dv p x

/-- `S Q = 2Q' - Q`, so that `d/dy [Q(2πy²) e^{-πy²}] = 2πy · (S Q)(2πy²) e^{-πy²}`. -/
def sop (q : List ℚ) : List ℚ := add (smul 2 (deriv q)) (smul (-1) q)

/-- `W Q = -(S Q + z · S (S Q)) = -4zQ'' + (4z-2)Q' + (1-z)Q`: if `𝓕(P(2πx²)g) = Q(2πy²)g` then
`𝓕(2πx² · P(2πx²)g) = (W Q)(2πy²)g`  (here `g = e^{-πx²}`). -/
def wop (q : List ℚ) : List ℚ := smul (-1) (add (sop q) (0 :: sop (sop q)))

/-- the Fourier transform on coefficient lists: `𝓕(q(2πx²)g) = (top q)(2πy²)g`. -/
def top : List ℚ → List ℚ
  | [] => []
  | c :: p => add [c] (wop (top p))

/-- `mom j q = Σ_k q_k (2(j+k)-1)!!  = ∫ (2πx²)^j q(2πx²) e^{-πx²} dx`. -/
def mom : ℕ → List ℚ → ℚ
  | _, [] => 0
  | j, c :: p => c * ((2 * j - 1).doubleFactorial : ℚ) + mom (j + 1) p

@[simp] lemma ev_nil (x : ℝ) : ev [] x = 0 := rfl
@[simp] lemma ev_cons (c : ℚ) (p : List ℚ) (x : ℝ) : ev (c :: p) x = (c : ℝ) + x * ev p x := rfl

lemma ev_add (p q : List ℚ) (x : ℝ) : ev (add p q) x = ev p x + ev q x := by
  induction p generalizing q with
  | nil => simp [add]
  | cons a p ih =>
    cases q with
    | nil => simp [add]
    | cons b q => simp [add, ih]; ring

lemma ev_smul (a : ℚ) (p : List ℚ) (x : ℝ) : ev (smul a p) x = a * ev p x := by
  induction p with
  | nil => simp [smul]
  | cons c p ih => simp [smul, ih]; ring

lemma hasDerivAt_ev_dv (p : List ℚ) (x : ℝ) : HasDerivAt (ev p) (dv p x) x := by
  induction p with
  | nil =>
    have e : ev [] = fun _ : ℝ => (0 : ℝ) := by funext x; rfl
    rw [e]; simpa [dv] using hasDerivAt_const x (0 : ℝ)
  | cons c p ih =>
    have h : HasDerivAt (fun x => (c : ℝ) + x * ev p x) (1 * ev p x + x * dv p x) x :=
      ((hasDerivAt_id x).mul ih).const_add _
    have e : ev (c :: p) = fun x => (c : ℝ) + x * ev p x := by funext x; rfl
    rw [e]; convert h using 1; simp [dv]

lemma ev_derivAux (k : ℕ) (p : List ℚ) (x : ℝ) :
    ev (derivAux k p) x = k * ev p x + x * dv p x := by
  induction p generalizing k with
  | nil => simp [derivAux, dv]
  | cons c p ih => simp [derivAux, dv, ih]; ring

lemma ev_deriv (p : List ℚ) (x : ℝ) : ev (deriv p) x = dv p x := by
  cases p with
  | nil => simp [deriv, dv]
  | cons c p => simp [deriv, dv, ev_derivAux]

lemma hasDerivAt_ev (p : List ℚ) (x : ℝ) : HasDerivAt (ev p) (ev (deriv p) x) x := by
  rw [ev_deriv]; exact hasDerivAt_ev_dv p x

lemma continuous_ev (p : List ℚ) : Continuous (ev p) :=
  continuous_iff_continuousAt.mpr fun x => (hasDerivAt_ev p x).continuousAt

/-! ## The density `q(2πx²) e^{-πx²}` -/

/-- `dens q x = q(2πx²) · e^{-πx²}`. -/
noncomputable def dens (q : List ℚ) (x : ℝ) : ℝ := ev q (2 * π * x ^ 2) * Real.exp (-π * x ^ 2)

lemma dens_nil (x : ℝ) : dens [] x = 0 := by simp [dens]

lemma dens_cons (c : ℚ) (q : List ℚ) (x : ℝ) :
    dens (c :: q) x = c * Real.exp (-π * x ^ 2) + 2 * π * x ^ 2 * dens q x := by
  simp only [dens, ev_cons]; ring

lemma continuous_dens (q : List ℚ) : Continuous (dens q) := by
  unfold dens
  exact ((continuous_ev q).comp (by fun_prop)).mul (by fun_prop)

/-- `d/dy [Q(2πy²) e^{-πy²}] = 2πy · (S Q)(2πy²) e^{-πy²}`. -/
lemma hasDerivAt_dens (q : List ℚ) (y : ℝ) :
    HasDerivAt (dens q) (2 * π * y * dens (sop q) y) y := by
  have h1 : HasDerivAt (fun y : ℝ => 2 * π * y ^ 2) (2 * π * (2 * y)) y := by
    have := ((hasDerivAt_pow 2 y).const_mul (2 * π))
    convert this using 1; simp
  have h2 : HasDerivAt (fun y : ℝ => ev q (2 * π * y ^ 2))
      (ev (deriv q) (2 * π * y ^ 2) * (2 * π * (2 * y))) y :=
    (hasDerivAt_ev q (2 * π * y ^ 2)).comp y h1
  have h3 : HasDerivAt (fun y : ℝ => Real.exp (-π * y ^ 2))
      (Real.exp (-π * y ^ 2) * (-π * (2 * y))) y := by
    have h0 : HasDerivAt (fun y : ℝ => -π * y ^ 2) (-π * (2 * y)) y := by
      have := ((hasDerivAt_pow 2 y).const_mul (-π))
      convert this using 1; simp
    exact h0.exp
  have h := h2.mul h3
  have e : dens q = fun y : ℝ => ev q (2 * π * y ^ 2) * Real.exp (-π * y ^ 2) := by
    funext y; rfl
  rw [e]
  convert h using 1
  simp only [dens, sop, ev_add, ev_smul]
  push_cast; ring

/-- second step: `d/dy [2πy (S Q)(2πy²) e^{-πy²}] = -2π (W Q)(2πy²) e^{-πy²}`. -/
lemma hasDerivAt_mul_dens_sop (q : List ℚ) (y : ℝ) :
    HasDerivAt (fun y : ℝ => 2 * π * y * dens (sop q) y) (-(2 * π) * dens (wop q) y) y := by
  have h0 : HasDerivAt (fun y : ℝ => 2 * π * y) (2 * π * 1) y :=
    (hasDerivAt_id y).const_mul (2 * π)
  have h := h0.mul (hasDerivAt_dens (sop q) y)
  convert h using 1
  simp only [dens, wop, ev_add, ev_smul, ev_cons]
  push_cast; ring

/-! ## Integrability -/

lemma integrable_pow_mul_exp (n : ℕ) :
    Integrable (fun x : ℝ => x ^ n * Real.exp (-π * x ^ 2)) := by
  have h := integrable_rpow_mul_exp_neg_mul_sq Real.pi_pos (s := (n : ℝ))
    (by have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith)
  simpa only [Real.rpow_natCast] using h

lemma integrable_pow_mul_dens (q : List ℚ) (n : ℕ) :
    Integrable (fun x : ℝ => x ^ n * dens q x) := by
  induction q generalizing n with
  | nil => simp [dens_nil]
  | cons c q ih =>
    have h := ((integrable_pow_mul_exp n).const_mul (c : ℝ)).add ((ih (n + 2)).const_mul (2 * π))
    refine h.congr (Filter.Eventually.of_forall fun x => ?_)
    simp only [Pi.add_apply, dens_cons]; ring

lemma integrable_dens (q : List ℚ) : Integrable (dens q) := by
  simpa using integrable_pow_mul_dens q 0

/-! ## Fourier transform -/

lemma fourier_const_mul' (c : ℂ) (f : ℝ → ℂ) (y : ℝ) :
    𝓕 (fun x => c * f x) y = c * 𝓕 f y := by
  simp only [Real.fourier_real_eq_integral_exp_smul, smul_eq_mul]
  rw [← integral_const_mul]; congr 1; ext v; ring

/-- `e^{-πx²}` is its own Fourier transform (function form of `ft_gauss`). -/
lemma ft_exp (y : ℝ) : ft (fun x : ℝ => Real.exp (-π * x ^ 2)) y = (Real.exp (-π * y ^ 2) : ℂ) :=
  ft_gauss y

/-- The step `𝓕(2πx² F) = W(𝓕 F)` on densities. -/
lemma ft_step (q Q : List ℚ) (ih : ∀ y, ft (dens q) y = (dens Q y : ℂ)) (y : ℝ) :
    ft (fun x : ℝ => 2 * π * x ^ 2 * dens q x) y = (dens (wop Q) y : ℂ) := by
  set F : ℝ → ℂ := fun x => (dens q x : ℂ) with hFdef
  set F1 : ℝ → ℂ := fun x => (-2 * π * Complex.I * x) • F x with hF1def
  have hF : Integrable F := (integrable_dens q).ofReal
  have hx1 : Integrable (fun x : ℝ => ((x ^ 1 * dens q x : ℝ) : ℂ)) :=
    (integrable_pow_mul_dens q 1).ofReal
  have hx2 : Integrable (fun x : ℝ => ((x ^ 2 * dens q x : ℝ) : ℂ)) :=
    (integrable_pow_mul_dens q 2).ofReal
  have hxF : Integrable (fun x : ℝ => x • F x) := by
    refine hx1.congr (Filter.Eventually.of_forall fun x => ?_)
    simp only [hFdef, Complex.real_smul]; push_cast; ring
  have hF1 : Integrable F1 := by
    refine (hx1.const_mul (-2 * π * Complex.I)).congr (Filter.Eventually.of_forall fun x => ?_)
    simp only [hF1def, hFdef, smul_eq_mul]; push_cast; ring
  have hxF1 : Integrable (fun x : ℝ => x • F1 x) := by
    refine (hx2.const_mul (-2 * π * Complex.I)).congr (Filter.Eventually.of_forall fun x => ?_)
    simp only [hF1def, hFdef, smul_eq_mul, Complex.real_smul]; push_cast; ring
  -- first derivative
  have hFT : 𝓕 F = fun y : ℝ => (dens Q y : ℂ) := funext ih
  have e1 : ∀ y, 𝓕 F1 y = ((2 * π * y * dens (sop Q) y : ℝ) : ℂ) := by
    intro y
    have h1 := Real.hasDerivAt_fourier hF hxF y
    rw [hFT] at h1
    exact h1.unique (hasDerivAt_dens Q y).ofReal_comp
  have hFT1 : 𝓕 F1 = fun y : ℝ => ((2 * π * y * dens (sop Q) y : ℝ) : ℂ) := funext e1
  -- second derivative
  have h2 := Real.hasDerivAt_fourier hF1 hxF1 y
  rw [hFT1] at h2
  have e2 := h2.unique (hasDerivAt_mul_dens_sop Q y).ofReal_comp
  have e3 : (fun x : ℝ => (-2 * π * Complex.I * x) • F1 x)
      = fun x : ℝ => (-(2 * π) : ℂ) * ((2 * π * x ^ 2 * dens q x : ℝ) : ℂ) := by
    funext x
    simp only [hF1def, hFdef, smul_eq_mul]
    push_cast
    linear_combination (4 * (π : ℂ) ^ 2 * (x : ℂ) ^ 2 * (dens q x : ℂ)) * Complex.I_sq
  rw [e3, fourier_const_mul'] at e2
  have hπ0 : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
  have hπ : (-(2 * π) : ℂ) ≠ 0 := neg_ne_zero.mpr (mul_ne_zero two_ne_zero hπ0)
  have e4 : (((-(2 * π) * dens (wop Q) y : ℝ)) : ℂ) = (-(2 * π) : ℂ) * (dens (wop Q) y : ℂ) := by
    push_cast; ring
  rw [e4] at e2
  exact mul_left_cancel₀ hπ e2

lemma integrable_ft_integrand {f : ℝ → ℝ} (hf : Integrable f) (y : ℝ) :
    Integrable (fun v : ℝ => Complex.exp (↑(-2 * π * v * y) * Complex.I) * (f v : ℂ)) := by
  have hc : Continuous (fun v : ℝ => Complex.exp (↑(-2 * π * v * y) * Complex.I)) := by fun_prop
  have hm : AEStronglyMeasurable
      (fun v : ℝ => Complex.exp (↑(-2 * π * v * y) * Complex.I) * (f v : ℂ)) volume :=
    hc.aestronglyMeasurable.mul hf.ofReal.aestronglyMeasurable
  have hn : ∀ v : ℝ, ‖Complex.exp (↑(-2 * π * v * y) * Complex.I) * (f v : ℂ)‖ = ‖(f v : ℂ)‖ := by
    intro v
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  have h2 : Integrable (fun v : ℝ => (f v : ℂ)) := hf.ofReal
  exact h2.mono hm (Filter.Eventually.of_forall fun v => (hn v).le)

lemma ft_add_of_integrable {f g : ℝ → ℝ} (hf : Integrable f) (hg : Integrable g) (y : ℝ) :
    ft (fun x => f x + g x) y = ft f y + ft g y := by
  rw [ft_eq_integral, ft_eq_integral, ft_eq_integral,
    ← integral_add (integrable_ft_integrand hf y) (integrable_ft_integrand hg y)]
  congr 1; ext v; push_cast; ring

lemma ft_const_mul (c : ℝ) (f : ℝ → ℝ) (y : ℝ) : ft (fun x => c * f x) y = c * ft f y := by
  rw [ft_eq_integral, ft_eq_integral, ← integral_const_mul]
  congr 1; ext v; push_cast; ring

/-- **Fourier transform of `q(2πx²)e^{-πx²}`** for an arbitrary coefficient list `q`. -/
theorem ft_dens (q : List ℚ) : ∀ y, ft (dens q) y = (dens (top q) y : ℂ) := by
  induction q with
  | nil =>
    intro y
    rw [ft_eq_integral]
    simp [dens_nil, top]
  | cons c q ih =>
    intro y
    have e : dens (c :: q) = fun x : ℝ =>
        (c : ℝ) * Real.exp (-π * x ^ 2) + 2 * π * x ^ 2 * dens q x := by
      funext x; exact dens_cons c q x
    have hi1 : Integrable (fun x : ℝ => (c : ℝ) * Real.exp (-π * x ^ 2)) := by
      simpa using (integrable_pow_mul_exp 0).const_mul (c : ℝ)
    have hi2 : Integrable (fun x : ℝ => 2 * π * x ^ 2 * dens q x) := by
      refine ((integrable_pow_mul_dens q 2).const_mul (2 * π)).congr
        (Filter.Eventually.of_forall fun x => ?_)
      simp only; ring
    rw [e, ft_add_of_integrable hi1 hi2, ft_const_mul, ft_exp, ft_step q (top q) ih]
    simp only [top, dens, ev_add, ev_cons, ev_nil]
    push_cast; ring

/-! ## Moments -/

lemma integral_z_pow_mul_exp (j : ℕ) :
    ∫ x : ℝ, (2 * π * x ^ 2) ^ j * Real.exp (-π * x ^ 2) = ((2 * j - 1).doubleFactorial : ℝ) := by
  have h := integral_pow_mul_gauss j
  have hπ : (2 * π) ^ j ≠ 0 := pow_ne_zero _ (by positivity)
  have e : (fun x : ℝ => (2 * π * x ^ 2) ^ j * Real.exp (-π * x ^ 2))
      = fun x : ℝ => (2 * π) ^ j * (x ^ (2 * j) * Real.exp (-π * x ^ 2)) := by
    funext x; rw [mul_pow, ← pow_mul]; ring
  rw [e, integral_const_mul, h]
  field_simp

lemma integrable_z_pow_mul_dens (q : List ℚ) (j : ℕ) :
    Integrable (fun x : ℝ => (2 * π * x ^ 2) ^ j * dens q x) := by
  refine ((integrable_pow_mul_dens q (2 * j)).const_mul ((2 * π) ^ j)).congr
    (Filter.Eventually.of_forall fun x => ?_)
  have e : (2 * π * x ^ 2) ^ j = 2 ^ j * π ^ j * x ^ (2 * j) := by
    rw [mul_pow, mul_pow, ← pow_mul]
  simp only [e, mul_pow]; ring

/-- **Moments of `q(2πx²)e^{-πx²}`**: `∫ (2πx²)^j q(2πx²) e^{-πx²} dx = Σ_k q_k (2(j+k)-1)!!`. -/
theorem integral_dens (q : List ℚ) (j : ℕ) :
    ∫ x : ℝ, (2 * π * x ^ 2) ^ j * dens q x = (mom j q : ℝ) := by
  induction q generalizing j with
  | nil => simp [dens_nil, mom]
  | cons c q ih =>
    have e : (fun x : ℝ => (2 * π * x ^ 2) ^ j * dens (c :: q) x)
        = fun x : ℝ => (c : ℝ) * ((2 * π * x ^ 2) ^ j * Real.exp (-π * x ^ 2))
          + (2 * π * x ^ 2) ^ (j + 1) * dens q x := by
      funext x; rw [dens_cons]; ring
    have hi1 : Integrable (fun x : ℝ => (c : ℝ) * ((2 * π * x ^ 2) ^ j * Real.exp (-π * x ^ 2))) := by
      refine ((integrable_pow_mul_exp (2 * j)).const_mul ((c : ℝ) * (2 * π) ^ j)).congr
        (Filter.Eventually.of_forall fun x => ?_)
      have e : (2 * π * x ^ 2) ^ j = 2 ^ j * π ^ j * x ^ (2 * j) := by
        rw [mul_pow, mul_pow, ← pow_mul]
      simp only [e, mul_pow]; ring
    rw [e, integral_add hi1 (integrable_z_pow_mul_dens q (j + 1)), integral_const_mul,
      integral_z_pow_mul_exp, ih (j + 1)]
    simp [mom]

/-! ## The certificate theorem -/

section Cert

variable {q : List ℚ}

lemma ftRe_dens (hT : top q = q) : ftRe (dens q) = dens q := by
  funext y; simp [ftRe, ft_dens q y, hT]

lemma integral_dens_zero : ∫ x : ℝ, dens q x = (mom 0 q : ℝ) := by
  simpa using integral_dens q 0

lemma secondMoment_dens : secondMoment (dens q) = (mom 1 q : ℝ) / (2 * π) := by
  have h := integral_dens q 1
  have e : (fun x : ℝ => (2 * π * x ^ 2) ^ 1 * dens q x)
      = fun x : ℝ => (2 * π) * (x ^ 2 * dens q x) := by
    funext x; ring
  rw [e, integral_const_mul] at h
  rw [secondMoment, ← h]
  field_simp

/-- A non-negative, Fourier-self-dual, normalised polynomial × Gaussian is in `𝒫`. -/
theorem admissible_dens (hpos : ∀ x : ℝ, 0 ≤ x → 0 ≤ ev q x) (hT : top q = q)
    (hm : mom 0 q = 1) : Admissible (dens q) where
  continuous := continuous_dens q
  nonneg := fun x => mul_nonneg (hpos _ (by positivity)) (Real.exp_pos _).le
  integrable := integrable_dens q
  integral_eq_one := by rw [integral_dens_zero, hm]; simp
  integrable_sq_mul := integrable_pow_mul_dens q 2
  ft_im := fun y => by rw [ft_dens, hT]; exact Complex.ofReal_im _
  ft_nonneg := fun y => by
    rw [ft_dens, hT, Complex.ofReal_re]
    exact mul_nonneg (hpos _ (by positivity)) (Real.exp_pos _).le
  ft_integrable := by
    have : ft (dens q) = fun y => (dens q y : ℂ) := by
      funext y; rw [ft_dens, hT]
    rw [this]
    exact (integrable_dens q).ofReal

/-- ... and in the Laue class. -/
theorem laueAdmissible_dens (hpos : ∀ x : ℝ, 0 ≤ x → 0 ≤ ev q x) (hT : top q = q)
    (hm : mom 0 q = 1) : LaueAdmissible (dens q) :=
  ⟨admissible_dens hpos hT hm, by rw [ftRe_dens hT]; exact integrable_pow_mul_dens q 2⟩

/-- Laue's functional of a self-dual polynomial × Gaussian density is the **rational** number
`(mom 1 q)² = (Σ_k q_k (2k+1)!!)²`. -/
theorem laue_dens (hpos : ∀ x : ℝ, 0 ≤ x → 0 ≤ ev q x) (hT : top q = q)
    (hm : mom 0 q = 1) : laue (dens q) = (mom 1 q : ℝ) ^ 2 := by
  have ha := admissible_dens hpos hT hm
  have h0 : dens q 0 = 1 := by
    rw [← ha.integral_ftRe, ftRe_dens hT]; exact ha.integral_eq_one
  have hπ : π ≠ 0 := Real.pi_pos.ne'
  rw [ha.laue_eq, ftRe_dens hT, secondMoment_dens, h0]
  field_simp
  ring

/-- **Upper-bound certificate for Laue's constant.**  If the coefficient list `q` satisfies
`q ≥ 0` on `[0,∞)`, `top q = q` (Fourier self-duality) and `mom 0 q = 1` (mass one), then
`Λ ≤ (mom 1 q)²`. -/
theorem laueConstant_le_of_cert (hpos : ∀ x : ℝ, 0 ≤ x → 0 ≤ ev q x) (hT : top q = q)
    (hm : mom 0 q = 1) : laueConstant ≤ (mom 1 q : ℝ) ^ 2 := by
  rw [← laue_dens hpos hT hm]
  exact laueConstant_le (laueAdmissible_dens hpos hT hm)

end Cert

end Laue.Upper

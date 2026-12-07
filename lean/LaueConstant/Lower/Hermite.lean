import LaueConstant.Steps
import LaueConstant.Gaussian

/-!
# Hermite functions as eigenfunctions of the Fourier transform (list polynomials)

Polynomials are integer coefficient lists (lowest degree first) with evaluation `ev`.
`hermZ n` is the physicists' Hermite polynomial `H_n` (`H_{n+1} = 2X·H_n - H_n'`), and with
`Phi l x = l(√(2π)·x) · e^{-πx²}` we prove

  `𝓕 (Phi (hermZ n)) = (-i)^n · Phi (hermZ n)`            (`ft_Phi_herm`)

by the ladder `H_{n+1}(√(2π)x) e^{-πx²} = (2πx·ψ_n - ψ_n') / √(2π)`, using only Mathlib's
`Real.hasDerivAt_fourier` (`𝓕(x f)`) and `Real.fourier_deriv` (`𝓕(f')`).
Consequently every integer combination `Z = Σ_k n_k H_{4k+2}` (`mkZ`) gives an anti-self-dual
function: `Re 𝓕(Phi Z) = -Phi Z`  (`asd_mkZ`).
-/

open MeasureTheory Real
open scoped FourierTransform

namespace Laue.Lower

/-! ## list polynomials -/

/-- evaluation of an integer coefficient list (lowest degree first) -/
noncomputable def ev : List ℤ → ℝ → ℝ
  | [], _ => 0
  | a :: l, x => a + x * ev l x

def addL : List ℤ → List ℤ → List ℤ
  | [], q => q
  | a :: p, [] => a :: p
  | a :: p, b :: q => (a + b) :: addL p q

def negL (p : List ℤ) : List ℤ := p.map fun a => -a
def smulL (c : ℤ) (p : List ℤ) : List ℤ := p.map fun a => c * a
def mulX (p : List ℤ) : List ℤ := 0 :: p
def subL (p q : List ℤ) : List ℤ := addL p (negL q)

def derivAux : ℕ → List ℤ → List ℤ
  | _, [] => []
  | k, a :: l => ((k : ℤ) * a) :: derivAux (k + 1) l

/-- formal derivative -/
def derivL : List ℤ → List ℤ
  | [] => []
  | _ :: l => derivAux 1 l

/-- the "Gaussian derivative" `P ↦ P' - X·P`:  `(P·e^{-u²/2})' = (gd P)·e^{-u²/2}` -/
def gd (p : List ℤ) : List ℤ := subL (derivL p) (mulX p)

/-- `P ↦ 2X·P - P' = X·P - gd P` -/
def hermStep (p : List ℤ) : List ℤ := subL (mulX p) (gd p)

/-- physicists' Hermite polynomials -/
def hermZ (n : ℕ) : List ℤ := hermStep^[n] [1]

@[simp] lemma ev_nil (x : ℝ) : ev [] x = 0 := rfl
@[simp] lemma ev_cons (a : ℤ) (l : List ℤ) (x : ℝ) : ev (a :: l) x = a + x * ev l x := rfl

lemma ev_addL (p q : List ℤ) (x : ℝ) : ev (addL p q) x = ev p x + ev q x := by
  induction p generalizing q with
  | nil => simp [addL]
  | cons a p ih =>
    cases q with
    | nil => simp [addL]
    | cons b q => simp [addL, ih]; ring

lemma ev_negL (p : List ℤ) (x : ℝ) : ev (negL p) x = -ev p x := by
  induction p with
  | nil => simp [negL]
  | cons a p ih => simp only [negL, List.map_cons, ev_cons] at ih ⊢; rw [ih]; push_cast; ring

lemma ev_smulL (c : ℤ) (p : List ℤ) (x : ℝ) : ev (smulL c p) x = c * ev p x := by
  induction p with
  | nil => simp [smulL]
  | cons a p ih => simp only [smulL, List.map_cons, ev_cons] at ih ⊢; rw [ih]; push_cast; ring

lemma ev_mulX (p : List ℤ) (x : ℝ) : ev (mulX p) x = x * ev p x := by simp [mulX]

lemma ev_subL (p q : List ℤ) (x : ℝ) : ev (subL p q) x = ev p x - ev q x := by
  rw [subL, ev_addL, ev_negL]; ring

lemma ev_derivAux (k : ℕ) (l : List ℤ) (x : ℝ) :
    ev (derivAux k l) x = k * ev l x + x * ev (derivL l) x := by
  induction l generalizing k with
  | nil => simp [derivAux, derivL]
  | cons b l ih =>
    simp only [derivAux, derivL, ev_cons]
    rw [ih (k + 1), ih 1]; push_cast; ring

lemma hasDerivAt_ev (l : List ℤ) (x : ℝ) : HasDerivAt (ev l) (ev (derivL l) x) x := by
  induction l with
  | nil =>
    show HasDerivAt (fun _ : ℝ => (0 : ℝ)) 0 x
    exact hasDerivAt_const x (0 : ℝ)
  | cons a l ih =>
    have h : HasDerivAt (fun x : ℝ => (a : ℝ) + x * ev l x) (1 * ev l x + x * ev (derivL l) x) x :=
      ((hasDerivAt_id' x).mul ih).const_add (a : ℝ)
    have e : ev (derivL (a :: l)) x = 1 * ev l x + x * ev (derivL l) x := by
      show ev (derivAux 1 l) x = _
      rw [ev_derivAux]; push_cast; ring
    rw [e]; exact h

lemma continuous_ev (l : List ℤ) : Continuous (ev l) :=
  continuous_iff_continuousAt.mpr fun x => (hasDerivAt_ev l x).continuousAt

lemma ev_gd (l : List ℤ) (x : ℝ) : ev (gd l) x = ev (derivL l) x - x * ev l x := by
  rw [gd, ev_subL, ev_mulX]

lemma ev_hermStep (l : List ℤ) (x : ℝ) : ev (hermStep l) x = x * ev l x - ev (gd l) x := by
  rw [hermStep, ev_subL, ev_mulX]

/-! ## `Phi l x = l(√(2π) x) e^{-πx²}` -/

/-- `√(2π)` -/
noncomputable def s2p : ℝ := Real.sqrt (2 * π)

lemma s2p_pos : 0 < s2p := Real.sqrt_pos.mpr (by positivity)
lemma s2p_sq : s2p ^ 2 = 2 * π := Real.sq_sqrt (by positivity)

/-- `Phi l x = l(√(2π)·x) · e^{-πx²}` -/
noncomputable def Phi (l : List ℤ) (x : ℝ) : ℝ := ev l (s2p * x) * Real.exp (-π * x ^ 2)

lemma Phi_mulX (l : List ℤ) (x : ℝ) : Phi (mulX l) x = s2p * x * Phi l x := by
  simp only [Phi, ev_mulX]; ring

lemma Phi_addL (p q : List ℤ) (x : ℝ) : Phi (addL p q) x = Phi p x + Phi q x := by
  simp only [Phi, ev_addL]; ring

lemma Phi_smulL (c : ℤ) (p : List ℤ) (x : ℝ) : Phi (smulL c p) x = c * Phi p x := by
  simp only [Phi, ev_smulL]; ring

lemma Phi_hermStep (l : List ℤ) (x : ℝ) : Phi (hermStep l) x = Phi (mulX l) x - Phi (gd l) x := by
  simp only [Phi, ev_hermStep, ev_mulX]; ring

lemma hasDerivAt_Phi (l : List ℤ) (x : ℝ) : HasDerivAt (Phi l) (s2p * Phi (gd l) x) x := by
  have h1 : HasDerivAt (fun x : ℝ => ev l (s2p * x)) (ev (derivL l) (s2p * x) * s2p) x := by
    have := (hasDerivAt_ev l (s2p * x)).comp x ((hasDerivAt_id' x).const_mul s2p)
    simpa [Function.comp_def] using this
  have h2 : HasDerivAt (fun x : ℝ => Real.exp (-π * x ^ 2))
      (Real.exp (-π * x ^ 2) * (-π * (2 * x))) x := by
    have := (((hasDerivAt_id' x).pow 2).const_mul (-π)).exp
    simpa using this
  have h := h1.mul h2
  have e : s2p * Phi (gd l) x = ev (derivL l) (s2p * x) * s2p * Real.exp (-π * x ^ 2)
      + ev l (s2p * x) * (Real.exp (-π * x ^ 2) * (-π * (2 * x))) := by
    simp only [Phi, ev_gd]
    have := s2p_sq
    linear_combination (-(x * ev l (s2p * x) * Real.exp (-π * x ^ 2))) * this
  rw [e]; exact h

lemma continuous_Phi (l : List ℤ) : Continuous (Phi l) :=
  continuous_iff_continuousAt.mpr fun x => (hasDerivAt_Phi l x).continuousAt

lemma integrable_pow_mul_exp (k : ℕ) : Integrable (fun x : ℝ => x ^ k * Real.exp (-π * x ^ 2)) := by
  have := integrable_rpow_mul_exp_neg_mul_sq Real.pi_pos (s := (k : ℝ))
    (by have : (0 : ℝ) ≤ k := Nat.cast_nonneg k; linarith)
  simpa only [Real.rpow_natCast] using this

lemma integrable_pow_mul_Phi (l : List ℤ) (k : ℕ) : Integrable (fun x : ℝ => x ^ k * Phi l x) := by
  induction l generalizing k with
  | nil => simp [Phi]
  | cons a l ih =>
    have h := ((integrable_pow_mul_exp k).const_mul (a : ℝ)).add ((ih (k + 1)).const_mul s2p)
    refine h.congr (Filter.Eventually.of_forall fun x => ?_)
    simp only [Phi, ev_cons, Pi.add_apply]; ring

lemma integrable_Phi (l : List ℤ) : Integrable (Phi l) := by
  simpa using integrable_pow_mul_Phi l 0

end Laue.Lower

namespace Laue

open Lower Complex

lemma integrable_exp_mul {q : ℝ → ℝ} (hq : Integrable q) (y : ℝ) : Integrable
    (fun v : ℝ => Complex.exp (↑(-2 * π * v * y) * Complex.I) * (q v : ℂ)) := by
  refine hq.ofReal.bdd_mul (c := 1) (by fun_prop) (Filter.Eventually.of_forall fun v => ?_)
  rw [Complex.norm_exp_ofReal_mul_I]

lemma ft_sub {f g : ℝ → ℝ} (hf : Integrable f) (hg : Integrable g) (y : ℝ) :
    ft (fun x => f x - g x) y = ft f y - ft g y := by
  rw [ft_eq_integral, ft_eq_integral, ft_eq_integral,
    ← integral_sub (integrable_exp_mul hf y) (integrable_exp_mul hg y)]
  congr 1; ext v; push_cast; ring

lemma fourier_const_mul' (c : ℂ) (f : ℝ → ℂ) (y : ℝ) :
    𝓕 (fun x => c * f x) y = c * 𝓕 f y := by
  simp only [Real.fourier_real_eq_integral_exp_smul, smul_eq_mul]
  rw [← integral_const_mul]; congr 1; ext v; ring

end Laue

namespace Laue.Lower

open Complex

lemma s2p_sq_c : (s2p : ℂ) ^ 2 = 2 * π := by exact_mod_cast s2p_sq
lemma s2p_ne_c : (s2p : ℂ) ≠ 0 := by exact_mod_cast s2p_pos.ne'

/-- `𝓕(x·ψ)` for `ψ = Phi l` an eigenfunction. -/
lemma ft_Phi_mulX {l : List ℤ} {c : ℂ} (h : ∀ y, ft (Phi l) y = c * (Phi l y : ℂ)) (y : ℝ) :
    ft (Phi (mulX l)) y = I * c * (Phi (gd l) y : ℂ) := by
  have hs : (s2p : ℂ) ≠ 0 := s2p_ne_c
  have hF : Integrable (fun x : ℝ => (Phi l x : ℂ)) := (integrable_Phi l).ofReal
  have hxF : Integrable (fun x : ℝ => x • (Phi l x : ℂ)) := by
    have := (integrable_pow_mul_Phi l 1).ofReal (𝕜 := ℂ)
    refine this.congr (Filter.Eventually.of_forall fun x => ?_)
    simp
  have h1 := Real.hasDerivAt_fourier hF hxF y
  have e0 : 𝓕 (fun x : ℝ => (Phi l x : ℂ)) = fun y : ℝ => c * (Phi l y : ℂ) := funext h
  rw [e0] at h1
  have hd : HasDerivAt (fun y : ℝ => c * (Phi l y : ℂ)) (c * ((s2p * Phi (gd l) y : ℝ) : ℂ)) y :=
    ((hasDerivAt_Phi l y).ofReal_comp).const_mul c
  have h2 := h1.unique hd
  have e1 : (fun x : ℝ => (-2 * π * I * x) • (Phi l x : ℂ))
      = fun x : ℝ => (-2 * π * I / s2p) * (Phi (mulX l) x : ℂ) := by
    funext x
    rw [Phi_mulX, smul_eq_mul]; push_cast
    field_simp
  rw [e1, fourier_const_mul'] at h2
  have h3 : 𝓕 (fun x : ℝ => (Phi (mulX l) x : ℂ)) y = ft (Phi (mulX l)) y := rfl
  rw [h3] at h2
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
  have hI : (-2 * π * I : ℂ) ≠ 0 := by simp [hπ]
  have h4 : ft (Phi (mulX l)) y * (-2 * π * I)
      = c * ((s2p * Phi (gd l) y : ℝ) : ℂ) * s2p := by
    rw [← h2]; field_simp
  have h5 : ft (Phi (mulX l)) y * (-2 * π * I) = I * c * (Phi (gd l) y : ℂ) * (-2 * π * I) := by
    rw [h4]; push_cast
    linear_combination (c * (Phi (gd l) y : ℂ)) * s2p_sq_c
      + (2 * π * c * (Phi (gd l) y : ℂ)) * I_sq
  exact mul_right_cancel₀ hI h5

/-- `𝓕(ψ')` for `ψ = Phi l` an eigenfunction. -/
lemma ft_Phi_gd {l : List ℤ} {c : ℂ} (h : ∀ y, ft (Phi l) y = c * (Phi l y : ℂ)) (y : ℝ) :
    ft (Phi (gd l)) y = I * c * (Phi (mulX l) y : ℂ) := by
  have hF : Integrable (fun x : ℝ => (Phi l x : ℂ)) := (integrable_Phi l).ofReal
  have hd : ∀ x : ℝ, HasDerivAt (fun x : ℝ => (Phi l x : ℂ)) ((s2p * Phi (gd l) x : ℝ) : ℂ) x :=
    fun x => (hasDerivAt_Phi l x).ofReal_comp
  have hderiv : deriv (fun x : ℝ => (Phi l x : ℂ)) = fun x : ℝ => (s2p : ℂ) * (Phi (gd l) x : ℂ) := by
    funext x; rw [(hd x).deriv]; push_cast; ring
  have hF' : Integrable (deriv (fun x : ℝ => (Phi l x : ℂ))) := by
    rw [hderiv]; exact ((integrable_Phi (gd l)).ofReal).const_mul _
  have h1 := Real.fourier_deriv hF (fun x => (hd x).differentiableAt) hF'
  have h2 := congrFun h1 y
  rw [hderiv, fourier_const_mul'] at h2
  have h3 : 𝓕 (fun x : ℝ => (Phi (gd l) x : ℂ)) y = ft (Phi (gd l)) y := rfl
  have h4 : 𝓕 (fun x : ℝ => (Phi l x : ℂ)) y = ft (Phi l) y := rfl
  rw [h3, h4, h, smul_eq_mul] at h2
  have h5 : (s2p : ℂ) * ft (Phi (gd l)) y = s2p * (I * c * (Phi (mulX l) y : ℂ)) := by
    rw [h2, Phi_mulX]; push_cast
    linear_combination (-(I * y * c * (Phi l y : ℂ))) * s2p_sq_c
  exact mul_left_cancel₀ s2p_ne_c h5

/-- The ladder step: if `Phi l` is an eigenfunction with eigenvalue `c`, then `Phi (hermStep l)`
is an eigenfunction with eigenvalue `-i·c`. -/
lemma ft_Phi_hermStep {l : List ℤ} {c : ℂ} (h : ∀ y, ft (Phi l) y = c * (Phi l y : ℂ)) (y : ℝ) :
    ft (Phi (hermStep l)) y = -I * c * (Phi (hermStep l) y : ℂ) := by
  have e : Phi (hermStep l) = fun x => Phi (mulX l) x - Phi (gd l) x := funext (Phi_hermStep l)
  rw [e, ft_sub (integrable_Phi _) (integrable_Phi _), ft_Phi_mulX h, ft_Phi_gd h]
  push_cast; ring

/-- **Hermite functions are eigenfunctions of the Fourier transform**:
`𝓕(H_n(√(2π)x) e^{-πx²}) = (-i)^n H_n(√(2π)y) e^{-πy²}`. -/
theorem ft_Phi_herm (n : ℕ) (y : ℝ) :
    ft (Phi (hermZ n)) y = (-I) ^ n * (Phi (hermZ n) y : ℂ) := by
  induction n generalizing y with
  | zero =>
    have e : Phi (hermZ 0) = gauss := by
      funext x; simp [Phi, hermZ, gauss]
    rw [e, ft_gauss]; simp
  | succ n ih =>
    have e : hermZ (n + 1) = hermStep (hermZ n) := by
      simp only [hermZ, Function.iterate_succ_apply']
    rw [e, ft_Phi_hermStep ih, pow_succ]; ring

/-! ## anti-self-dual combinations -/

/-- `Re 𝓕(Phi l) = -Phi l` -/
def ASD (l : List ℤ) : Prop := ∀ y, ftRe (Phi l) y = -Phi l y

lemma asd_herm (k : ℕ) : ASD (hermZ (4 * k + 2)) := by
  intro y
  have h := ft_Phi_herm (4 * k + 2) y
  have e : (-I) ^ (4 * k + 2) = -1 := by
    rw [pow_add, pow_mul]
    have h4 : (-I) ^ 4 = 1 := by
      have : (-I) ^ 4 = (I ^ 2) ^ 2 := by ring
      rw [this, I_sq]; norm_num
    have h2 : (-I) ^ 2 = -1 := by
      have : (-I) ^ 2 = I ^ 2 := by ring
      rw [this, I_sq]
    rw [h4, one_pow, h2, one_mul]
  rw [e] at h
  simp only [ftRe, h]
  simp

lemma asd_nil : ASD [] := by
  intro y
  have e : Phi [] = fun _ => (0 : ℝ) := by funext x; simp [Phi]
  rw [e, ftRe_eq_integral_cos (q := fun _ => (0 : ℝ)) (integrable_zero _ _ _)]
  simp

lemma asd_add {p q : List ℤ} (hp : ASD p) (hq : ASD q) : ASD (addL p q) := by
  intro y
  have e : Phi (addL p q) = fun x => Phi p x + Phi q x := funext (Phi_addL p q)
  rw [e, ftRe_add (integrable_Phi p) (integrable_Phi q), hp y, hq y]; ring

lemma asd_smul (c : ℤ) {p : List ℤ} (hp : ASD p) : ASD (smulL c p) := by
  intro y
  have e : Phi (smulL c p) = fun x => (c : ℝ) * Phi p x := funext (Phi_smulL c p)
  rw [e, ftRe_const_mul (integrable_Phi p), hp y]; ring

/-- `Σ_k n_k · H_{4k+2}` from the list `ns = [n_0, n_1, …]`, started at `H = H_{4·k₀+2}` -/
def mkZaux : List ℤ → List ℤ → List ℤ
  | _, [] => []
  | H, n :: ns => addL (smulL n H) (mkZaux (hermStep^[4] H) ns)

/-- `mkZ [n_0, …, n_N] = Σ_k n_k · H_{4k+2}` -/
def mkZ (ns : List ℤ) : List ℤ := mkZaux (hermZ 2) ns

lemma asd_mkZaux (ns : List ℤ) (k : ℕ) : ASD (mkZaux (hermZ (4 * k + 2)) ns) := by
  induction ns generalizing k with
  | nil => exact asd_nil
  | cons n ns ih =>
    have e : hermStep^[4] (hermZ (4 * k + 2)) = hermZ (4 * (k + 1) + 2) := by
      simp only [hermZ, ← Function.iterate_add_apply]
      congr 1; omega
    simp only [mkZaux]
    rw [e]
    exact asd_add (asd_smul n (asd_herm k)) (ih (k + 1))

/-- **Anti-self-duality of the certificate's Hermite part.** -/
theorem asd_mkZ (ns : List ℤ) : ASD (mkZ ns) := asd_mkZaux ns 0

end Laue.Lower

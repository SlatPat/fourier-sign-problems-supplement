import Mathlib

/-!
Experiment for the certificate plan (upper certificate, step U3): a reflective, kernel-checkable
certificate that a polynomial with rational coefficients is positive on `[0, ∞)`.

Certificate: breakpoints `0 = t₀ < t₁ < … < t_N`.  On `[t_i, t_{i+1}]` the Taylor shift
`R(t_i + s)` has a positive Horner-form lower bound for `0 ≤ s ≤ t_{i+1} - t_i`;
the last shift `R(t_N + s)` has non-negative coefficients and positive constant term.
Soundness (`check_sound`) is proved below; a certificate is then checked by `decide +kernel`.
-/

namespace PolyPos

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

/-- Taylor shift: the coefficient list of `s ↦ p(a + s)` -/
def shift (a : ℚ) : List ℚ → List ℚ
  | [] => []
  | c :: p => add (add [c] (smul a (shift a p))) (0 :: shift a p)

/-- Horner-form lower bound of `p` on `[0, h]` -/
def lb (h : ℚ) : List ℚ → ℚ
  | [] => 0
  | c :: p => c + min 0 (h * lb h p)

/-- all coefficients non-negative -/
def nonneg : List ℚ → Bool
  | [] => true
  | c :: p => decide (0 ≤ c) && nonneg p

/-- tail condition: constant term positive, the other coefficients non-negative -/
def tailOK : List ℚ → Bool
  | [] => false
  | c :: p => decide (0 < c) && nonneg p

/-- the certificate checker: left endpoint `t`, list of step lengths -/
def check (R : List ℚ) : ℚ → List ℚ → Bool
  | t, [] => tailOK (shift t R)
  | t, h :: hs => decide (0 < h) && decide (0 < lb h (shift t R)) && check R (t + h) hs

lemma ev_add (p q : List ℚ) (x : ℝ) : ev (add p q) x = ev p x + ev q x := by
  induction p generalizing q with
  | nil => simp [add, ev]
  | cons a p ih =>
    cases q with
    | nil => simp [add, ev]
    | cons b q => simp [add, ev, ih]; ring

lemma ev_smul (a : ℚ) (p : List ℚ) (x : ℝ) : ev (smul a p) x = a * ev p x := by
  induction p with
  | nil => simp [smul, ev]
  | cons c p ih => simp [smul, ev, ih]; ring

lemma ev_shift (a : ℚ) (p : List ℚ) (s : ℝ) : ev (shift a p) s = ev p (a + s) := by
  induction p with
  | nil => simp [shift, ev]
  | cons c p ih => simp [shift, ev, ev_add, ev_smul, ih]; ring

lemma lb_le (h : ℚ) (p : List ℚ) {s : ℝ} (hs0 : 0 ≤ s) (hsh : s ≤ h) : (lb h p : ℝ) ≤ ev p s := by
  induction p with
  | nil => simp [lb, ev]
  | cons c p ih =>
    simp only [lb, ev, Rat.cast_add, Rat.cast_min, Rat.cast_zero, Rat.cast_mul]
    have hh : (0 : ℝ) ≤ h := hs0.trans hsh
    have : min 0 ((h : ℝ) * (lb h p : ℝ)) ≤ s * ev p s := by
      rcases le_or_gt 0 (lb h p : ℝ) with hl | hl
      · exact (min_le_left _ _).trans (mul_nonneg hs0 (hl.trans ih))
      · refine (min_le_right _ _).trans ?_
        calc (h : ℝ) * (lb h p : ℝ) ≤ s * (lb h p : ℝ) := mul_le_mul_of_nonpos_right hsh hl.le
          _ ≤ s * ev p s := mul_le_mul_of_nonneg_left ih hs0
    linarith

lemma ev_nonneg {p : List ℚ} (hp : nonneg p = true) {s : ℝ} (hs : 0 ≤ s) : 0 ≤ ev p s := by
  induction p with
  | nil => simp [ev]
  | cons c p ih =>
    simp only [nonneg, Bool.and_eq_true, decide_eq_true_eq] at hp
    have hc : (0 : ℝ) ≤ c := by exact_mod_cast hp.1
    have := mul_nonneg hs (ih hp.2)
    simp only [ev]; linarith

lemma ev_pos_of_tailOK {p : List ℚ} (hp : tailOK p = true) {s : ℝ} (hs : 0 ≤ s) : 0 < ev p s := by
  cases p with
  | nil => simp [tailOK] at hp
  | cons c p =>
    simp only [tailOK, Bool.and_eq_true, decide_eq_true_eq] at hp
    have hc : (0 : ℝ) < c := by exact_mod_cast hp.1
    have := mul_nonneg hs (ev_nonneg hp.2 hs)
    simp only [ev]; linarith

/-- **Soundness of the certificate.** -/
theorem check_sound (R : List ℚ) (hs : List ℚ) (t : ℚ) (h : check R t hs = true) :
    ∀ x : ℝ, (t : ℝ) ≤ x → 0 < ev R x := by
  induction hs generalizing t with
  | nil =>
    intro x hx
    have := ev_pos_of_tailOK (p := shift t R) h (s := x - t) (by linarith)
    rw [ev_shift] at this
    simpa using this
  | cons h₀ hs ih =>
    simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hpos, hlb⟩, hrest⟩ := h
    intro x hx
    rcases le_or_gt x ((t : ℝ) + h₀) with hxle | hxgt
    · have := lb_le h₀ (shift t R) (s := x - t) (by linarith) (by linarith)
      rw [ev_shift] at this
      have hl : (0 : ℝ) < lb h₀ (shift t R) := by exact_mod_cast hlb
      have e : (t : ℝ) + (x - t) = x := by ring
      rw [e] at this
      linarith
    · exact ih (t + h₀) hrest x (by push_cast; linarith)

end PolyPos

#print axioms PolyPos.check_sound

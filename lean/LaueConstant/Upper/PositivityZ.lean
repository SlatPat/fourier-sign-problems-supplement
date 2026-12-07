import LaueConstant.Upper.PolyGauss

/-!
# Integer positivity certificates (for the large certificates)

The polynomial is given by an **integer** coefficient list `P` in a scaled variable
`w = s·z` (`s = 2^E`), so that all breakpoints are integers and the whole positivity check runs in
`ℤ` (kernel `Nat` arithmetic is GMP-accelerated).

Certificate: a list of integer step lengths `h₀, h₁, …`.  The checker keeps the Taylor shift
`P(a + ·)` at the current left endpoint and, for each step `[0, h]`, accepts if either

* `lin`  : the Horner-form lower bound of the shifted polynomial on `[0,h]` is positive, or
* `quad` : writing the shifted polynomial as `c₀ + c₁ s + s² r(s)` and `m ≤ r` on `[0,h]`
           (Horner-form bound), the quadratic `c₀ + c₁ s + m s²` is positive on `[0,h]` because
           (B) `m > 0` and `c₁² < 4 c₀ m`, or (C) `m ≥ 0`, `c₁ + 2mh ≤ 0`, `c₀ + c₁h + mh² > 0`.

The quadratic test is what makes near-double zeros (minimum `≈ 10⁻²⁵` here) cheap to cross.
After the last step all shifted coefficients must be `≥ 0` with positive constant term.
-/

namespace Laue.Upper

/-- evaluation of an integer coefficient list (constant term first) -/
def evZ : List ℤ → ℝ → ℝ
  | [], _ => 0
  | c :: p, x => (c : ℝ) + x * evZ p x

@[simp] lemma evZ_nil (x : ℝ) : evZ [] x = 0 := rfl
@[simp] lemma evZ_cons (c : ℤ) (p : List ℤ) (x : ℝ) : evZ (c :: p) x = (c : ℝ) + x * evZ p x := rfl

/-- inner loop of the Taylor shift: from `prev` and `S = [S₀, S₁, …]` produce
`[prev + a S₀, S₀ + a S₁, …, S_last]`, the coefficients of `prev + (a + s)·S(s)`. -/
def shiftGo (a prev : ℤ) : List ℤ → List ℤ
  | [] => [prev]
  | x :: S => (prev + a * x) :: shiftGo a x S

/-- Taylor shift: the coefficient list of `s ↦ p(a + s)` -/
def shiftZ (a : ℤ) : List ℤ → List ℤ
  | [] => []
  | c :: p => shiftGo a c (shiftZ a p)

/-- Horner-form lower bound of `p` on `[0, h]` -/
def lbZ (h : ℤ) : List ℤ → ℤ
  | [] => 0
  | c :: p => c + min 0 (h * lbZ h p)

/-- positivity test for `c₀ + c₁ s + m s²` on `[0, h]` -/
def quadTest (h c0 c1 m : ℤ) : Bool :=
  decide (0 < c0) &&
    ((decide (0 < m) && decide (c1 * c1 < 4 * c0 * m)) ||
     (decide (0 ≤ m) && decide (c1 + 2 * m * h ≤ 0) && decide (0 < c0 + c1 * h + m * h * h)))

/-- the quadratic step test -/
def quadOK (h : ℤ) : List ℤ → Bool
  | c0 :: c1 :: r => quadTest h c0 c1 (lbZ h r)
  | _ => false

/-- a step `[0,h]` is accepted by the linear or by the quadratic test -/
def stepOK (h : ℤ) (P : List ℤ) : Bool := decide (0 < lbZ h P) || quadOK h P

def nonnegZ : List ℤ → Bool
  | [] => true
  | c :: p => decide (0 ≤ c) && nonnegZ p

def tailOKZ : List ℤ → Bool
  | [] => false
  | c :: p => decide (0 < c) && nonnegZ p

/-- segment check: `P` is the polynomial shifted to the left endpoint -/
def segZ : List ℤ → List ℤ → Bool
  | _, [] => true
  | P, h :: hs => decide (0 < h) && stepOK h P && segZ (shiftZ h P) hs

/-- full check: segment check followed by the tail condition -/
def checkZ : List ℤ → List ℤ → Bool
  | P, [] => tailOKZ P
  | P, h :: hs => decide (0 < h) && stepOK h P && checkZ (shiftZ h P) hs

lemma evZ_shiftGo (a prev : ℤ) (S : List ℤ) (s : ℝ) :
    evZ (shiftGo a prev S) s = prev + (a + s) * evZ S s := by
  induction S generalizing prev with
  | nil => simp [shiftGo]
  | cons x S ih => simp [shiftGo, ih]; ring

lemma evZ_shiftZ (a : ℤ) (p : List ℤ) (s : ℝ) : evZ (shiftZ a p) s = evZ p (a + s) := by
  induction p with
  | nil => simp [shiftZ]
  | cons c p ih => simp [shiftZ, evZ_shiftGo, ih]

lemma lbZ_le (h : ℤ) (p : List ℤ) {s : ℝ} (hs0 : 0 ≤ s) (hsh : s ≤ h) :
    (lbZ h p : ℝ) ≤ evZ p s := by
  induction p with
  | nil => simp [lbZ]
  | cons c p ih =>
    simp only [lbZ, evZ_cons, Int.cast_add, Int.cast_min, Int.cast_zero, Int.cast_mul]
    have hh : (0 : ℝ) ≤ h := hs0.trans hsh
    have : min 0 ((h : ℝ) * (lbZ h p : ℝ)) ≤ s * evZ p s := by
      rcases le_or_gt 0 (lbZ h p : ℝ) with hl | hl
      · exact (min_le_left _ _).trans (mul_nonneg hs0 (hl.trans ih))
      · refine (min_le_right _ _).trans ?_
        calc (h : ℝ) * (lbZ h p : ℝ) ≤ s * (lbZ h p : ℝ) := mul_le_mul_of_nonpos_right hsh hl.le
          _ ≤ s * evZ p s := mul_le_mul_of_nonneg_left ih hs0
    linarith

/-- the real-number content of `quadTest` -/
lemma quad_pos {h c0 c1 m : ℤ} (ht : quadTest h c0 c1 m = true) {s : ℝ}
    (hsh : s ≤ h) : (0 : ℝ) < c0 + c1 * s + m * s ^ 2 := by
  simp only [quadTest, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at ht
  obtain ⟨hc0, hB | hC⟩ := ht
  · obtain ⟨hm, hd⟩ := hB
    have hm' : (0 : ℝ) < m := by exact_mod_cast hm
    have hd' : (c1 : ℝ) * c1 < 4 * c0 * m := by exact_mod_cast hd
    have key : (0 : ℝ) < 4 * m * (c0 + c1 * s + m * s ^ 2) := by
      nlinarith [sq_nonneg (2 * (m : ℝ) * s + c1)]
    exact (mul_pos_iff_of_pos_left (by positivity : (0 : ℝ) < 4 * m)).mp key
  · obtain ⟨⟨hm, hd⟩, hv⟩ := hC
    have hm' : (0 : ℝ) ≤ m := by exact_mod_cast hm
    have hd' : (c1 : ℝ) + 2 * m * h ≤ 0 := by exact_mod_cast hd
    have hv' : (0 : ℝ) < c0 + c1 * h + m * h * h := by exact_mod_cast hv
    have h1 : (m : ℝ) * (s + h) ≤ 2 * m * h := by nlinarith
    have h2 : 0 ≤ ((h : ℝ) - s) * (-(c1 : ℝ) - m * (s + h)) :=
      mul_nonneg (by linarith) (by linarith)
    nlinarith

lemma stepOK_pos {h : ℤ} {P : List ℤ} (ht : stepOK h P = true) {s : ℝ} (hs0 : 0 ≤ s)
    (hsh : s ≤ h) : 0 < evZ P s := by
  simp only [stepOK, Bool.or_eq_true, decide_eq_true_eq] at ht
  rcases ht with hl | hq
  · have h1 : (0 : ℝ) < lbZ h P := by exact_mod_cast hl
    exact h1.trans_le (lbZ_le h P hs0 hsh)
  · match P, hq with
    | c0 :: c1 :: r, hq =>
      simp only [quadOK] at hq
      have h1 := quad_pos hq hsh
      have h2 := lbZ_le h r hs0 hsh
      have h3 : (lbZ h r : ℝ) * s ^ 2 ≤ evZ r s * s ^ 2 :=
        mul_le_mul_of_nonneg_right h2 (sq_nonneg s)
      simp only [evZ_cons]
      nlinarith

lemma evZ_nonneg {p : List ℤ} (hp : nonnegZ p = true) {s : ℝ} (hs : 0 ≤ s) : 0 ≤ evZ p s := by
  induction p with
  | nil => simp
  | cons c p ih =>
    simp only [nonnegZ, Bool.and_eq_true, decide_eq_true_eq] at hp
    have hc : (0 : ℝ) ≤ c := by exact_mod_cast hp.1
    have := mul_nonneg hs (ih hp.2)
    simp only [evZ_cons]; linarith

lemma evZ_pos_of_tailOKZ {p : List ℤ} (hp : tailOKZ p = true) {s : ℝ} (hs : 0 ≤ s) :
    0 < evZ p s := by
  cases p with
  | nil => simp [tailOKZ] at hp
  | cons c p =>
    simp only [tailOKZ, Bool.and_eq_true, decide_eq_true_eq] at hp
    have hc : (0 : ℝ) < c := by exact_mod_cast hp.1
    have := mul_nonneg hs (evZ_nonneg hp.2 hs)
    simp only [evZ_cons]; linarith

/-- soundness of the segment check (half-open segment `[0, Σ hᵢ)`) -/
theorem segZ_sound (hs : List ℤ) (P : List ℤ) (h : segZ P hs = true) :
    ∀ s : ℝ, 0 ≤ s → s < ((hs.sum : ℤ) : ℝ) → 0 < evZ P s := by
  induction hs generalizing P with
  | nil => intro s hs0 hs1; simp at hs1; linarith
  | cons h₀ hs ih =>
    simp only [segZ, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨_, hstep⟩, hrest⟩ := h
    intro s hs0 hs1
    rcases le_or_gt s (h₀ : ℝ) with hle | hgt
    · exact stepOK_pos hstep hs0 hle
    · have := ih (shiftZ h₀ P) hrest (s - h₀) (by linarith)
        (by simp only [List.sum_cons, Int.cast_add] at hs1; linarith)
      rw [evZ_shiftZ] at this
      have e : (h₀ : ℝ) + (s - h₀) = s := by ring
      rwa [e] at this

/-- soundness of the full check -/
theorem checkZ_sound (hs : List ℤ) (P : List ℤ) (h : checkZ P hs = true) :
    ∀ s : ℝ, 0 ≤ s → 0 < evZ P s := by
  induction hs generalizing P with
  | nil => intro s hs0; exact evZ_pos_of_tailOKZ h hs0
  | cons h₀ hs ih =>
    simp only [checkZ, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨_, hstep⟩, hrest⟩ := h
    intro s hs0
    rcases le_or_gt s (h₀ : ℝ) with hle | hgt
    · exact stepOK_pos hstep hs0 hle
    · have := ih (shiftZ h₀ P) hrest (s - h₀) (by linarith)
      rw [evZ_shiftZ] at this
      have e : (h₀ : ℝ) + (s - h₀) = s := by ring
      rwa [e] at this

/-! ### Chunked certificates: segments starting at an explicit integer point `a` -/

theorem seg_at (P : List ℤ) (a b : ℤ) (hs : List ℤ) (h : segZ (shiftZ a P) hs = true)
    (hb : a + hs.sum = b) : ∀ x : ℝ, (a : ℝ) ≤ x → x < (b : ℝ) → 0 < evZ P x := by
  intro x hx1 hx2
  have := segZ_sound hs _ h (x - a) (by linarith) (by rw [← hb] at hx2; push_cast at hx2 ⊢; linarith)
  rw [evZ_shiftZ] at this
  have e : (a : ℝ) + (x - a) = x := by ring
  rwa [e] at this

theorem check_at (P : List ℤ) (a : ℤ) (hs : List ℤ) (h : checkZ (shiftZ a P) hs = true) :
    ∀ x : ℝ, (a : ℝ) ≤ x → 0 < evZ P x := by
  intro x hx
  have := checkZ_sound hs _ h (x - a) (by linarith)
  rw [evZ_shiftZ] at this
  have e : (a : ℝ) + (x - a) = x := by ring
  rwa [e] at this

theorem glue {P : List ℤ} {a b : ℤ}
    (h1 : ∀ x : ℝ, (a : ℝ) ≤ x → x < (b : ℝ) → 0 < evZ P x)
    (h2 : ∀ x : ℝ, (b : ℝ) ≤ x → 0 < evZ P x) : ∀ x : ℝ, (a : ℝ) ≤ x → 0 < evZ P x := by
  intro x hx
  rcases lt_or_ge x (b : ℝ) with h | h
  · exact h1 x hx h
  · exact h2 x h

/-! ### From the integer list to the rational density coefficients -/

/-- `ofZ pw s [P₀, P₁, …] = [pw·P₀, pw·s·P₁, pw·s²·P₂, …]`: the rational polynomial
`z ↦ pw · P(s z)`. -/
def ofZ (pw s : ℚ) : List ℤ → List ℚ
  | [] => []
  | c :: p => ((c : ℚ) * pw) :: ofZ (pw * s) s p

lemma ev_ofZ (pw s : ℚ) (P : List ℤ) (x : ℝ) : ev (ofZ pw s P) x = pw * evZ P (s * x) := by
  induction P generalizing pw with
  | nil => simp [ofZ]
  | cons c p ih => simp [ofZ, ih]; ring

/-- **Upper bound for Laue's constant from an integer certificate.**  `P` is an integer
polynomial in the scaled variable `w = s z`, positive on `[0,∞)`; the density polynomial is
`q(z) = pw · P(s z)`. -/
theorem laueConstant_le_of_int (P : List ℤ) (pw s ρ : ℚ) (hpw : 0 < pw) (hs : 0 < s)
    (hpos : ∀ x : ℝ, ((0 : ℤ) : ℝ) ≤ x → 0 < evZ P x)
    (hT : top (ofZ pw s P) = ofZ pw s P) (hm0 : mom 0 (ofZ pw s P) = 1)
    (hm1 : mom 1 (ofZ pw s P) = ρ) : laueConstant ≤ (ρ : ℝ) ^ 2 := by
  rw [← hm1]
  refine laueConstant_le_of_cert (fun x hx => ?_) hT hm0
  rw [ev_ofZ]
  have hpw' : (0 : ℝ) < pw := by exact_mod_cast hpw
  have hs' : (0 : ℝ) < s := by exact_mod_cast hs
  exact (mul_pos hpw' (hpos _ (by simpa using mul_nonneg hs'.le hx))).le

end Laue.Upper

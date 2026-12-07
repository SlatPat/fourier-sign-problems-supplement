import LaueConstant.Lower.Elem
import LaueConstant.Lower.Chain

/-!
# The kernel-executable checker for `G ≥ 0` and its soundness

On a cell `[m - r, m + r]` (`m = mn/g`, `r = rn/g`, `0 ≤ m - r`) the checker computes ball
enclosures `b_i ∋ G^{(i)}(m)/i!` for `i < K+3` (exact integer Horner for the polynomial part, ball
enclosures of `e^{-m²/2}`, `cos(η_j m)`, `sin(η_j m)`), a rational bound `rem` for the Taylor
remainder `sup|G^{(K+3)}|·r^{K+3}/(K+3)!` (crude monomial bound for the Gaussian part), and accepts
the cell if either
* `lo(b₀) - |b₁| r - |b₂| r² - (r³·Σ_{i≥3}|b_i| r^{i-3} + rem) ≥ 0`, or
* `lo(b₂) > 0` and `|b₁|² ≤ 4·lo(b₂)·(lo(b₀) - (r³·Σ_{i≥3}|b_i| r^{i-3} + rem))`.
`cellOK_sound` proves `G ≥ 0` on an accepted cell; `checkCells_sound` chains cells over an
interval; `tailOK_sound` handles `u ≥ U`.
-/

open Finset

namespace Laue.Lower

/-- numerical parameters of the checker -/
structure Params where
  /-- fixed-point scale (e.g. `2^256`) -/
  S : ℕ
  /-- Taylor order used for `exp`, `cos`, `sin` -/
  n : ℕ
  /-- number of squarings / angle doublings -/
  k : ℕ
  /-- grid denominator: cells have centre `mn/g` and radius `rn/g` -/
  g : ℕ
  /-- the Taylor order of `G` on a cell is `K + 3` -/
  K : ℕ

/-! ## exact evaluation of integer polynomials at a rational point -/

/-- Horner evaluation at `mn/g` as a fraction `(H, G)` (value `H/G`, `G = g^length`). -/
def hornerZ (mn : ℤ) (g : ℕ) : List ℤ → ℤ × ℕ
  | [] => (0, 1)
  | a :: l =>
    let r := hornerZ mn g l
    (a * ((r.2 * g : ℕ) : ℤ) + mn * r.1, r.2 * g)

lemma hornerZ_spec (mn : ℤ) {g : ℕ} (hg : 0 < g) (l : List ℤ) :
    0 < (hornerZ mn g l).2 ∧
    ev l ((mn : ℝ) / g) = ((hornerZ mn g l).1 : ℝ) / ((hornerZ mn g l).2 : ℝ) := by
  induction l with
  | nil => simp [hornerZ]
  | cons a l ih =>
    obtain ⟨h1, h2⟩ := ih
    have hg' : (g : ℝ) ≠ 0 := by exact_mod_cast hg.ne'
    have h1' : (((hornerZ mn g l).2 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast h1.ne'
    refine ⟨Nat.mul_pos h1 hg, ?_⟩
    simp only [hornerZ, ev_cons]
    rw [h2]; push_cast; field_simp

lemma list_sum_div {α : Type*} (L : List α) (f : α → ℝ) (c : ℝ) :
    (L.map f).sum / c = (L.map fun a => f a / c).sum := by
  induction L with
  | nil => simp
  | cons a L ih => simp only [List.map_cons, List.sum_cons, add_div, ih]

/-! ## the state of the coefficient loop -/

/-- per-node state: `num = wn·en^i`, and balls for `(cos^{(i)}, sin^{(i)})(η m)` -/
structure NodeSt where
  num : ℤ
  en : ℤ
  c : Ball
  s : Ball

/-- loop state at index `i`: `fact = i!`, `Z = gd^[i] Z₀`, `sd = Dw·De^i·i!` -/
structure St where
  i : ℕ
  fact : ℕ
  Z : List ℤ
  nodes : List NodeSt
  sd : ℕ

/-- `(c, s) ↦ (-s, c)`: differentiation of `(cos, sin)` -/
def brot (cs : Ball × Ball) : Ball × Ball := (bneg cs.2, cs.1)

variable (C : Cert) (P : Params)

/-- one step of the loop: `i ↦ i + 1` -/
def St.step (De : ℕ) (st : St) : St :=
  { i := st.i + 1
    fact := st.fact * (st.i + 1)
    Z := gd st.Z
    nodes := st.nodes.map fun ns => ⟨ns.num * ns.en, ns.en, bneg ns.s, ns.c⟩
    sd := st.sd * De * (st.i + 1) }

/-- the state at index `i` (specification) -/
def stateAt (mn : ℤ) (i : ℕ) : St :=
  { i := i
    fact := i.factorial
    Z := gd^[i] C.Z
    nodes := C.nodes.map fun p =>
      ⟨p.1 * p.2 ^ i, p.2, (brot^[i] (bcossin P.S P.n P.k (p.2 * mn) (C.De * P.g))).1,
        (brot^[i] (bcossin P.S P.n P.k (p.2 * mn) (C.De * P.g))).2⟩
    sd := C.Dw * C.De ^ i * i.factorial }

lemma stateAt_succ (mn : ℤ) (i : ℕ) :
    (stateAt C P mn i).step C.De = stateAt C P mn (i + 1) := by
  simp only [St.step, stateAt, St.mk.injEq, List.map_map]
  refine ⟨trivial, ?_, ?_, ?_, ?_⟩
  · rw [Nat.factorial_succ, mul_comm]
  · rw [Function.iterate_succ_apply']
  · refine List.map_congr_left fun p _ => ?_
    simp only [Function.comp_apply, Function.iterate_succ_apply', brot, NodeSt.mk.injEq,
      and_true]
    rw [pow_succ, mul_assoc]
  · rw [pow_succ, Nat.factorial_succ]; ring

lemma mem_brot_iter {S : ℕ} {θ : ℝ} {t : Ball × Ball}
    (h : Mem S (Real.cos θ) t.1 ∧ Mem S (Real.sin θ) t.2) (i : ℕ) :
    Mem S (cs i θ).1 (brot^[i] t).1 ∧ Mem S (cs i θ).2 (brot^[i] t).2 := by
  induction i with
  | zero => simpa [cs] using h
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    exact ⟨mem_bneg ih.2, ih.1⟩

/-- ball for `base i (m) / i!` -/
def baseB (mn : ℤ) : ℕ → Ball
  | 0 => bofFrac P.S (mn ^ 2 * (C.rd : ℤ) - C.rn * (P.g : ℤ) ^ 2) (P.g ^ 2 * C.rd)
  | 1 => bofFrac P.S (2 * mn) P.g
  | 2 => bone P.S
  | _ + 3 => bzero

/-- ball for the Taylor coefficient `G^{(i)}(m)/i!` from the state at index `i` -/
def coef (mn : ℤ) (γ : Ball) (st : St) : Ball :=
  let hz := hornerZ mn P.g st.Z
  bsub (bsub (baseB C P mn st.i) (bmul P.S (bofFrac P.S hz.1 (hz.2 * C.D * st.fact)) γ))
    (bsum (st.nodes.map fun ns => bmul P.S (bofFrac P.S ns.num st.sd) ns.c))

/-- the Taylor coefficient `G^{(i)}(m)/i!` -/
noncomputable def coefR (m : ℝ) (i : ℕ) : ℝ := Gf C i m / (i.factorial : ℝ)

/-- standing positivity assumptions on the data -/
structure Pos : Prop where
  S : 0 < P.S
  n : 0 < P.n
  g : 0 < P.g
  D : 0 < C.D
  Dw : 0 < C.Dw
  De : 0 < C.De
  rd : 0 < C.rd

variable {C P}

lemma baseB_mem (h : Pos C P) (mn : ℤ) (i : ℕ) :
    Mem P.S (base C i ((mn : ℝ) / P.g) / (i.factorial : ℝ)) (baseB C P mn i) := by
  have hg : (P.g : ℝ) ≠ 0 := by exact_mod_cast h.g.ne'
  have hrd : (C.rd : ℝ) ≠ 0 := by exact_mod_cast h.rd.ne'
  match i with
  | 0 =>
    have := mem_bofFrac P.S (mn ^ 2 * (C.rd : ℤ) - C.rn * (P.g : ℤ) ^ 2)
      (d := P.g ^ 2 * C.rd) (Nat.mul_pos (pow_pos h.g 2) h.rd)
    have e : base C 0 ((mn : ℝ) / P.g) / ((Nat.factorial 0 : ℕ) : ℝ)
        = ((mn ^ 2 * (C.rd : ℤ) - C.rn * (P.g : ℤ) ^ 2 : ℤ) : ℝ) / ((P.g ^ 2 * C.rd : ℕ) : ℝ) := by
      simp only [base, Cert.rho, Nat.factorial_zero]
      push_cast; field_simp
    rw [e]; exact this
  | 1 =>
    have := mem_bofFrac P.S (2 * mn) h.g
    have e : base C 1 ((mn : ℝ) / P.g) / ((Nat.factorial 1 : ℕ) : ℝ)
        = ((2 * mn : ℤ) : ℝ) / (P.g : ℝ) := by
      simp only [base, Nat.factorial_one]
      push_cast; ring
    rw [e]; exact this
  | 2 =>
    have e : base C 2 ((mn : ℝ) / P.g) / ((Nat.factorial 2 : ℕ) : ℝ) = 1 := by
      simp [base, Nat.factorial]
    rw [e]; exact mem_bone P.S
  | j + 3 =>
    have e : base C (j + 3) ((mn : ℝ) / P.g) / ((Nat.factorial (j + 3) : ℕ) : ℝ) = 0 := by
      simp [base]
    rw [e]; exact mem_bzero P.S

lemma coef_mem (h : Pos C P) (mn : ℤ) {γ : Ball}
    (hγ : Mem P.S (Real.exp (-(((mn : ℝ) / P.g) ^ 2 / 2))) γ) (i : ℕ) :
    Mem P.S (coefR C ((mn : ℝ) / P.g) i) (coef C P mn γ (stateAt C P mn i)) := by
  have hg : (P.g : ℝ) ≠ 0 := by exact_mod_cast h.g.ne'
  have hD : (C.D : ℝ) ≠ 0 := by exact_mod_cast h.D.ne'
  have hDw : (C.Dw : ℝ) ≠ 0 := by exact_mod_cast h.Dw.ne'
  have hDe : (C.De : ℝ) ≠ 0 := by exact_mod_cast h.De.ne'
  have hfact : ((i.factorial : ℕ) : ℝ) ≠ 0 := by exact_mod_cast i.factorial_ne_zero
  set m : ℝ := (mn : ℝ) / P.g with hm
  obtain ⟨hzpos, hzval⟩ := hornerZ_spec mn h.g (gd^[i] C.Z)
  -- the three parts
  have e : coefR C m i = base C i m / (i.factorial : ℝ)
      - ((hornerZ mn P.g (gd^[i] C.Z)).1 : ℝ)
          / (((hornerZ mn P.g (gd^[i] C.Z)).2 * C.D * i.factorial : ℕ) : ℝ)
          * Real.exp (-(m ^ 2 / 2))
      - (C.nodes.map fun p : ℤ × ℤ =>
          ((p.1 * p.2 ^ i : ℤ) : ℝ) / ((C.Dw * C.De ^ i * i.factorial : ℕ) : ℝ)
            * (cs i ((p.2 : ℝ) / C.De * m)).1).sum := by
    have hz' : (((hornerZ mn P.g (gd^[i] C.Z)).2 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast hzpos.ne'
    have e1 : cosPart C i m / (i.factorial : ℝ) = (C.nodes.map fun p : ℤ × ℤ =>
          ((p.1 * p.2 ^ i : ℤ) : ℝ) / ((C.Dw * C.De ^ i * i.factorial : ℕ) : ℝ)
            * (cs i ((p.2 : ℝ) / C.De * m)).1).sum := by
      rw [cosPart, list_sum_div]
      congr 1
      refine List.map_congr_left fun p _ => ?_
      push_cast; rw [div_pow]; field_simp
    simp only [coefR, Gf]
    rw [sub_div, sub_div, e1, hzval]
    push_cast; field_simp
  rw [e]
  have h2 : Mem P.S (((hornerZ mn P.g (gd^[i] C.Z)).1 : ℝ)
      / (((hornerZ mn P.g (gd^[i] C.Z)).2 * C.D * i.factorial : ℕ) : ℝ)
      * Real.exp (-(m ^ 2 / 2)))
      (bmul P.S (bofFrac P.S (hornerZ mn P.g (gd^[i] C.Z)).1
        ((hornerZ mn P.g (gd^[i] C.Z)).2 * C.D * i.factorial)) γ) :=
    mem_bmul h.S (mem_bofFrac P.S _ (Nat.mul_pos (Nat.mul_pos hzpos h.D) i.factorial_pos)) hγ
  have h3 := mem_bsum (S := P.S) C.nodes
    (fun p : ℤ × ℤ => ((p.1 * p.2 ^ i : ℤ) : ℝ) / ((C.Dw * C.De ^ i * i.factorial : ℕ) : ℝ)
            * (cs i ((p.2 : ℝ) / C.De * m)).1)
    (fun p : ℤ × ℤ => bmul P.S (bofFrac P.S (p.1 * p.2 ^ i) (C.Dw * C.De ^ i * i.factorial))
      (brot^[i] (bcossin P.S P.n P.k (p.2 * mn) (C.De * P.g))).1)
    (fun p _ => by
      have hpos : 0 < C.Dw * C.De ^ i * i.factorial :=
        Nat.mul_pos (Nat.mul_pos h.Dw (pow_pos h.De i)) i.factorial_pos
      have ht := mem_bcossin h.S h.n P.k (p.2 * mn) (d := C.De * P.g) (Nat.mul_pos h.De h.g)
      have eθ : (((p.2 * mn : ℤ)) : ℝ) / ((C.De * P.g : ℕ) : ℝ) = (p.2 : ℝ) / C.De * m := by
        rw [hm]; push_cast; field_simp
      rw [eθ] at ht
      exact mem_bmul h.S (mem_bofFrac P.S _ hpos) (mem_brot_iter ht i).1)
  have := mem_bsub (mem_bsub (baseB_mem h mn i) h2) h3
  simpa only [coef, stateAt, List.map_map, Function.comp_def] using this

variable (C P)

/-- the coefficient loop: balls for `G^{(i)}(m)/i!`, `i = i₀, …, i₀ + j - 1`, and the final state -/
def loop (mn : ℤ) (γ : Ball) : ℕ → St → List Ball × St
  | 0, st => ([], st)
  | j + 1, st =>
    let r := loop mn γ j (st.step C.De)
    (coef C P mn γ st :: r.1, r.2)

variable {C P}

lemma loop_spec (h : Pos C P) (mn : ℤ) {γ : Ball}
    (hγ : Mem P.S (Real.exp (-(((mn : ℝ) / P.g) ^ 2 / 2))) γ) (j i : ℕ) :
    (loop C P mn γ j (stateAt C P mn i)).2 = stateAt C P mn (i + j) ∧
    List.Forall₂ (Mem P.S) ((List.range' i j).map (coefR C ((mn : ℝ) / P.g)))
      (loop C P mn γ j (stateAt C P mn i)).1 := by
  induction j generalizing i with
  | zero => simp [loop]
  | succ j ih =>
    simp only [loop, stateAt_succ, List.range'_succ, List.map_cons]
    obtain ⟨h1, h2⟩ := ih (i + 1)
    refine ⟨?_, List.Forall₂.cons (coef_mem h mn hγ i) h2⟩
    rw [h1]; congr 1; omega

/-! ## Horner evaluation of real lists, and bounds from ball lists -/

noncomputable def evR : List ℝ → ℝ → ℝ
  | [], _ => 0
  | a :: l, t => a + t * evR l t

lemma evR_range' (c : ℕ → ℝ) (t : ℝ) (j i : ℕ) :
    evR ((List.range' i j).map c) t = ∑ q ∈ range j, c (i + q) * t ^ q := by
  induction j generalizing i with
  | zero => simp [evR]
  | succ j ih =>
    rw [List.range'_succ, List.map_cons, evR, ih (i + 1), Finset.sum_range_succ', Finset.mul_sum]
    have : ∀ q, c (i + 1 + q) = c (i + (q + 1)) := fun q => by congr 1; omega
    simp only [this, pow_succ, add_zero, pow_zero, mul_one]
    rw [add_comm]
    congr 1
    refine Finset.sum_congr rfl fun q _ => ?_
    ring

/-- `Σ_i |b_i| r^i` (Horner form) -/
def polyAbs (S : ℕ) (r : ℚ) : List Ball → ℚ
  | [] => 0
  | b :: l => babs S b + r * polyAbs S r l

lemma abs_evR_le {S : ℕ} (hS : 0 < S) {cs : List ℝ} {bs : List Ball}
    (h : List.Forall₂ (Mem S) cs bs) {t : ℝ} {r : ℚ} (ht : |t| ≤ r) :
    |evR cs t| ≤ ((polyAbs S r bs : ℚ) : ℝ) := by
  induction h with
  | nil => simp [evR, polyAbs]
  | cons hab _ ih =>
    simp only [evR, polyAbs]
    push_cast
    have h0 : (0 : ℝ) ≤ ((polyAbs S r _ : ℚ) : ℝ) := (abs_nonneg _).trans ih
    have hr : (0 : ℝ) ≤ (r : ℝ) := (abs_nonneg _).trans ht
    refine (abs_add_le _ _).trans (add_le_add (hab.abs_le hS) ?_)
    rw [abs_mul]
    exact mul_le_mul ht ih (abs_nonneg _) hr

/-- the elementary polynomial lower bound behind the two acceptance tests -/
lemma poly_lower {c0 c1 c2 E t r l0 h1 h2 l2 A R : ℝ} (ht : |t| ≤ r) (hc0 : l0 ≤ c0)
    (hc1 : |c1| ≤ h1) (hc2a : |c2| ≤ h2) (hc2 : l2 ≤ c2) (hE : |E| ≤ A)
    (hchk : 0 ≤ l0 - h1 * r - h2 * r ^ 2 - (r ^ 3 * A + R) ∨
      (0 < l2 ∧ h1 ^ 2 ≤ 4 * l2 * (l0 - (r ^ 3 * A + R)))) :
    R ≤ c0 + t * (c1 + t * (c2 + t * E)) := by
  have hr : 0 ≤ r := (abs_nonneg _).trans ht
  have hA : 0 ≤ A := (abs_nonneg _).trans hE
  have ht3 : |t ^ 3 * E| ≤ r ^ 3 * A := by
    rw [abs_mul, abs_pow]
    exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) ht 3) hE (abs_nonneg _) (by positivity)
  have h3 := (abs_le.mp ht3).1
  have e : c0 + t * (c1 + t * (c2 + t * E)) = c0 + c1 * t + c2 * t ^ 2 + t ^ 3 * E := by ring
  rw [e]
  have h1t : -(h1 * r) ≤ c1 * t := by
    have : |c1 * t| ≤ h1 * r := by
      rw [abs_mul]; exact mul_le_mul hc1 ht (abs_nonneg _) ((abs_nonneg _).trans hc1)
    linarith [(abs_le.mp this).1]
  rcases hchk with hcr | ⟨hl2, hq⟩
  · have h2t : -(h2 * r ^ 2) ≤ c2 * t ^ 2 := by
      have : |c2 * t ^ 2| ≤ h2 * r ^ 2 := by
        rw [abs_mul, abs_pow]
        exact mul_le_mul hc2a (pow_le_pow_left₀ (abs_nonneg _) ht 2) (by positivity)
          ((abs_nonneg _).trans hc2a)
      linarith [(abs_le.mp this).1]
    linarith
  · have h1t' : -(h1 * |t|) ≤ c1 * t := by
      have : |c1 * t| ≤ h1 * |t| := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_right hc1 (abs_nonneg _)
      linarith [(abs_le.mp this).1]
    have h2t : l2 * |t| ^ 2 ≤ c2 * t ^ 2 := by
      rw [sq_abs]; exact mul_le_mul_of_nonneg_right hc2 (sq_nonneg t)
    have hquad : 0 ≤ l2 * |t| ^ 2 - h1 * |t| + (l0 - (r ^ 3 * A + R)) := by
      have h4 : 0 ≤ 4 * l2 * (l2 * |t| ^ 2 - h1 * |t| + (l0 - (r ^ 3 * A + R))) := by
        nlinarith [sq_nonneg (2 * l2 * |t| - h1)]
      have h5 : (0 : ℝ) < 4 * l2 := by linarith
      exact nonneg_of_mul_nonneg_right h4 h5
    linarith

variable (C P)

/-- rational bound for the Taylor remainder on the cell, from the final state of the loop -/
def remQ (mn rn : ℤ) (γa : Ball) (st : St) : ℚ :=
  let hz := hornerZ (mn + rn) P.g (st.Z.map iabs)
  ((hz.1 : ℚ) / ((hz.2 * C.D * st.fact : ℕ) : ℚ) * bhi P.S γa
    + (((st.nodes.map fun ns => iabs ns.num).sum : ℤ) : ℚ) / (st.sd : ℚ))
    * ((rn : ℚ) / (P.g : ℚ)) ^ (P.K + 3)

/-- the cell test -/
def cellOK (mn rn : ℤ) : Bool :=
  let γm := bexpNeg P.S P.n P.k (mn.natAbs ^ 2) (2 * P.g ^ 2)
  let γa := bexpNeg P.S P.n P.k ((mn - rn).natAbs ^ 2) (2 * P.g ^ 2)
  let res := loop C P mn γm (P.K + 3) (stateAt C P mn 0)
  let rq : ℚ := (rn : ℚ) / (P.g : ℚ)
  decide (0 ≤ rn) && decide (rn ≤ mn) &&
  match res.1 with
  | b0 :: b1 :: b2 :: bs =>
    let tail : ℚ := rq ^ 3 * polyAbs P.S rq bs + remQ C P mn rn γa res.2
    decide (0 ≤ blo P.S b0 - babs P.S b1 * rq - babs P.S b2 * rq ^ 2 - tail) ||
      (decide (0 < blo P.S b2) &&
        decide (babs P.S b1 ^ 2 ≤ 4 * blo P.S b2 * (blo P.S b0 - tail)))
  | _ => false

variable {C P}

lemma mem_gauss (h : Pos C P) (a : ℤ) :
    Mem P.S (Real.exp (-(((a : ℝ) / P.g) ^ 2 / 2)))
      (bexpNeg P.S P.n P.k (a.natAbs ^ 2) (2 * P.g ^ 2)) := by
  have hg : (P.g : ℝ) ≠ 0 := by exact_mod_cast h.g.ne'
  have := mem_bexpNeg h.S h.n P.k (a.natAbs ^ 2) (d := 2 * P.g ^ 2)
    (Nat.mul_pos two_pos (pow_pos h.g 2))
  convert this using 3
  push_cast
  rw [Nat.cast_natAbs, Int.cast_abs, sq_abs]
  field_simp

/-- the remainder bound: `sup|G^{(K+3)}| · r^{K+3}/(K+3)! ≤ remQ`. -/
lemma remQ_spec (h : Pos C P) {mn rn : ℤ} (hrn : 0 ≤ rn) (hrm : rn ≤ mn) {a b r : ℝ}
    (ha : a = ((mn - rn : ℤ) : ℝ) / P.g) (hb : b = ((mn + rn : ℤ) : ℝ) / P.g)
    (hr : r = (rn : ℝ) / P.g) :
    (ev ((gd^[P.K + 3] C.Z).map iabs) b / C.D * Real.exp (-(a ^ 2 / 2))
      + (C.nodes.map fun p : ℤ × ℤ =>
          |(p.1 : ℝ) / C.Dw| * |(p.2 : ℝ) / C.De| ^ (P.K + 3)).sum)
      * r ^ (P.K + 3) / ((P.K + 3).factorial : ℝ)
    ≤ ((remQ C P mn rn (bexpNeg P.S P.n P.k ((mn - rn).natAbs ^ 2) (2 * P.g ^ 2))
        (stateAt C P mn (P.K + 3)) : ℚ) : ℝ) := by
  have hg : (0 : ℝ) < P.g := by exact_mod_cast h.g
  have hD : (0 : ℝ) < C.D := by exact_mod_cast h.D
  have hDw : (0 : ℝ) < C.Dw := by exact_mod_cast h.Dw
  have hDe : (0 : ℝ) < C.De := by exact_mod_cast h.De
  have hfact : (0 : ℝ) < ((P.K + 3).factorial : ℝ) := by exact_mod_cast (P.K + 3).factorial_pos
  have hr0 : (0 : ℝ) ≤ r := by rw [hr]; exact div_nonneg (by exact_mod_cast hrn) hg.le
  obtain ⟨hzpos, hzval⟩ := hornerZ_spec (mn + rn) h.g ((gd^[P.K + 3] C.Z).map iabs)
  rw [← hb] at hzval
  have hz' : (0 : ℝ) < (((hornerZ (mn + rn) P.g ((gd^[P.K + 3] C.Z).map iabs)).2 : ℕ) : ℝ) := by
    exact_mod_cast hzpos
  have hγ := (mem_gauss h (mn - rn)).le_hi h.S
  rw [← ha] at hγ
  have hb0 : 0 ≤ b := by
    rw [hb]; exact div_nonneg (by exact_mod_cast (by omega : (0 : ℤ) ≤ mn + rn)) hg.le
  have hev0 : 0 ≤ ev ((gd^[P.K + 3] C.Z).map iabs) b :=
    (abs_nonneg _).trans (abs_ev_le (gd^[P.K + 3] C.Z) (by rw [abs_of_nonneg hb0]))
  -- the value of `remQ` as a real number
  have hsum : ((((stateAt C P mn (P.K + 3)).nodes.map fun ns => iabs ns.num).sum : ℤ) : ℝ)
      = (C.nodes.map fun p : ℤ × ℤ => |(p.1 : ℝ)| * |(p.2 : ℝ)| ^ (P.K + 3)).sum := by
    simp only [stateAt, List.map_map, Function.comp_def]
    rw [Int.cast_list_sum, List.map_map]
    refine congrArg List.sum (List.map_congr_left fun p _ => ?_)
    simp only [Function.comp_apply]
    rw [iabs_cast]; push_cast; rw [abs_mul, abs_pow]
  have hval : ((remQ C P mn rn (bexpNeg P.S P.n P.k ((mn - rn).natAbs ^ 2) (2 * P.g ^ 2))
        (stateAt C P mn (P.K + 3)) : ℚ) : ℝ)
      = (ev ((gd^[P.K + 3] C.Z).map iabs) b / (C.D * ((P.K + 3).factorial : ℝ))
          * ((bhi P.S (bexpNeg P.S P.n P.k ((mn - rn).natAbs ^ 2) (2 * P.g ^ 2)) : ℚ) : ℝ)
        + (C.nodes.map fun p : ℤ × ℤ => |(p.1 : ℝ)| * |(p.2 : ℝ)| ^ (P.K + 3)).sum
            / ((C.Dw : ℝ) * (C.De : ℝ) ^ (P.K + 3) * ((P.K + 3).factorial : ℝ))) * r ^ (P.K + 3) := by
    rw [← hsum, hzval, hr]
    simp only [remQ]
    generalize ((stateAt C P mn (P.K + 3)).nodes.map fun ns => iabs ns.num).sum = sz
    simp only [stateAt]
    push_cast
    field_simp
  have hcos : (C.nodes.map fun p : ℤ × ℤ =>
        |(p.1 : ℝ) / C.Dw| * |(p.2 : ℝ) / C.De| ^ (P.K + 3)).sum / ((P.K + 3).factorial : ℝ)
      = (C.nodes.map fun p : ℤ × ℤ => |(p.1 : ℝ)| * |(p.2 : ℝ)| ^ (P.K + 3)).sum
            / ((C.Dw : ℝ) * (C.De : ℝ) ^ (P.K + 3) * ((P.K + 3).factorial : ℝ)) := by
    rw [list_sum_div, list_sum_div]
    refine congrArg List.sum (List.map_congr_left fun p _ => ?_)
    rw [abs_div, abs_div, abs_of_pos hDw, abs_of_pos hDe, div_pow]
    field_simp
  have hgau : ev ((gd^[P.K + 3] C.Z).map iabs) b / C.D * Real.exp (-(a ^ 2 / 2))
        / ((P.K + 3).factorial : ℝ)
      ≤ ev ((gd^[P.K + 3] C.Z).map iabs) b / (C.D * ((P.K + 3).factorial : ℝ))
          * ((bhi P.S (bexpNeg P.S P.n P.k ((mn - rn).natAbs ^ 2) (2 * P.g ^ 2)) : ℚ) : ℝ) := by
    have e : ev ((gd^[P.K + 3] C.Z).map iabs) b / C.D * Real.exp (-(a ^ 2 / 2))
        / ((P.K + 3).factorial : ℝ)
        = ev ((gd^[P.K + 3] C.Z).map iabs) b / (C.D * ((P.K + 3).factorial : ℝ))
          * Real.exp (-(a ^ 2 / 2)) := by
      field_simp
    rw [e]
    exact mul_le_mul_of_nonneg_left hγ (div_nonneg hev0 (by positivity))
  have key : (ev ((gd^[P.K + 3] C.Z).map iabs) b / C.D * Real.exp (-(a ^ 2 / 2))
      + (C.nodes.map fun p : ℤ × ℤ =>
          |(p.1 : ℝ) / C.Dw| * |(p.2 : ℝ) / C.De| ^ (P.K + 3)).sum)
      * r ^ (P.K + 3) / ((P.K + 3).factorial : ℝ)
      = (ev ((gd^[P.K + 3] C.Z).map iabs) b / C.D * Real.exp (-(a ^ 2 / 2))
          / ((P.K + 3).factorial : ℝ)
      + (C.nodes.map fun p : ℤ × ℤ =>
          |(p.1 : ℝ) / C.Dw| * |(p.2 : ℝ) / C.De| ^ (P.K + 3)).sum
            / ((P.K + 3).factorial : ℝ))
      * r ^ (P.K + 3) := by ring
  rw [key, hcos, hval]
  exact mul_le_mul_of_nonneg_right (add_le_add hgau le_rfl) (pow_nonneg hr0 _)

/-- **Soundness of the cell test.** -/
theorem cellOK_sound (h : Pos C P) {mn rn : ℤ} (hok : cellOK C P mn rn = true) {u : ℝ}
    (hu1 : ((mn - rn : ℤ) : ℝ) / P.g ≤ u) (hu2 : u ≤ ((mn + rn : ℤ) : ℝ) / P.g) :
    0 ≤ Gf C 0 u := by
  have hg : (0 : ℝ) < P.g := by exact_mod_cast h.g
  set m : ℝ := (mn : ℝ) / P.g with hm
  set r : ℝ := (rn : ℝ) / P.g with hr
  have ea : ((mn - rn : ℤ) : ℝ) / P.g = m - r := by rw [hm, hr]; push_cast; ring
  have eb : ((mn + rn : ℤ) : ℝ) / P.g = m + r := by rw [hm, hr]; push_cast; ring
  unfold cellOK at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨hrn, hrm⟩, hok⟩ := hok
  have hr0 : 0 ≤ r := div_nonneg (by exact_mod_cast hrn) hg.le
  have ha0 : 0 ≤ m - r := by
    rw [← ea]; exact div_nonneg (by exact_mod_cast (by omega : (0 : ℤ) ≤ mn - rn)) hg.le
  obtain ⟨hst, hF⟩ := loop_spec h mn (mem_gauss h mn) (P.K + 3) 0
  rw [zero_add] at hst
  have hrem := remQ_spec h hrn hrm (a := m - r) (b := m + r) (r := r) ea.symm eb.symm rfl
  rw [← hst] at hrem
  -- Taylor expansion at `m`
  set t : ℝ := u - m with ht
  have htr : |t| ≤ r := by
    rw [abs_le]; rw [ea] at hu1; rw [eb] at hu2; constructor <;> linarith
  set B : ℝ := ev ((gd^[P.K + 3] C.Z).map iabs) (m + r) / C.D * Real.exp (-((m - r) ^ 2 / 2))
      + (C.nodes.map fun p : ℤ × ℤ =>
          |(p.1 : ℝ) / C.Dw| * |(p.2 : ℝ) / C.De| ^ (P.K + 3)).sum with hB
  have hBbound : ∀ v ∈ Set.Icc (m - r) (m + r), |Gf C (P.K + 3) v| ≤ B :=
    fun v hv => abs_Gf_le C P.K ha0 hv.1 hv.2
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hBbound m ⟨by linarith, by linarith⟩)
  have hT := taylor_chain (P.K + 3) (Gf C) (hasDerivAt_Gf C) m r B hBbound t htr
  have hsum : ∑ i ∈ range (P.K + 3), Gf C i m * t ^ i / (i.factorial : ℝ)
      = evR ((List.range' 0 (P.K + 3)).map (coefR C m)) t := by
    rw [evR_range']
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [coefR, zero_add]; ring
  have hmt : m + t = u := by rw [ht]; ring
  rw [hsum, hmt] at hT
  have hRem : B * |t| ^ (P.K + 3) / ((P.K + 3).factorial : ℝ)
      ≤ B * r ^ (P.K + 3) / ((P.K + 3).factorial : ℝ) := by
    have hfact : (0 : ℝ) < ((P.K + 3).factorial : ℝ) := by
      exact_mod_cast (P.K + 3).factorial_pos
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) htr _) hB0) hfact.le
  have hRem0 : 0 ≤ B * r ^ (P.K + 3) / ((P.K + 3).factorial : ℝ) := by positivity
  -- split off the first three coefficients
  have hrange : List.range' 0 (P.K + 3) = 0 :: 1 :: 2 :: List.range' 3 P.K := by
    simp [List.range'_succ]
  rw [hrange] at hF hT
  simp only [List.map_cons] at hF hT
  generalize (loop C P mn (bexpNeg P.S P.n P.k (mn.natAbs ^ 2) (2 * P.g ^ 2)) (P.K + 3)
    (stateAt C P mn 0)).1 = L at hF hok
  generalize (loop C P mn (bexpNeg P.S P.n P.k (mn.natAbs ^ 2) (2 * P.g ^ 2)) (P.K + 3)
    (stateAt C P mn 0)).2 = st at hrem hok
  rcases L with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, bs⟩⟩⟩
  · simp at hok
  · simp at hok
  · simp at hok
  · rw [List.forall₂_cons, List.forall₂_cons, List.forall₂_cons] at hF
    obtain ⟨m0, m1, m2, mF⟩ := hF
    have hrq : (((rn : ℚ) / (P.g : ℚ) : ℚ) : ℝ) = r := by rw [hr]; push_cast; rfl
    have hE := abs_evR_le h.S mF (t := t) (r := (rn : ℚ) / (P.g : ℚ)) (by rw [hrq]; exact htr)
    simp only [evR] at hT
    have hlow := poly_lower (c0 := coefR C m 0) (c1 := coefR C m 1) (c2 := coefR C m 2)
      (E := evR ((List.range' 3 P.K).map (coefR C m)) t) (t := t) (r := r)
      (l0 := ((blo P.S b0 : ℚ) : ℝ)) (h1 := ((babs P.S b1 : ℚ) : ℝ))
      (h2 := ((babs P.S b2 : ℚ) : ℝ)) (l2 := ((blo P.S b2 : ℚ) : ℝ))
      (A := ((polyAbs P.S ((rn : ℚ) / (P.g : ℚ)) bs : ℚ) : ℝ))
      (R := ((remQ C P mn rn (bexpNeg P.S P.n P.k ((mn - rn).natAbs ^ 2) (2 * P.g ^ 2)) st : ℚ) : ℝ))
      htr (m0.lo_le h.S) (m1.abs_le h.S) (m2.abs_le h.S) (m2.lo_le h.S) hE
      (by
        simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hok
        rcases hok with hq | ⟨hq1, hq2⟩
        · left
          have := (Rat.cast_le (K := ℝ)).mpr hq
          push_cast at this hrq ⊢
          rw [hrq] at this
          linarith
        · right
          have h1' := (Rat.cast_lt (K := ℝ)).mpr hq1
          have h2' := (Rat.cast_le (K := ℝ)).mpr hq2
          push_cast at h1' h2' hrq ⊢
          rw [hrq] at h2'
          exact ⟨h1', by linarith⟩)
    have := (abs_le.mp hT).1
    linarith [hRem.trans hrem]

variable (C P)

/-- chain of cells: from `lo/g`, cells of radii `rn/g`, must reach `hi/g` -/
def checkCells (hi : ℤ) : ℤ → List ℤ → Bool
  | lo, [] => decide (hi ≤ lo)
  | lo, rn :: rest => cellOK C P (lo + rn) rn && checkCells hi (lo + 2 * rn) rest

variable {C P}

theorem checkCells_sound (h : Pos C P) (hi : ℤ) (L : List ℤ) (lo : ℤ)
    (hok : checkCells C P hi lo L = true) {u : ℝ} (hu1 : (lo : ℝ) / P.g ≤ u)
    (hu2 : u < (hi : ℝ) / P.g) : 0 ≤ Gf C 0 u := by
  have hg : (0 : ℝ) < P.g := by exact_mod_cast h.g
  induction L generalizing lo with
  | nil =>
    simp only [checkCells, decide_eq_true_eq] at hok
    have : (hi : ℝ) / P.g ≤ (lo : ℝ) / P.g :=
      div_le_div_of_nonneg_right (by exact_mod_cast hok) hg.le
    exact absurd (lt_of_le_of_lt hu1 hu2) (not_lt.mpr this)
  | cons rn rest ih =>
    simp only [checkCells, Bool.and_eq_true] at hok
    obtain ⟨hc, hrest⟩ := hok
    by_cases hcase : u ≤ ((lo + 2 * rn : ℤ) : ℝ) / P.g
    · refine cellOK_sound h hc (u := u) ?_ ?_
      · have : ((lo + rn - rn : ℤ) : ℝ) = lo := by push_cast; ring
        rw [this]; exact hu1
      · have : ((lo + rn + rn : ℤ) : ℝ) = ((lo + 2 * rn : ℤ) : ℝ) := by push_cast; ring
        rw [this]; exact hcase
    · exact ih (lo + 2 * rn) hrest (le_of_lt (not_le.mp hcase))

end Laue.Lower

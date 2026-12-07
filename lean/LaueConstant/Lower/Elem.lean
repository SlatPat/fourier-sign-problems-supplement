import LaueConstant.Lower.Ball

/-!
# Certified ball enclosures of `exp`, `cos`, `sin` at rational points

Taylor polynomial in Horner form (`tayl`), remainder from `Complex.exp_bound` / `Real.exp_bound`
(valid for `|x| ≤ 1`), then `k` squarings (`exp (2x) = (exp x)²`) or angle doublings
(`cos 2x = 2cos²x - 1`, `sin 2x = 2 sin x cos x`).
-/

open Finset

namespace Laue.Lower

/-- Horner form of the Taylor polynomial: `tayl n k x = Σ_{j<n} x^j · k!/(k+j)!`;
in particular `tayl n 0 x = Σ_{j<n} x^j/j!`. -/
def tayl {𝕜 : Type*} [Field 𝕜] : ℕ → ℕ → 𝕜 → 𝕜
  | 0, _, _ => 0
  | n + 1, k, x => 1 + x / ((k + 1 : ℕ) : 𝕜) * tayl n (k + 1) x

lemma tayl_eq {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜] (n k : ℕ) (x : 𝕜) :
    tayl n k x = ∑ j ∈ range n, x ^ j * (k.factorial : 𝕜) / ((k + j).factorial : 𝕜) := by
  induction n generalizing k with
  | zero => simp [tayl]
  | succ n ih =>
    rw [tayl, ih, Finset.sum_range_succ', Finset.mul_sum]
    have hk : ((k.factorial : ℕ) : 𝕜) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
    have hk1 : (((k + 1 : ℕ)) : 𝕜) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero k)
    rw [add_comm]
    congr 1
    · refine Finset.sum_congr rfl fun j _ => ?_
      have e : k + (j + 1) = k + 1 + j := by ring
      have hj : (((k + 1 + j).factorial : ℕ) : 𝕜) ≠ 0 := by
        exact_mod_cast (k + 1 + j).factorial_ne_zero
      rw [e, Nat.factorial_succ k]
      push_cast
      field_simp
      ring
    · simp [hk]

lemma tayl_zero {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜] (n : ℕ) (x : 𝕜) :
    tayl n 0 x = ∑ j ∈ range n, x ^ j / (j.factorial : 𝕜) := by
  rw [tayl_eq]; simp

/-- ball version of `tayl` (real argument) -/
def bexpT (S : ℕ) (bx : Ball) : ℕ → ℕ → Ball
  | 0, _ => bzero
  | n + 1, k => badd (bone S) (bdiv (bmul S bx (bexpT S bx n (k + 1))) (k + 1))

lemma mem_bexpT {S : ℕ} (hS : 0 < S) {x : ℝ} {bx : Ball} (hx : Mem S x bx) (n k : ℕ) :
    Mem S (tayl n k x) (bexpT S bx n k) := by
  induction n generalizing k with
  | zero => simpa [tayl, bexpT] using mem_bzero S
  | succ n ih =>
    have h := mem_badd (mem_bone S) (mem_bdiv (Nat.succ_pos k) (mem_bmul hS hx (ih (k + 1))))
    have e : tayl (n + 1) k x = 1 + x * tayl n (k + 1) x / ((k + 1 : ℕ) : ℝ) := by
      rw [tayl]; ring
    rw [e]; exact h

/-- ball version of `tayl` at the imaginary argument `x·I`: returns (real part, imaginary part) -/
def btrigT (S : ℕ) (bx : Ball) : ℕ → ℕ → Ball × Ball
  | 0, _ => (bzero, bzero)
  | n + 1, k =>
    let r := btrigT S bx n (k + 1)
    (bsub (bone S) (bdiv (bmul S bx r.2) (k + 1)), bdiv (bmul S bx r.1) (k + 1))

lemma mem_btrigT {S : ℕ} (hS : 0 < S) {x : ℝ} {bx : Ball} (hx : Mem S x bx) (n k : ℕ) :
    Mem S (tayl n k ((x : ℂ) * Complex.I)).re (btrigT S bx n k).1 ∧
    Mem S (tayl n k ((x : ℂ) * Complex.I)).im (btrigT S bx n k).2 := by
  induction n generalizing k with
  | zero => simpa [tayl, btrigT] using mem_bzero S
  | succ n ih =>
    obtain ⟨h1, h2⟩ := ih (k + 1)
    set T := tayl n (k + 1) ((x : ℂ) * Complex.I) with hT
    have e : tayl (n + 1) k ((x : ℂ) * Complex.I)
        = 1 + ((x / ((k + 1 : ℕ) : ℝ) : ℝ) : ℂ) * (Complex.I * T) := by
      rw [tayl]; push_cast; ring
    have ere : (tayl (n + 1) k ((x : ℂ) * Complex.I)).re = 1 - x * T.im / ((k + 1 : ℕ) : ℝ) := by
      rw [e, Complex.add_re, Complex.one_re, Complex.re_ofReal_mul, Complex.I_mul_re]; ring
    have eim : (tayl (n + 1) k ((x : ℂ) * Complex.I)).im = x * T.re / ((k + 1 : ℕ) : ℝ) := by
      rw [e, Complex.add_im, Complex.one_im, Complex.im_ofReal_mul, Complex.I_mul_im]; ring
    rw [ere, eim]
    exact ⟨mem_bsub (mem_bone S) (mem_bdiv (Nat.succ_pos k) (mem_bmul hS hx h2)),
      mem_bdiv (Nat.succ_pos k) (mem_bmul hS hx h1)⟩

/-- integer upper bound for `S · (n+1)/(n!·n)`, the Taylor remainder on `|x| ≤ 1` -/
def remB (S n : ℕ) : ℤ := ((S * (n + 1) : ℕ) : ℤ) / ((n.factorial * n : ℕ) : ℤ) + 1

lemma remB_spec (S : ℕ) {n : ℕ} (hn : 0 < n) {t : ℝ} (ht0 : 0 ≤ t) (ht : t ≤ 1) :
    t ^ n * ((n.succ : ℝ) / (n.factorial * n)) * S ≤ remB S n := by
  have hpos : (0 : ℤ) < ((n.factorial * n : ℕ) : ℤ) := by
    exact_mod_cast Nat.mul_pos n.factorial_pos hn
  obtain ⟨-, h2⟩ := ediv_bounds ((S * (n + 1) : ℕ) : ℤ) hpos
  have h3 : t ^ n ≤ 1 := pow_le_one₀ ht0 ht
  have hq : (0 : ℝ) ≤ (n.succ : ℝ) / (n.factorial * n) * S := by positivity
  simp only [remB]
  push_cast at h2 ⊢
  calc t ^ n * ((n + 1 : ℝ) / (n.factorial * n)) * S
      = t ^ n * ((n + 1 : ℝ) / (n.factorial * n) * S) := by ring
    _ ≤ 1 * ((n + 1 : ℝ) / (n.factorial * n) * S) := by
        refine mul_le_mul_of_nonneg_right h3 ?_
        simpa using hq
    _ = (S * (n + 1) : ℝ) / (n.factorial * n) := by ring
    _ ≤ _ := h2.le

/-! ## `exp` -/

def bsq (S : ℕ) (b : Ball) : Ball := bmul S b b

/-- ball for `exp (-(y/d))`, `y d : ℕ` -/
def bexpNeg (S n k : ℕ) (y d : ℕ) : Ball :=
  if y ≤ d * 2 ^ k then
    (bsq S)^[k] (bwiden (bexpT S (bofFrac S (-(y : ℤ)) (d * 2 ^ k)) n 0) (remB S n))
  else (0, S)

lemma mem_bsq_iter {S : ℕ} (hS : 0 < S) (k : ℕ) {x : ℝ} {b : Ball} (h : Mem S (Real.exp x) b) :
    Mem S (Real.exp (2 ^ k * x)) ((bsq S)^[k] b) := by
  induction k generalizing x b with
  | zero => simpa using h
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    have h2 : Mem S (Real.exp (2 * x)) (bsq S b) := by
      rw [two_mul, Real.exp_add]; exact mem_bmul hS h h
    have := ih h2
    rwa [show (2 : ℝ) ^ k * (2 * x) = 2 ^ (k + 1) * x by ring] at this

theorem mem_bexpNeg {S n : ℕ} (hS : 0 < S) (hn : 0 < n) (k y : ℕ) {d : ℕ} (hd : 0 < d) :
    Mem S (Real.exp (-((y : ℝ) / d))) (bexpNeg S n k y d) := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  unfold bexpNeg
  split_ifs with hy
  · have hdk : 0 < d * 2 ^ k := Nat.mul_pos hd (by positivity)
    set x : ℝ := ((-(y : ℤ) : ℤ) : ℝ) / ((d * 2 ^ k : ℕ) : ℝ) with hxdef
    have hx : Mem S x (bofFrac S (-(y : ℤ)) (d * 2 ^ k)) := mem_bofFrac S _ hdk
    have hx1 : |x| ≤ 1 := by
      rw [hxdef, abs_div, abs_of_pos (by exact_mod_cast hdk : (0 : ℝ) < ((d * 2 ^ k : ℕ) : ℝ)),
        div_le_one (by exact_mod_cast hdk)]
      push_cast
      rw [abs_neg, abs_of_nonneg (Nat.cast_nonneg y)]
      exact_mod_cast hy
    have hT := mem_bexpT hS hx n 0
    have hrem : |Real.exp x - tayl n 0 x| * S ≤ remB S n := by
      have h1 := Real.exp_bound hx1 hn
      rw [← tayl_zero] at h1
      have h2 := remB_spec S hn (abs_nonneg x) hx1
      calc |Real.exp x - tayl n 0 x| * S
          ≤ |x| ^ n * ((n.succ : ℝ) / (n.factorial * n)) * S :=
            mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg S)
        _ ≤ _ := h2
    have h3 := mem_bsq_iter hS k (mem_bwiden hT hrem)
    have e : (2 : ℝ) ^ k * x = -((y : ℝ) / d) := by
      rw [hxdef]; push_cast; field_simp
    rwa [e] at h3
  · have h0 : 0 < Real.exp (-((y : ℝ) / d)) := Real.exp_pos _
    have h1 : Real.exp (-((y : ℝ) / d)) ≤ 1 := by
      rw [Real.exp_le_one_iff]; have : (0 : ℝ) ≤ (y : ℝ) / d := by positivity
      linarith
    simp only [Mem]
    push_cast
    rw [sub_zero, abs_of_nonneg (by positivity)]
    have hS' : (0 : ℝ) ≤ S := Nat.cast_nonneg S
    nlinarith

/-! ## `cos`, `sin` -/

/-- angle doubling on a (cos, sin) pair of balls -/
def bdbl (S : ℕ) (cs : Ball × Ball) : Ball × Ball :=
  (bsub (bscale 2 (bmul S cs.1 cs.1)) (bone S), bscale 2 (bmul S cs.2 cs.1))

/-- balls for `(cos (a/d), sin (a/d))`, `a : ℤ`, `d : ℕ` -/
def bcossin (S n k : ℕ) (a : ℤ) (d : ℕ) : Ball × Ball :=
  if iabs a ≤ d * 2 ^ k then
    let r := btrigT S (bofFrac S a (d * 2 ^ k)) n 0
    (bdbl S)^[k] (bwiden r.1 (remB S n), bwiden r.2 (remB S n))
  else ((0, S), (0, S))

lemma mem_bdbl_iter {S : ℕ} (hS : 0 < S) (k : ℕ) {x : ℝ} {cs : Ball × Ball}
    (h : Mem S (Real.cos x) cs.1 ∧ Mem S (Real.sin x) cs.2) :
    Mem S (Real.cos (2 ^ k * x)) ((bdbl S)^[k] cs).1 ∧
    Mem S (Real.sin (2 ^ k * x)) ((bdbl S)^[k] cs).2 := by
  induction k generalizing x cs with
  | zero => simpa using h
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    have h2 : Mem S (Real.cos (2 * x)) (bdbl S cs).1 ∧ Mem S (Real.sin (2 * x)) (bdbl S cs).2 := by
      constructor
      · rw [Real.cos_two_mul]
        have := mem_bsub (mem_bscale 2 (mem_bmul hS h.1 h.1)) (mem_bone S)
        simp only [bdbl]
        convert this using 1
        push_cast; ring
      · rw [Real.sin_two_mul]
        have := mem_bscale 2 (mem_bmul hS h.2 h.1)
        simp only [bdbl]
        convert this using 1
        push_cast; ring
    have := ih h2
    rwa [show (2 : ℝ) ^ k * (2 * x) = 2 ^ (k + 1) * x by ring] at this

lemma mem_trivial_of_abs_le_one {S : ℕ} {x : ℝ} (hx : |x| ≤ 1) : Mem S x ((0 : ℤ), (S : ℤ)) := by
  simp only [Mem]
  push_cast
  rw [sub_zero, abs_mul, abs_of_nonneg (Nat.cast_nonneg S : (0 : ℝ) ≤ S)]
  exact mul_le_of_le_one_left (Nat.cast_nonneg S) hx

theorem mem_bcossin {S n : ℕ} (hS : 0 < S) (hn : 0 < n) (k : ℕ) (a : ℤ) {d : ℕ} (hd : 0 < d) :
    Mem S (Real.cos ((a : ℝ) / d)) (bcossin S n k a d).1 ∧
    Mem S (Real.sin ((a : ℝ) / d)) (bcossin S n k a d).2 := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  unfold bcossin
  split_ifs with hy
  · have hdk : 0 < d * 2 ^ k := Nat.mul_pos hd (by positivity)
    set x : ℝ := (a : ℝ) / ((d * 2 ^ k : ℕ) : ℝ) with hxdef
    have hx : Mem S x (bofFrac S a (d * 2 ^ k)) := mem_bofFrac S _ hdk
    have hx1 : |x| ≤ 1 := by
      rw [hxdef, abs_div, abs_of_pos (by exact_mod_cast hdk : (0 : ℝ) < ((d * 2 ^ k : ℕ) : ℝ)),
        div_le_one (by exact_mod_cast hdk), ← iabs_cast]
      exact_mod_cast hy
    obtain ⟨hT1, hT2⟩ := mem_btrigT hS hx n 0
    have hnorm : ‖(x : ℂ) * Complex.I‖ = |x| := by simp
    have hb := Complex.exp_bound (x := (x : ℂ) * Complex.I) (by rw [hnorm]; exact hx1) hn
    rw [← tayl_zero, hnorm] at hb
    have h2 := remB_spec S hn (abs_nonneg x) hx1
    have hS0 : (0 : ℝ) ≤ S := Nat.cast_nonneg S
    have e2 : (n.succ : ℝ) * (n.factorial * n : ℝ)⁻¹ = (n.succ : ℝ) / (n.factorial * n) := by
      rw [div_eq_mul_inv]
    rw [e2] at hb
    have hre : |Real.cos x - (tayl n 0 ((x : ℂ) * Complex.I)).re| * S ≤ remB S n := by
      have : Real.cos x - (tayl n 0 ((x : ℂ) * Complex.I)).re
          = (Complex.exp ((x : ℂ) * Complex.I) - tayl n 0 ((x : ℂ) * Complex.I)).re := by
        rw [Complex.sub_re, Complex.exp_ofReal_mul_I_re]
      rw [this]
      exact (mul_le_mul_of_nonneg_right ((Complex.abs_re_le_norm _).trans hb) hS0).trans h2
    have him : |Real.sin x - (tayl n 0 ((x : ℂ) * Complex.I)).im| * S ≤ remB S n := by
      have : Real.sin x - (tayl n 0 ((x : ℂ) * Complex.I)).im
          = (Complex.exp ((x : ℂ) * Complex.I) - tayl n 0 ((x : ℂ) * Complex.I)).im := by
        rw [Complex.sub_im, Complex.exp_ofReal_mul_I_im]
      rw [this]
      exact (mul_le_mul_of_nonneg_right ((Complex.abs_im_le_norm _).trans hb) hS0).trans h2
    have h3 := mem_bdbl_iter hS k (x := x)
      (cs := (bwiden (btrigT S (bofFrac S a (d * 2 ^ k)) n 0).1 (remB S n),
              bwiden (btrigT S (bofFrac S a (d * 2 ^ k)) n 0).2 (remB S n)))
      ⟨mem_bwiden hT1 hre, mem_bwiden hT2 him⟩
    have e : (2 : ℝ) ^ k * x = (a : ℝ) / d := by
      rw [hxdef]; push_cast; field_simp
    rwa [e] at h3
  · exact ⟨mem_trivial_of_abs_le_one (Real.abs_cos_le_one _),
      mem_trivial_of_abs_le_one (Real.abs_sin_le_one _)⟩

end Laue.Lower

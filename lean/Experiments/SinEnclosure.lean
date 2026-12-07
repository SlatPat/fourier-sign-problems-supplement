import Mathlib

/-!
Experiment for the certificate plan (lower certificate, soundness side).

Mathlib has no interval-arithmetic tactic for `Real.sin`; what it has is
`Complex.exp_bound : ‖x‖ ≤ 1 → ‖exp x - Σ_{m<n} x^m/m!‖ ≤ ‖x‖^n (n+1)/(n!·n)`.
From it we derive, sorry-free, Taylor enclosures of `sin` and `cos` of every order on `[-1,1]`,
and check one concrete instance with `norm_num` (rational arithmetic in the kernel).
-/

open Finset

namespace SinEnclosure

/-- coefficient pattern of the sine series: `0, 1, 0, -1, 0, 1, …` -/
def sinCoef (m : ℕ) : ℝ := if m % 4 = 1 then 1 else if m % 4 = 3 then -1 else 0

/-- coefficient pattern of the cosine series: `1, 0, -1, 0, 1, …` -/
def cosCoef (m : ℕ) : ℝ := if m % 4 = 0 then 1 else if m % 4 = 2 then -1 else 0

lemma I_pow_im (m : ℕ) : (Complex.I ^ m).im = sinCoef m := by
  have h4 : m % 4 < 4 := Nat.mod_lt _ (by norm_num)
  rw [Complex.I_pow_eq_pow_mod, sinCoef]
  interval_cases h : m % 4 <;> simp [pow_succ]

lemma I_pow_re (m : ℕ) : (Complex.I ^ m).re = cosCoef m := by
  have h4 : m % 4 < 4 := Nat.mod_lt _ (by norm_num)
  rw [Complex.I_pow_eq_pow_mod, cosCoef]
  interval_cases h : m % 4 <;> simp [pow_succ]

lemma term_eq (x : ℝ) (m : ℕ) :
    ((x : ℂ) * Complex.I) ^ m / (m.factorial : ℂ) = ((x ^ m / m.factorial : ℝ) : ℂ) * Complex.I ^ m := by
  push_cast; rw [mul_pow]; ring

/-- Taylor enclosure of `sin` on `[-1,1]`, any order `n ≥ 1`. -/
theorem sin_taylor {x : ℝ} (hx : |x| ≤ 1) {n : ℕ} (hn : 0 < n) :
    |Real.sin x - ∑ m ∈ range n, sinCoef m * x ^ m / m.factorial|
      ≤ |x| ^ n * ((n + 1) / (n.factorial * n)) := by
  have h := Complex.exp_bound (x := (x : ℂ) * Complex.I) (by simpa using hx) hn
  have him : (Complex.exp ((x : ℂ) * Complex.I)
      - ∑ m ∈ range n, ((x : ℂ) * Complex.I) ^ m / (m.factorial : ℂ)).im
      = Real.sin x - ∑ m ∈ range n, sinCoef m * x ^ m / m.factorial := by
    rw [Complex.sub_im, Complex.exp_ofReal_mul_I_im, Complex.im_sum]
    congr 1
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [term_eq, Complex.im_ofReal_mul, I_pow_im]; ring
  rw [← him]
  refine (Complex.abs_im_le_norm _).trans (h.trans (le_of_eq ?_))
  simp [div_eq_mul_inv, mul_comm]

/-- Taylor enclosure of `cos` on `[-1,1]`, any order `n ≥ 1`. -/
theorem cos_taylor {x : ℝ} (hx : |x| ≤ 1) {n : ℕ} (hn : 0 < n) :
    |Real.cos x - ∑ m ∈ range n, cosCoef m * x ^ m / m.factorial|
      ≤ |x| ^ n * ((n + 1) / (n.factorial * n)) := by
  have h := Complex.exp_bound (x := (x : ℂ) * Complex.I) (by simpa using hx) hn
  have hre : (Complex.exp ((x : ℂ) * Complex.I)
      - ∑ m ∈ range n, ((x : ℂ) * Complex.I) ^ m / (m.factorial : ℂ)).re
      = Real.cos x - ∑ m ∈ range n, cosCoef m * x ^ m / m.factorial := by
    rw [Complex.sub_re, Complex.exp_ofReal_mul_I_re, Complex.re_sum]
    congr 1
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [term_eq, Complex.re_ofReal_mul, I_pow_re]; ring
  rw [← hre]
  refine (Complex.abs_re_le_norm _).trans (h.trans (le_of_eq ?_))
  simp [div_eq_mul_inv, mul_comm]

/-- A concrete certified evaluation: `|sin(1/3) - 0.32719469679615224| ≤ 10⁻¹⁵`,
by the order-14 enclosure and `norm_num`. -/
example : |Real.sin (1 / 3) - 0.32719469679615224| ≤ 1e-15 := by
  have h := sin_taylor (x := 1 / 3) (by norm_num [abs_le]) (n := 14) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, sinCoef] at h
  norm_num [Nat.factorial] at h
  rw [abs_le] at h ⊢
  constructor <;> linarith [h.1, h.2]

end SinEnclosure

#print axioms SinEnclosure.sin_taylor
#print axioms SinEnclosure.cos_taylor

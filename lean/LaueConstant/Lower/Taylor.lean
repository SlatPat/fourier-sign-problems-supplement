import Mathlib

/-!
# Taylor's theorem for an explicit chain of derivatives

If `f 0, f 1, f 2, …` are real functions with `(f i)' = f (i+1)` everywhere and `|f K| ≤ B` on
`[m - r, m + r]`, then for `|t| ≤ r`

  `|f 0 (m + t) - Σ_{i<K} f i m · t^i / i!| ≤ B · |t|^K / K!`.

Proved by induction on `K` (monotonicity of `B t^{K+1}/(K+1)! ± remainder`), so that no
`iteratedDeriv` bookkeeping is needed.
-/

open Finset Set

namespace Laue.Lower

lemma nonneg_of_deriv_nonneg {φ φ' : ℝ → ℝ} {r : ℝ} (hφ : ∀ t, HasDerivAt φ (φ' t) t)
    (h0 : φ 0 = 0) (h' : ∀ t ∈ Icc (0 : ℝ) r, 0 ≤ φ' t) : ∀ t ∈ Icc (0 : ℝ) r, 0 ≤ φ t := by
  intro t ht
  have hmono : MonotoneOn φ (Icc (0 : ℝ) r) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 r)
      (continuous_iff_continuousAt.mpr fun x => (hφ x).continuousAt).continuousOn
      (fun x _ => (hφ x).differentiableAt.differentiableWithinAt)
      (fun x hx => by rw [(hφ x).deriv]; exact h' x (interior_subset hx))
  have := hmono (left_mem_Icc.mpr (ht.1.trans ht.2)) ht ht.1
  rwa [h0] at this

lemma hasDerivAt_taylorPoly (f : ℕ → ℝ → ℝ) (m : ℝ) (K : ℕ) (t : ℝ) :
    HasDerivAt (fun t : ℝ => ∑ i ∈ range (K + 1), f i m * t ^ i / (i.factorial : ℝ))
      (∑ i ∈ range K, f (i + 1) m * t ^ i / (i.factorial : ℝ)) t := by
  have e : (fun t : ℝ => ∑ i ∈ range (K + 1), f i m * t ^ i / (i.factorial : ℝ))
      = fun t : ℝ => (∑ i ∈ range K, f (i + 1) m * t ^ (i + 1) / ((i + 1).factorial : ℝ))
          + f 0 m := by
    funext t; rw [Finset.sum_range_succ']; simp
  rw [e]
  refine HasDerivAt.add_const _ (HasDerivAt.fun_sum fun i _ => ?_)
  have h := (((hasDerivAt_id' t).pow (i + 1)).const_mul (f (i + 1) m)).div_const
    ((i + 1).factorial : ℝ)
  convert h using 1
  have hi : ((i.factorial : ℕ) : ℝ) ≠ 0 := by exact_mod_cast i.factorial_ne_zero
  have hi1 : ((i : ℝ) + 1) ≠ 0 := by positivity
  rw [Nat.factorial_succ]; push_cast
  field_simp

/-- one-sided version (`t ∈ [0, r]`) -/
lemma taylor_chain_right (K : ℕ) : ∀ (f : ℕ → ℝ → ℝ), (∀ i u, HasDerivAt (f i) (f (i + 1) u) u) →
    ∀ (m r B : ℝ), (∀ u ∈ Icc m (m + r), |f K u| ≤ B) →
    ∀ t ∈ Icc (0 : ℝ) r,
      |f 0 (m + t) - ∑ i ∈ range K, f i m * t ^ i / (i.factorial : ℝ)|
        ≤ B * t ^ K / (K.factorial : ℝ) := by
  induction K with
  | zero =>
    intro f _ m r B hB t ht
    have := hB (m + t) ⟨by linarith [ht.1], by linarith [ht.2]⟩
    simpa using this
  | succ K ih =>
    intro f hf m r B hB t ht
    have IH := ih (fun i => f (i + 1)) (fun i u => hf (i + 1) u) m r B hB
    -- the remainder `h` and its derivative
    set h : ℝ → ℝ := fun t => f 0 (m + t) - ∑ i ∈ range (K + 1), f i m * t ^ i / (i.factorial : ℝ)
      with hh
    set h' : ℝ → ℝ := fun t => f 1 (m + t) - ∑ i ∈ range K, f (i + 1) m * t ^ i / (i.factorial : ℝ)
      with hh'
    have hder : ∀ t, HasDerivAt h (h' t) t := fun t => by
      have h1 : HasDerivAt (fun t : ℝ => f 0 (m + t)) (f 1 (m + t)) t := by
        have := (hf 0 (m + t)).comp t ((hasDerivAt_id' t).const_add m)
        simpa [Function.comp_def] using this
      exact h1.sub (hasDerivAt_taylorPoly f m K t)
    have hbound : ∀ t ∈ Icc (0 : ℝ) r, |h' t| ≤ B * t ^ K / (K.factorial : ℝ) := IH
    have h0 : h 0 = 0 := by
      simp only [hh, add_zero]
      rw [Finset.sum_range_succ']
      simp
    have hpoly : ∀ t : ℝ, HasDerivAt (fun t : ℝ => B * t ^ (K + 1) / ((K + 1).factorial : ℝ))
        (B * t ^ K / (K.factorial : ℝ)) t := fun t => by
      have h := (((hasDerivAt_id' t).pow (K + 1)).const_mul B).div_const ((K + 1).factorial : ℝ)
      convert h using 1
      have hi : ((K.factorial : ℕ) : ℝ) ≠ 0 := by exact_mod_cast K.factorial_ne_zero
      have hi1 : ((K : ℝ) + 1) ≠ 0 := by positivity
      rw [Nat.factorial_succ]; push_cast
      field_simp
    have hp := nonneg_of_deriv_nonneg (φ := fun t => B * t ^ (K + 1) / ((K + 1).factorial : ℝ) - h t)
      (φ' := fun t => B * t ^ K / (K.factorial : ℝ) - h' t) (r := r)
      (fun t => (hpoly t).sub (hder t)) (by simp [h0])
      (fun t ht => by have := (abs_le.mp (hbound t ht)).2; linarith) t ht
    have hm := nonneg_of_deriv_nonneg (φ := fun t => B * t ^ (K + 1) / ((K + 1).factorial : ℝ) + h t)
      (φ' := fun t => B * t ^ K / (K.factorial : ℝ) + h' t) (r := r)
      (fun t => (hpoly t).add (hder t)) (by simp [h0])
      (fun t ht => by have := (abs_le.mp (hbound t ht)).1; linarith) t ht
    rw [abs_le]
    constructor <;> simp only [hh] at hp hm <;> linarith

/-- **Taylor's theorem for a chain of derivatives** (two-sided). -/
theorem taylor_chain (K : ℕ) (f : ℕ → ℝ → ℝ) (hf : ∀ i u, HasDerivAt (f i) (f (i + 1) u) u)
    (m r B : ℝ) (hB : ∀ u ∈ Icc (m - r) (m + r), |f K u| ≤ B) (t : ℝ) (ht : |t| ≤ r) :
    |f 0 (m + t) - ∑ i ∈ range K, f i m * t ^ i / (i.factorial : ℝ)|
      ≤ B * |t| ^ K / (K.factorial : ℝ) := by
  rcases le_total 0 t with h0 | h0
  · rw [abs_of_nonneg h0] at ht ⊢
    exact taylor_chain_right K f hf m r B
      (fun u hu => hB u ⟨by linarith [hu.1], hu.2⟩) t ⟨h0, ht⟩
  · rw [abs_of_nonpos h0] at ht ⊢
    -- reflect: `g i u = (-1)^i f i (-u)`
    have hg : ∀ i u, HasDerivAt (fun u : ℝ => (-1 : ℝ) ^ i * f i (-u))
        ((-1 : ℝ) ^ (i + 1) * f (i + 1) (-u)) u := fun i u => by
      have h1 : HasDerivAt (fun u : ℝ => f i (-u)) (f (i + 1) (-u) * (-1)) u := by
        have := (hf i (-u)).comp u (hasDerivAt_neg u)
        simpa [Function.comp_def] using this
      have h2 := h1.const_mul ((-1 : ℝ) ^ i)
      convert h2 using 1
      ring
    have := taylor_chain_right K (fun i u => (-1 : ℝ) ^ i * f i (-u)) hg (-m) r B
      (fun u hu => by
        have h3 := hB (-u) ⟨by linarith [hu.2], by linarith [hu.1]⟩
        rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]; exact h3)
      (-t) ⟨by linarith, ht⟩
    have e1 : (-1 : ℝ) ^ 0 * f 0 (-(-m + -t)) = f 0 (m + t) := by
      rw [pow_zero, one_mul]; congr 1; ring
    have e2 : ∑ i ∈ range K, (-1 : ℝ) ^ i * f i (- -m) * (-t) ^ i / (i.factorial : ℝ)
        = ∑ i ∈ range K, f i m * t ^ i / (i.factorial : ℝ) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [neg_neg, neg_pow t i]
      have : (-1 : ℝ) ^ i * (-1) ^ i = 1 := by rw [← mul_pow]; norm_num
      linear_combination (f i m * t ^ i / (i.factorial : ℝ)) * this
    rw [e1, e2] at this
    exact this

end Laue.Lower

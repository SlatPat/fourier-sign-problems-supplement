import LaueConstant.Dual

/-! # Stage-2 interface: step functions `g = Σ_j c_j 1_{[-b_j, b_j]}`

For a symmetric step function given by its jump data `(c_j, b_j)`, the Fourier transform is
`ĝ(y) = Σ_j c_j sin(2π b_j y)/(π y)`.  Hence the numerical hypothesis of `T_main` follows from
* `g ≤ 1` (a finite check), and
* the elementary inequality `∀ y > 0, k₀ ≤ (4π²/3) y² + (Σ_j c_j sin(2π b_j y))/(π y)`,
which is exactly what the interval-arithmetic verifier `verify_dual.py` certifies.
No integrals or Fourier transforms remain in the hypotheses of `laueConstant_ge_of_steps`. -/

open MeasureTheory Real Set

namespace Laue

/-- The symmetric step function `x ↦ Σ_j c_j · 1_{[-b_j, b_j]}(x)` with jump data `L = [(c_j, b_j)]`. -/
noncomputable def steps (L : List (ℝ × ℝ)) : ℝ → ℝ :=
  fun x => (L.map fun cb => cb.1 * box cb.2 x).sum

lemma steps_cons (a : ℝ × ℝ) (L : List (ℝ × ℝ)) :
    steps (a :: L) = fun x => a.1 * box a.2 x + steps L x := by
  funext x; simp [steps]

lemma integrable_steps (L : List (ℝ × ℝ)) : Integrable (steps L) := by
  induction L with
  | nil =>
    have : steps [] = fun _ => (0 : ℝ) := by funext x; simp [steps]
    rw [this]; exact integrable_zero _ _ _
  | cons a L ih =>
    rw [steps_cons]; exact ((integrable_box a.2).const_mul a.1).add ih

lemma integrable_cos_mul {f : ℝ → ℝ} (hf : Integrable f) (y : ℝ) :
    Integrable (fun v => Real.cos (2 * π * v * y) * f v) :=
  hf.bdd_mul (c := 1) (by fun_prop)
    (Filter.Eventually.of_forall fun v => by simpa using Real.abs_cos_le_one _)

lemma ftRe_add {f g : ℝ → ℝ} (hf : Integrable f) (hg : Integrable g) (y : ℝ) :
    ftRe (fun x => f x + g x) y = ftRe f y + ftRe g y := by
  have hfg : Integrable (fun x => f x + g x) := hf.add hg
  rw [ftRe_eq_integral_cos hfg, ftRe_eq_integral_cos hf, ftRe_eq_integral_cos hg,
    ← integral_add (integrable_cos_mul hf y) (integrable_cos_mul hg y)]
  congr 1; ext v; ring

lemma ftRe_const_mul {f : ℝ → ℝ} (hf : Integrable f) (c y : ℝ) :
    ftRe (fun x => c * f x) y = c * ftRe f y := by
  have hcf : Integrable (fun x => c * f x) := hf.const_mul c
  rw [ftRe_eq_integral_cos hcf, ftRe_eq_integral_cos hf, ← integral_const_mul]
  congr 1; ext v; ring

/-- `ĝ(y) = (Σ_j c_j sin(2π b_j y)) / (π y)` for `y ≠ 0`. -/
theorem ftRe_steps (L : List (ℝ × ℝ)) (hb : ∀ cb ∈ L, 0 ≤ cb.2) {y : ℝ} (hy : y ≠ 0) :
    ftRe (steps L) y = (L.map fun cb => cb.1 * Real.sin (2 * π * cb.2 * y)).sum / (π * y) := by
  induction L with
  | nil =>
    have : steps [] = fun _ => (0 : ℝ) := by funext x; simp [steps]
    have hz : Integrable (fun _ : ℝ => (0 : ℝ)) := integrable_zero _ _ _
    rw [this, ftRe_eq_integral_cos hz]; simp
  | cons a L ih =>
    have hb' : ∀ cb ∈ L, 0 ≤ cb.2 := fun cb h => hb cb (List.mem_cons_of_mem _ h)
    rw [steps_cons, ftRe_add ((integrable_box a.2).const_mul a.1) (integrable_steps L),
      ftRe_const_mul (integrable_box a.2), ftRe_box (hb a List.mem_cons_self) hy, ih hb']
    simp only [List.map_cons, List.sum_cons]
    ring

/-- `ĝ(0) = ∫ g = Σ_j 2 c_j b_j`. -/
theorem ftRe_steps_zero (L : List (ℝ × ℝ)) (hb : ∀ cb ∈ L, 0 ≤ cb.2) :
    ftRe (steps L) 0 = (L.map fun cb => 2 * cb.1 * cb.2).sum := by
  induction L with
  | nil =>
    have : steps [] = fun _ => (0 : ℝ) := by funext x; simp [steps]
    rw [this, Laue.ftRe_zero]; simp
  | cons a L ih =>
    have hb' : ∀ cb ∈ L, 0 ≤ cb.2 := fun cb h => hb cb (List.mem_cons_of_mem _ h)
    rw [steps_cons, ftRe_add ((integrable_box a.2).const_mul a.1) (integrable_steps L),
      ftRe_const_mul (integrable_box a.2), Laue.ftRe_zero, integral_box (hb a List.mem_cons_self),
      ih hb']
    simp only [List.map_cons, List.sum_cons]
    ring

/-- **Reduction of the numerical hypothesis to an elementary inequality.**
If `g = Σ_j c_j 1_{[-b_j,b_j]}` (with `b_j ≥ 0`) satisfies `g ≤ 1`, `k₀ ≤ ∫ g`, and
`k₀ ≤ (4π²/3) y² + (Σ_j c_j sin(2π b_j y))/(π y)` for all `y > 0`, then `KappaBound k₀`. -/
theorem kappaBound_of_steps {k₀ : ℝ} (L : List (ℝ × ℝ)) (hb : ∀ cb ∈ L, 0 ≤ cb.2)
    (hle : ∀ x, steps L x ≤ 1)
    (h0 : k₀ ≤ (L.map fun cb => 2 * cb.1 * cb.2).sum)
    (hpos : ∀ y : ℝ, 0 < y → k₀ ≤ 4 * π ^ 2 / 3 * y ^ 2
      + (L.map fun cb => cb.1 * Real.sin (2 * π * cb.2 * y)).sum / (π * y)) :
    KappaBound k₀ := by
  refine kappaBound_of_dual (integrable_steps L) hle ?_
  intro y
  wlog hy : 0 ≤ y generalizing y
  · have := this (-y) (by linarith)
    rwa [ftRe_neg, neg_sq] at this
  rcases hy.eq_or_lt with rfl | hy
  · rw [ftRe_steps_zero L hb]; simpa using h0
  · rw [ftRe_steps L hb hy.ne']; exact hpos y hy

/-- **Stage-2 target, fully explicit.**  If some finite jump list `L = [(c_j, b_j)]`, `b_j ≥ 0`,
satisfies `Σ_j c_j 1_{[-b_j,b_j]} ≤ 1`, `2.3382059 ≤ Σ_j 2 c_j b_j`, and
`2.3382059 ≤ (4π²/3) y² + (Σ_j c_j sin(2π b_j y))/(π y)` for all `y > 0`,
then Laue's constant is at least `0.817658`. -/
theorem laueConstant_ge_of_steps (L : List (ℝ × ℝ)) (hb : ∀ cb ∈ L, 0 ≤ cb.2)
    (hle : ∀ x, steps L x ≤ 1)
    (h0 : (23382059 / 10000000 : ℝ) ≤ (L.map fun cb => 2 * cb.1 * cb.2).sum)
    (hpos : ∀ y : ℝ, 0 < y → (23382059 / 10000000 : ℝ) ≤ 4 * π ^ 2 / 3 * y ^ 2
      + (L.map fun cb => cb.1 * Real.sin (2 * π * cb.2 * y)).sum / (π * y)) :
    (817658 / 1000000 : ℝ) ≤ laueConstant :=
  laueConstant_ge (kappaBound_of_steps L hb hle h0 hpos)

end Laue

import LaueConstant.Decoupling
import LaueConstant.Scaling
import LaueConstant.Gaussian

/-! # The conditional lower bound for Laue's constant. -/

open MeasureTheory Real

namespace Laue

/-- From `κ ≥ k₀ ≥ 0` to `λ(p) ≥ 4k₀⁶/(81π²)` for every `p` in the Laue class. -/
theorem laue_ge_of_kappaBound (k₀ : ℝ) (hk : 0 ≤ k₀) (hκ : KappaBound k₀)
    (p : ℝ → ℝ) (hp : LaueAdmissible p) : 4 * k₀ ^ 6 / (81 * π ^ 2) ≤ laue p := by
  have hπ : 0 < π := Real.pi_pos
  have h1 := T_scaling k₀ hκ p hp.admissible
  have h2 := T_scaling k₀ hκ (adjoint p) hp.adjoint_admissible
  have hK : 0 ≤ k₀ ^ 3 / (9 * π ^ 2) := by positivity
  rw [hp.admissible.laue_eq_c_mul_c]
  have h3 : k₀ ^ 3 / (9 * π ^ 2) * (k₀ ^ 3 / (9 * π ^ 2)) ≤ c p * c (adjoint p) :=
    mul_le_mul h1 h2 hK (hK.trans h1)
  have h4 : 4 * k₀ ^ 6 / (81 * π ^ 2)
      = 4 * π ^ 2 * (k₀ ^ 3 / (9 * π ^ 2) * (k₀ ^ 3 / (9 * π ^ 2))) := by
    field_simp; ring
  have h5 : (0 : ℝ) ≤ 4 * π ^ 2 := by positivity
  calc 4 * k₀ ^ 6 / (81 * π ^ 2)
      = 4 * π ^ 2 * (k₀ ^ 3 / (9 * π ^ 2) * (k₀ ^ 3 / (9 * π ^ 2))) := h4
    _ ≤ 4 * π ^ 2 * (c p * c (adjoint p)) := mul_le_mul_of_nonneg_left h3 h5
    _ = 4 * π ^ 2 * c p * c (adjoint p) := by ring

/-- The purely numerical step: `4·(2.3382059)⁶/(81π²) ≥ 0.817658`. -/
lemma numeric_bound :
    (817658 / 1000000 : ℝ) ≤ 4 * (23382059 / 10000000 : ℝ) ^ 6 / (81 * π ^ 2) := by
  have hπ : 0 < π := Real.pi_pos
  have h1 : π ^ 2 < (3.14159265358979323847 : ℝ) ^ 2 :=
    pow_lt_pow_left₀ Real.pi_lt_d20 hπ.le (by norm_num)
  rw [le_div_iff₀ (by positivity)]
  have h2 : (817658 / 1000000 : ℝ) * (81 * (3.14159265358979323847 : ℝ) ^ 2)
      ≤ 4 * (23382059 / 10000000 : ℝ) ^ 6 := by norm_num
  nlinarith [h1, h2]

/-- Sharpness of the numerical step: `4·(2.3382059)⁶/(81π²) < 0.817659`, so the decoupling
argument cannot give more than `0.817659` from the hypothesis `κ ≥ 2.3382059`. -/
lemma numeric_bound_sharp :
    4 * (23382059 / 10000000 : ℝ) ^ 6 / (81 * π ^ 2) < (817659 / 1000000 : ℝ) := by
  have hπ : 0 < π := Real.pi_pos
  have h1 : (3.14159265358979323846 : ℝ) ^ 2 < π ^ 2 :=
    pow_lt_pow_left₀ Real.pi_gt_d20 (by norm_num) (by norm_num)
  rw [div_lt_iff₀ (by positivity)]
  have h2 : 4 * (23382059 / 10000000 : ℝ) ^ 6
      < (817659 / 1000000 : ℝ) * (81 * (3.14159265358979323846 : ℝ) ^ 2) := by norm_num
  nlinarith [h1, h2]

/-- **T_main (conditional).**  If every `m ∈ 𝒫` satisfies
`m(0) + (4π²/3)·∫y²m(y)dy ≥ 2.3382059`, then every `p ∈ 𝒫` whose adjoint has finite variance
satisfies `λ(p) ≥ 0.817658`.  The hypothesis is exactly the statement proved by the
interval-arithmetic dual certificate (stage 2). -/
theorem T_main
    (hκ : ∀ m : ℝ → ℝ, Admissible m →
      (23382059 / 10000000 : ℝ) ≤ m 0 + 4 * π ^ 2 / 3 * secondMoment m) :
    ∀ p : ℝ → ℝ, LaueAdmissible p → (817658 / 1000000 : ℝ) ≤ laue p := fun p hp =>
  numeric_bound.trans (laue_ge_of_kappaBound _ (by norm_num) hκ p hp)

/-- The weaker round form `λ(p) ≥ 0.8176`. -/
theorem T_main_8176
    (hκ : ∀ m : ℝ → ℝ, Admissible m →
      (23382059 / 10000000 : ℝ) ≤ m 0 + 4 * π ^ 2 / 3 * secondMoment m) :
    ∀ p : ℝ → ℝ, LaueAdmissible p → (8176 / 10000 : ℝ) ≤ laue p := fun p hp =>
  le_trans (by norm_num) (T_main hκ p hp)

/-- Laue's functional is non-negative on the Laue class. -/
lemma LaueAdmissible.laue_nonneg {p : ℝ → ℝ} (hp : LaueAdmissible p) : 0 ≤ laue p := by
  rw [hp.admissible.laue_eq_c_mul_c]
  exact mul_nonneg (mul_nonneg (by positivity) hp.admissible.c_nonneg)
    hp.adjoint_admissible.c_nonneg

/-- The set of values of Laue's functional is non-empty (Gaussian) and bounded below. -/
lemma laueSet_nonempty : {l : ℝ | ∃ p, LaueAdmissible p ∧ laue p = l}.Nonempty :=
  ⟨1, gauss, gauss_laueAdmissible, laue_gauss⟩

lemma laueSet_bddBelow : BddBelow {l : ℝ | ∃ p, LaueAdmissible p ∧ laue p = l} :=
  ⟨0, by rintro l ⟨p, hp, rfl⟩; exact hp.laue_nonneg⟩

/-- Laue's constant is at most `1` (Gaussian). -/
theorem laueConstant_le_one : laueConstant ≤ 1 :=
  csInf_le laueSet_bddBelow ⟨gauss, gauss_laueAdmissible, laue_gauss⟩

/-- `Λ ≤ λ(p)` for every `p` in the Laue class. -/
theorem laueConstant_le {p : ℝ → ℝ} (hp : LaueAdmissible p) : laueConstant ≤ laue p :=
  csInf_le laueSet_bddBelow ⟨p, hp, rfl⟩

/-- **T_main for the constant.**  Under the numerical hypothesis `κ ≥ 2.3382059`,
Laue's constant satisfies `Λ ≥ 0.817658`. -/
theorem laueConstant_ge (hκ : KappaBound (23382059 / 10000000)) :
    (817658 / 1000000 : ℝ) ≤ laueConstant :=
  le_csInf laueSet_nonempty (by rintro l ⟨p, hp, rfl⟩; exact T_main hκ p hp)

/-- The decoupling bound for the constants: `Λ ≥ 4π²·(c*)²`. -/
theorem laueConstant_ge_cStar : 4 * π ^ 2 * cStar ^ 2 ≤ laueConstant := by
  have hbdd : BddBelow {l : ℝ | ∃ p, Admissible p ∧ c p = l} :=
    ⟨0, by rintro l ⟨p, hp, rfl⟩; exact hp.c_nonneg⟩
  have hc0 : 0 ≤ cStar :=
    le_csInf ⟨_, gauss, gauss_admissible, rfl⟩ (by rintro l ⟨p, hp, rfl⟩; exact hp.c_nonneg)
  refine le_csInf laueSet_nonempty ?_
  rintro l ⟨p, hp, rfl⟩
  have h1 : cStar ≤ c p := csInf_le hbdd ⟨p, hp.admissible, rfl⟩
  have h2 : cStar ≤ c (adjoint p) := csInf_le hbdd ⟨_, hp.adjoint_admissible, rfl⟩
  have h5 : (0 : ℝ) ≤ 4 * π ^ 2 := by positivity
  rw [hp.admissible.laue_eq_c_mul_c]
  calc 4 * π ^ 2 * cStar ^ 2 = 4 * π ^ 2 * (cStar * cStar) := by ring
    _ ≤ 4 * π ^ 2 * (c p * c (adjoint p)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul h1 h2 hc0 (hc0.trans h1)) h5
    _ = 4 * π ^ 2 * c p * c (adjoint p) := by ring

/-- The hypothesis `KappaBound k` is a genuine constraint: it forces `k³ ≤ 9π/2`
(test it on the Gaussian). -/
theorem KappaBound.cube_le {k : ℝ} (hκ : KappaBound k) : k ^ 3 ≤ 9 * π / 2 := by
  have hπ : 0 < π := Real.pi_pos
  have h := T_scaling k hκ gauss gauss_admissible
  rw [c_gauss, div_le_iff₀ (by positivity)] at h
  have : 1 / (2 * π) * (9 * π ^ 2) = 9 * π / 2 := by field_simp
  linarith

/-- In particular `κ ≥ 2.42` is false: the hypothesis of `T_main` cannot be replaced by an
arbitrarily strong one. -/
theorem not_kappaBound_242 : ¬ KappaBound (242 / 100) := by
  intro h
  have h1 := h.cube_le
  have h2 := Real.pi_lt_d4
  norm_num at h1
  linarith

end Laue

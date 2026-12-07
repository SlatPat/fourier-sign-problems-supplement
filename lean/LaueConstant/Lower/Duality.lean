import LaueConstant.Dual
import LaueConstant.Scaling

/-!
# Weak duality for Laue's functional (direct, two-function form)

Let `Kh : ℝ → ℝ` be integrable and continuous with `𝓕 Kh = -Kh` (in the sense `Re 𝓕 Kh = -Kh`),
and let `Kc(x) = Σ_j w_j cos(2π ξ_j x)` with `w_j ≥ 0`.  If `Kh + Kc ≤ x² - lam` on `ℝ`, then for
every `p` in the Laue class

  `lam · (1 + p(0)) ≤ ∫ x² p + ∫ y² p̂`            (`weak_duality_sum`)

(integrate the inequality against `p ≥ 0` and against `p̂ ≥ 0`; the `Kh` terms cancel by the
multiplication formula, the cosine terms are `Σ w_j p̂(ξ_j) ≥ 0` and `Σ w_j p(ξ_j) ≥ 0`).
Applying this to all dilates of `p` and optimising the dilation gives

  `lam² · p(0) ≤ (∫ x² p)(∫ y² p̂)`,  i.e.  `4π² lam² ≤ laue p`   (`laue_ge_of_dual`).
-/

open MeasureTheory Real

namespace Laue

/-- `Σ_j w_j cos(2π ξ_j x)` for a list of pairs `(w_j, ξ_j)`. -/
noncomputable def cosSum (L : List (ℝ × ℝ)) (x : ℝ) : ℝ :=
  (L.map fun a => a.1 * Real.cos (2 * π * a.2 * x)).sum

lemma cosSum_cons (a : ℝ × ℝ) (L : List (ℝ × ℝ)) (x : ℝ) :
    cosSum (a :: L) x = a.1 * Real.cos (2 * π * a.2 * x) + cosSum L x := by
  simp [cosSum]

lemma continuous_cosSum (L : List (ℝ × ℝ)) : Continuous (cosSum L) := by
  induction L with
  | nil =>
    have : cosSum [] = fun _ => (0 : ℝ) := by funext x; simp [cosSum]
    rw [this]; exact continuous_const
  | cons a L ih =>
    have : cosSum (a :: L) = fun x => a.1 * Real.cos (2 * π * a.2 * x) + cosSum L x :=
      funext (cosSum_cons a L)
    rw [this]; fun_prop

/-- `∫ (Σ_j w_j cos(2π ξ_j x)) f(x) dx = Σ_j w_j · Re f̂(ξ_j)`. -/
lemma integral_cosSum_mul (L : List (ℝ × ℝ)) {f : ℝ → ℝ} (hf : Integrable f) :
    Integrable (fun x => cosSum L x * f x) ∧
    ∫ x, cosSum L x * f x = (L.map fun a => a.1 * ftRe f a.2).sum := by
  induction L with
  | nil => simp [cosSum]
  | cons a L ih =>
    have h1 : Integrable (fun x => a.1 * (Real.cos (2 * π * x * a.2) * f x)) :=
      (integrable_cos_mul hf a.2).const_mul a.1
    have e : (fun x => cosSum (a :: L) x * f x)
        = fun x => a.1 * (Real.cos (2 * π * x * a.2) * f x) + cosSum L x * f x := by
      funext x
      rw [cosSum_cons, show 2 * π * a.2 * x = 2 * π * x * a.2 by ring]; ring
    rw [e]
    refine ⟨h1.add ih.1, ?_⟩
    rw [integral_add h1 ih.1, integral_const_mul, ih.2, ← ftRe_eq_integral_cos hf]
    simp
where
  integrable_cos_mul {f : ℝ → ℝ} (hf : Integrable f) (y : ℝ) :
      Integrable (fun v => Real.cos (2 * π * v * y) * f v) :=
    hf.bdd_mul (c := 1) (by fun_prop)
      (Filter.Eventually.of_forall fun v => by simpa using Real.abs_cos_le_one _)

/-- One half of weak duality: integrate `Kh + Kc ≤ x² - lam` against a non-negative `f`. -/
lemma dual_one_side {Kh : ℝ → ℝ} (hKc : Continuous Kh) {C : ℝ} (hKb : ∀ x, |Kh x| ≤ C)
    (L : List (ℝ × ℝ)) {lam : ℝ} (hK : ∀ x, Kh x + cosSum L x ≤ x ^ 2 - lam)
    {f : ℝ → ℝ} (hf : Integrable f) (hf0 : ∀ x, 0 ≤ f x) (hf2 : Integrable fun x => x ^ 2 * f x) :
    lam * (∫ x, f x) + (∫ x, Kh x * f x) + (L.map fun a => a.1 * ftRe f a.2).sum
      ≤ ∫ x, x ^ 2 * f x := by
  have hint1 : Integrable (fun x => Kh x * f x) :=
    hf.bdd_mul hKc.aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => by simpa using hKb x)
  obtain ⟨hint2, hval⟩ := integral_cosSum_mul L hf
  have hint0 : Integrable (fun x => lam * f x) := hf.const_mul lam
  have hint01 : Integrable (fun x => lam * f x + Kh x * f x) := hint0.add hint1
  have h3 : ∫ x, (lam * f x + Kh x * f x + cosSum L x * f x) ≤ ∫ x, x ^ 2 * f x :=
    integral_mono (hint01.add hint2) hf2 fun x => by
      have := mul_le_mul_of_nonneg_right (hK x) (hf0 x)
      simp only; nlinarith
  rw [integral_add hint01 hint2, integral_add hint0 hint1, integral_const_mul, hval] at h3
  exact h3

/-- **Weak duality, sum form.** -/
theorem weak_duality_sum {Kh : ℝ → ℝ} (hKi : Integrable Kh) (hKc : Continuous Kh)
    (hKft : ∀ y, ftRe Kh y = -Kh y) (L : List (ℝ × ℝ)) (hL : ∀ a ∈ L, 0 ≤ a.1) {lam : ℝ}
    (hK : ∀ x, Kh x + cosSum L x ≤ x ^ 2 - lam) {p : ℝ → ℝ} (hp : LaueAdmissible p) :
    lam * (1 + p 0) ≤ secondMoment p + secondMoment (ftRe p) := by
  have ha := hp.admissible
  have hKb : ∀ x, |Kh x| ≤ ∫ v, |Kh v| := fun x => by
    have := abs_ftRe_le Kh x
    rwa [hKft, abs_neg] at this
  have h1 := dual_one_side hKc hKb L hK ha.integrable ha.nonneg ha.integrable_sq_mul
  have h2 := dual_one_side hKc hKb L hK ha.integrable_ftRe ha.ftRe_nonneg hp.integrable_sq_mul_ft
  rw [ha.integral_eq_one] at h1
  rw [ha.integral_ftRe, ha.ftRe_ftRe] at h2
  -- the `Kh` terms cancel
  have hmul : ∫ y, ftRe Kh y * p y = ∫ x, Kh x * ftRe p x := integral_ftRe_mul hKi ha.integrable
  have hcancel : (∫ x, Kh x * ftRe p x) = -∫ x, Kh x * p x := by
    rw [← hmul, ← integral_neg]
    congr 1; ext y; rw [hKft]; ring
  -- the cosine terms are non-negative
  have hs1 : 0 ≤ (L.map fun a => a.1 * ftRe p a.2).sum :=
    List.sum_nonneg fun x hx => by
      obtain ⟨a, haL, rfl⟩ := List.mem_map.mp hx
      exact mul_nonneg (hL a haL) (ha.ftRe_nonneg _)
  have hs2 : 0 ≤ (L.map fun a => a.1 * p a.2).sum :=
    List.sum_nonneg fun x hx => by
      obtain ⟨a, haL, rfl⟩ := List.mem_map.mp hx
      exact mul_nonneg (hL a haL) (ha.nonneg _)
  unfold secondMoment
  rw [hcancel] at h2
  linarith

/-- The class of `p ∈ 𝒫` with finite adjoint variance is closed under dilations. -/
theorem LaueAdmissible.dilate {p : ℝ → ℝ} (hp : LaueAdmissible p) {s : ℝ} (hs : 0 < s) :
    LaueAdmissible (dilate s p) := by
  refine ⟨hp.admissible.dilate_admissible hs, ?_⟩
  have hft : ftRe (Laue.dilate s p) = fun y => ftRe p (y / s) := by
    funext y; simp only [ftRe, ft_dilate p hs]
  rw [hft]
  have := (hp.integrable_sq_mul_ft.comp_div hs.ne').const_mul (s ^ 2)
  refine this.congr (Filter.Eventually.of_forall fun y => ?_)
  simp only; field_simp

/-- `∫ y² (p_s)^(y) dy = s³ ∫ y² p̂(y) dy`. -/
lemma secondMoment_ftRe_dilate (p : ℝ → ℝ) {s : ℝ} (hs : 0 < s) :
    secondMoment (ftRe (dilate s p)) = s ^ 3 * secondMoment (ftRe p) := by
  have hft : ftRe (Laue.dilate s p) = fun y => ftRe p (y / s) := by
    funext y; simp only [ftRe, ft_dilate p hs]
  rw [hft]
  unfold secondMoment
  have key := Measure.integral_comp_div (fun u : ℝ => u ^ 2 * ftRe p u) s
  rw [abs_of_pos hs, smul_eq_mul] at key
  have h2 : (∫ y : ℝ, y ^ 2 * ftRe p (y / s)) = s ^ 2 * ∫ y : ℝ, (y / s) ^ 2 * ftRe p (y / s) := by
    rw [← integral_const_mul]
    congr 1; ext y; field_simp
  rw [h2, key]; ring

/-- Elementary optimisation in the dilation parameter. -/
lemma mul_ge_of_forall_scale {A B F lam : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hF : 0 < F)
    (hlam : 0 ≤ lam) (H : ∀ s : ℝ, 0 < s → lam * (1 + s * F) ≤ A / s ^ 2 + s ^ 3 * B) :
    lam ^ 2 * F ≤ A * B := by
  rcases hlam.eq_or_lt with rfl | hlam
  · simpa using mul_nonneg hA hB
  rcases hB.eq_or_lt with hB0 | hBpos
  · -- `B = 0`: `lam·s² ≤ A` for all `s`, impossible for `lam > 0`
    exfalso
    have hs : (0 : ℝ) < Real.sqrt (A / lam) + 1 := by positivity
    have h := H _ hs
    rw [← hB0, mul_zero, add_zero, le_div_iff₀ (by positivity)] at h
    have h1 : A / lam ≤ (Real.sqrt (A / lam) + 1) ^ 2 := by
      have := Real.sq_sqrt (show 0 ≤ A / lam by positivity)
      nlinarith [Real.sqrt_nonneg (A / lam)]
    have h2 : A ≤ lam * (Real.sqrt (A / lam) + 1) ^ 2 := by
      rw [div_le_iff₀ hlam] at h1; linarith
    have h3 : (0 : ℝ) < lam * ((Real.sqrt (A / lam) + 1) * F) * (Real.sqrt (A / lam) + 1) ^ 2 := by
      positivity
    nlinarith [sq_nonneg (Real.sqrt (A / lam) + 1)]
  rcases hA.eq_or_lt with hA0 | hApos
  · -- `A = 0`: `lam ≤ s³ B` for all `s`
    exfalso
    have hs : (0 : ℝ) < min 1 (lam / (2 * B)) := lt_min one_pos (by positivity)
    have h := H _ hs
    rw [← hA0, zero_div, zero_add] at h
    set s := min 1 (lam / (2 * B)) with hsdef
    have hs1 : s ≤ 1 := min_le_left _ _
    have hs2 : s ≤ lam / (2 * B) := min_le_right _ _
    have h4 : s ^ 3 ≤ s := by
      have : s ^ 2 ≤ 1 := by nlinarith
      nlinarith
    have h5 : s * B ≤ lam / 2 := by
      have := mul_le_mul_of_nonneg_right hs2 hBpos.le
      have e : lam / (2 * B) * B = lam / 2 := by field_simp
      linarith
    have h6 : s ^ 3 * B ≤ s * B := mul_le_mul_of_nonneg_right h4 hBpos.le
    have h7 : 0 < lam * (s * F) := by positivity
    nlinarith
  · -- `A, B > 0`: take `s⁵ = A/B`
    set t : ℝ := A / B with ht
    have htpos : 0 < t := by positivity
    set s : ℝ := t ^ ((5 : ℕ)⁻¹ : ℝ) with hsdef
    have hspos : 0 < s := Real.rpow_pos_of_pos htpos _
    have hs5 : s ^ 5 = t := Real.rpow_inv_natCast_pow htpos.le (by norm_num)
    have h := H s hspos
    have hA' : A = s ^ 5 * B := by rw [hs5, ht]; field_simp
    have hval : A / s ^ 2 + s ^ 3 * B = 2 * (s ^ 3 * B) := by
      rw [hA']; field_simp; ring
    rw [hval] at h
    -- `(2 s³ B)² ≥ lam² (1 + sF)² ≥ 4 lam² s F`
    have h1 : 0 ≤ lam * (1 + s * F) := by positivity
    have h2 : (lam * (1 + s * F)) ^ 2 ≤ (2 * (s ^ 3 * B)) ^ 2 := pow_le_pow_left₀ h1 h 2
    have h3 : 4 * lam ^ 2 * (s * F) ≤ (lam * (1 + s * F)) ^ 2 := by
      nlinarith [sq_nonneg (lam * (1 - s * F))]
    have h4 : lam ^ 2 * F * s ≤ s ^ 5 * B * B * s := by nlinarith
    rw [hA']
    exact le_of_mul_le_mul_right h4 hspos

/-- **Weak duality, product form**: `lam² · p(0) ≤ (∫ x² p)(∫ y² p̂)`. -/
theorem weak_duality_mul {Kh : ℝ → ℝ} (hKi : Integrable Kh) (hKc : Continuous Kh)
    (hKft : ∀ y, ftRe Kh y = -Kh y) (L : List (ℝ × ℝ)) (hL : ∀ a ∈ L, 0 ≤ a.1) {lam : ℝ}
    (hlam : 0 ≤ lam) (hK : ∀ x, Kh x + cosSum L x ≤ x ^ 2 - lam) {p : ℝ → ℝ}
    (hp : LaueAdmissible p) :
    lam ^ 2 * p 0 ≤ secondMoment p * secondMoment (ftRe p) := by
  have ha := hp.admissible
  have hB : 0 ≤ secondMoment (ftRe p) :=
    integral_nonneg fun x => mul_nonneg (sq_nonneg x) (ha.ftRe_nonneg x)
  refine mul_ge_of_forall_scale ha.secondMoment_nonneg hB ha.pos_zero hlam fun s hs => ?_
  have h := weak_duality_sum hKi hKc hKft L hL hK (hp.dilate hs)
  rwa [dilate_zero, secondMoment_dilate p hs, secondMoment_ftRe_dilate p hs] at h

/-- **Dual certificates bound Laue's functional**: if `Kh` is anti-self-dual, the weights are
non-negative and `Kh + Kc ≤ x² - lam` with `lam ≥ 0`, then `4π² lam² ≤ λ(p)` on the Laue class. -/
theorem laue_ge_of_dual {Kh : ℝ → ℝ} (hKi : Integrable Kh) (hKc : Continuous Kh)
    (hKft : ∀ y, ftRe Kh y = -Kh y) (L : List (ℝ × ℝ)) (hL : ∀ a ∈ L, 0 ≤ a.1) {lam : ℝ}
    (hlam : 0 ≤ lam) (hK : ∀ x, Kh x + cosSum L x ≤ x ^ 2 - lam) {p : ℝ → ℝ}
    (hp : LaueAdmissible p) : 4 * π ^ 2 * lam ^ 2 ≤ laue p := by
  have ha := hp.admissible
  have hp0 := ha.pos_zero
  have h := weak_duality_mul hKi hKc hKft L hL hlam hK hp
  rw [ha.laue_eq, le_div_iff₀ hp0]
  have hπ : (0 : ℝ) ≤ 4 * π ^ 2 := by positivity
  nlinarith [mul_le_mul_of_nonneg_left h hπ]

end Laue

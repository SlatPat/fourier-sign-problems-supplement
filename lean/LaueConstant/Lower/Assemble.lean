import LaueConstant.Lower.Checker
import LaueConstant.Lower.Duality
import LaueConstant.Main

/-!
# From a checked certificate to a lower bound for Laue's constant

If the integer data `C` pass the finite checks (`certOK`, `tailOK`, and `G ≥ 0` on `[0, U)` from
`checkCells`), then `G ≥ 0` on all of `ℝ`, and the function

  `K(x) = (1/2π)·[ (Z(√(2π)x)/D)·e^{-πx²} + Σ_j w_j cos(η_j √(2π) x) ]`

is a dual certificate in the sense of `Laue.laue_ge_of_dual` with `lam = ρ/(2π)`; hence
`ρ² ≤ λ(p)` for every `p` in the Laue class and `ρ² ≤ Λ`.
-/

open Real

namespace Laue.Lower

variable (C : Cert) (P : Params)

/-- the tail test: `deg Z ≤ U²` and `(|Z|(U)/D)·e^{-U²/2} + Σ|w_j| + ρ ≤ U²` -/
def tailOK (U : ℕ) : Bool :=
  let hz := hornerZ U 1 (C.Z.map iabs)
  decide (0 < U) && decide (C.Z.length ≤ U ^ 2 + 1) &&
  decide ((hz.1 : ℚ) / ((hz.2 * C.D : ℕ) : ℚ) * bhi P.S (bexpNeg P.S P.n P.k (U ^ 2) 2)
      + (((C.nodes.map fun p => iabs p.1).sum : ℤ) : ℚ) / (C.Dw : ℚ)
      + (C.rn : ℚ) / (C.rd : ℚ) ≤ (U : ℚ) ^ 2)

/-- sanity conditions on the certificate data: positive denominators, `ρ ≥ 0`, non-negative
cosine weights, `Z` even -/
def certOK : Bool :=
  decide (0 < C.D) && decide (0 < C.Dw) && decide (0 < C.De) && decide (0 < C.rd) &&
  decide (0 ≤ C.rn) && C.nodes.all (fun p => decide (0 ≤ p.1)) && evenL C.Z

def paramsOK : Bool := decide (0 < P.S) && decide (0 < P.n) && decide (0 < P.g)

variable {C P}

lemma pos_of_ok (hC : certOK C = true) (hP : paramsOK P = true) : Pos C P := by
  simp only [certOK, paramsOK, Bool.and_eq_true, decide_eq_true_eq] at hC hP
  obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, -⟩, -⟩, -⟩ := hC
  obtain ⟨⟨p1, p2⟩, p3⟩ := hP
  exact ⟨p1, p2, p3, h1, h2, h3, h4⟩

theorem tailOK_sound (h : Pos C P) {U : ℕ} (hok : tailOK C P U = true) {u : ℝ}
    (hu : (U : ℝ) ≤ u) : 0 ≤ Gf C 0 u := by
  simp only [tailOK, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨hU, hdeg⟩, hq⟩ := hok
  have hU' : (0 : ℝ) < U := by exact_mod_cast hU
  have hD : (0 : ℝ) < C.D := by exact_mod_cast h.D
  have hDw : (0 : ℝ) < C.Dw := by exact_mod_cast h.Dw
  have hdeg' : ((C.Z.length : ℕ) : ℝ) ≤ (U : ℝ) ^ 2 + 1 := by exact_mod_cast hdeg
  have ht := Gf_tail C hU' hu hdeg'
  obtain ⟨hzpos, hzval⟩ := hornerZ_spec (U : ℤ) (g := 1) one_pos (C.Z.map iabs)
  have e1 : (((U : ℤ) : ℝ)) / ((1 : ℕ) : ℝ) = (U : ℝ) := by simp
  rw [e1] at hzval
  have hz' : (0 : ℝ) < (((hornerZ (U : ℤ) 1 (C.Z.map iabs)).2 : ℕ) : ℝ) := by exact_mod_cast hzpos
  have hγ := (mem_bexpNeg h.S h.n P.k (U ^ 2) (d := 2) two_pos).le_hi h.S
  have e2 : (((U ^ 2 : ℕ) : ℝ)) / ((2 : ℕ) : ℝ) = (U : ℝ) ^ 2 / 2 := by push_cast; ring
  rw [e2] at hγ
  have hev0 : 0 ≤ ev (C.Z.map iabs) (U : ℝ) :=
    (abs_nonneg _).trans (abs_ev_le C.Z (by rw [abs_of_pos hU']))
  have hsum : (C.nodes.map fun p : ℤ × ℤ => |(p.1 : ℝ) / C.Dw|).sum
      = (((C.nodes.map fun p => iabs p.1).sum : ℤ) : ℝ) / (C.Dw : ℝ) := by
    rw [Int.cast_list_sum, List.map_map, list_sum_div]
    refine congrArg List.sum (List.map_congr_left fun p _ => ?_)
    simp only [Function.comp_apply]
    rw [iabs_cast, abs_div, abs_of_pos hDw]
  rw [hsum] at ht
  generalize (C.nodes.map fun p => iabs p.1).sum = sz at hq ht
  have hq' := (Rat.cast_le (K := ℝ)).mpr hq
  push_cast at hq'
  have hg1 : ev (C.Z.map iabs) (U : ℝ) / C.D * Real.exp (-((U : ℝ) ^ 2 / 2))
      ≤ ((hornerZ (U : ℤ) 1 (C.Z.map iabs)).1 : ℝ)
          / ((((hornerZ (U : ℤ) 1 (C.Z.map iabs)).2 : ℕ) : ℝ) * C.D)
        * ((bhi P.S (bexpNeg P.S P.n P.k (U ^ 2) 2) : ℚ) : ℝ) := by
    have e : ((hornerZ (U : ℤ) 1 (C.Z.map iabs)).1 : ℝ)
          / ((((hornerZ (U : ℤ) 1 (C.Z.map iabs)).2 : ℕ) : ℝ) * C.D)
        = ev (C.Z.map iabs) (U : ℝ) / C.D := by
      rw [hzval]; field_simp
    rw [e]
    exact mul_le_mul_of_nonneg_left hγ (div_nonneg hev0 hD.le)
  unfold Cert.rho at ht
  linarith

/-- **`G ≥ 0` on the whole line** from the cell checks on `[0, U)`, the tail test and evenness. -/
theorem G_nonneg (hC : certOK C = true) (hP : paramsOK P = true) {U : ℕ}
    (htail : tailOK C P U = true)
    (hcells : ∀ u : ℝ, 0 ≤ u → u < U → 0 ≤ Gf C 0 u) (u : ℝ) : 0 ≤ Gf C 0 u := by
  have hpos := pos_of_ok hC hP
  have heven : evenL C.Z = true := by
    simp only [certOK, Bool.and_eq_true] at hC; exact hC.2
  have key : ∀ v : ℝ, 0 ≤ v → 0 ≤ Gf C 0 v := fun v hv => by
    rcases lt_or_ge v (U : ℝ) with h | h
    · exact hcells v hv h
    · exact tailOK_sound hpos htail h
  rcases le_total 0 u with h | h
  · exact key u h
  · rw [← Gf_even C heven u]; exact key (-u) (by linarith)

/-! ## the dual certificate in the `x`-variable -/

lemma cosSum_eq (L : List (ℤ × ℤ)) (Dw De : ℝ) (x : ℝ) :
    cosSum (L.map fun p : ℤ × ℤ => ((p.1 : ℝ) / Dw / (2 * π), (p.2 : ℝ) / De / s2p)) x
      = (L.map fun p : ℤ × ℤ =>
          ((p.1 : ℝ) / Dw) * ((p.2 : ℝ) / De) ^ 0 * (cs 0 ((p.2 : ℝ) / De * (s2p * x))).1).sum
        / (2 * π) := by
  have hs : s2p ≠ 0 := s2p_pos.ne'
  have hs2 := s2p_sq
  induction L with
  | nil => simp [cosSum]
  | cons p L ih =>
    rw [List.map_cons, cosSum_cons, ih, List.map_cons, List.sum_cons, add_div]
    congr 1
    have e : 2 * π * ((p.2 : ℝ) / De / s2p) * x = (p.2 : ℝ) / De * (s2p * x) := by
      rw [← hs2]; field_simp
    simp only [cs, pow_zero, mul_one]
    rw [e]; ring

/-- **A checked certificate bounds Laue's functional from below by `ρ²`.** -/
theorem laue_ge_of_cert (hC : certOK C = true) (hG : ∀ u : ℝ, 0 ≤ Gf C 0 u) {p : ℝ → ℝ}
    (hp : LaueAdmissible p) : ((C.rn : ℝ) / C.rd) ^ 2 ≤ laue p := by
  have hπ : (0 : ℝ) < π := Real.pi_pos
  simp only [certOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hC
  obtain ⟨⟨⟨⟨⟨⟨hD, hDw⟩, hDe⟩, hrd⟩, hrn⟩, hw⟩, -⟩ := hC
  have hD' : (0 : ℝ) < C.D := by exact_mod_cast hD
  have hDw' : (0 : ℝ) < C.Dw := by exact_mod_cast hDw
  have hrd' : (0 : ℝ) < C.rd := by exact_mod_cast hrd
  have hrho : 0 ≤ (C.rn : ℝ) / C.rd := div_nonneg (by exact_mod_cast hrn) hrd'.le
  -- the Hermite part
  set c : ℝ := 1 / (2 * π * C.D) with hc
  set Kh : ℝ → ℝ := fun x => c * Phi C.Z x with hKh
  have hKi : MeasureTheory.Integrable Kh := (integrable_Phi C.Z).const_mul c
  have hKc : Continuous Kh := continuous_const.mul (continuous_Phi C.Z)
  have hKft : ∀ y, ftRe Kh y = -Kh y := fun y => by
    have hz : ftRe (Phi C.Z) y = -Phi C.Z y := asd_mkZ C.ns y
    show ftRe (fun x => c * Phi C.Z x) y = -(c * Phi C.Z y)
    rw [ftRe_const_mul (integrable_Phi C.Z), hz]; ring
  -- the cosine part
  set L : List (ℝ × ℝ) :=
    C.nodes.map fun p : ℤ × ℤ => ((p.1 : ℝ) / C.Dw / (2 * π), (p.2 : ℝ) / C.De / s2p) with hL
  have hL0 : ∀ a ∈ L, 0 ≤ a.1 := fun a ha => by
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp ha
    have : (0 : ℝ) ≤ (q.1 : ℝ) := by exact_mod_cast hw q hq
    positivity
  have hK : ∀ x, Kh x + cosSum L x ≤ x ^ 2 - (C.rn : ℝ) / C.rd / (2 * π) := fun x => by
    have h := hG (s2p * x)
    have e1 : cosSum L x = cosPart C 0 (s2p * x) / (2 * π) := cosSum_eq C.nodes C.Dw C.De x
    have e2 : (s2p * x) ^ 2 = 2 * π * x ^ 2 := by rw [mul_pow, s2p_sq]
    have e3 : Real.exp (-((s2p * x) ^ 2 / 2)) = Real.exp (-π * x ^ 2) := by
      rw [e2]; congr 1; ring
    simp only [Gf, base, Function.iterate_zero, id_eq, Cert.rho] at h
    rw [e3, e2] at h
    have e4 : Kh x = (ev C.Z (s2p * x) / C.D * Real.exp (-π * x ^ 2)) / (2 * π) := by
      simp only [hKh, hc, Phi]; field_simp
    rw [e1, e4, ← add_div, div_le_iff₀ (by positivity)]
    have e5 : (x ^ 2 - (C.rn : ℝ) / C.rd / (2 * π)) * (2 * π)
        = 2 * π * x ^ 2 - (C.rn : ℝ) / C.rd := by field_simp
    rw [e5]; linarith
  have := laue_ge_of_dual hKi hKc hKft L hL0 (div_nonneg hrho (by positivity)) hK hp
  have e : 4 * π ^ 2 * ((C.rn : ℝ) / C.rd / (2 * π)) ^ 2 = ((C.rn : ℝ) / C.rd) ^ 2 := by
    field_simp; ring
  rwa [e] at this

/-- **A checked certificate bounds Laue's constant from below by `ρ²`.** -/
theorem laueConstant_ge_of_cert (hC : certOK C = true) (hG : ∀ u : ℝ, 0 ≤ Gf C 0 u) :
    ((C.rn : ℝ) / C.rd) ^ 2 ≤ laueConstant :=
  le_csInf laueSet_nonempty (by rintro l ⟨p, hp, rfl⟩; exact laue_ge_of_cert hC hG hp)

end Laue.Lower

import LaueConstant.Lower.Ball
import LaueConstant.Lower.Hermite
import LaueConstant.Lower.Taylor

/-!
# The slack function of a dual certificate and its derivative chain

For certificate data `C` (integers), in the variable `u = √(2π)·x`:

  `G(u) = u² - ρ - (Z(u)/D)·e^{-u²/2} - Σ_j w_j cos(η_j u)`,   `Z = Σ_k n_k H_{4k+2}`,
  `ρ = rn/rd`, `w_j = wn_j/Dw`, `η_j = en_j/De`.

`Gf C i` is the `i`-th derivative of `G = Gf C 0` in closed form (`hasDerivAt_Gf`).  We prove the
bound on `|Gf C (K+3)|` used for the Taylor remainder, the tail bound for large `u`, and evenness.
-/

open Real

namespace Laue.Lower

/-- Certificate data (all integers). -/
structure Cert where
  /-- common denominator of the Hermite coefficients -/
  D : ℕ
  /-- numerators of the Hermite coefficients: `c_k = ns[k]/D` multiplies `H_{4k+2}` -/
  ns : List ℤ
  /-- common denominator of the cosine weights -/
  Dw : ℕ
  /-- common denominator of the cosine frequencies -/
  De : ℕ
  /-- cosine atoms `(wn, en)`: weight `wn/Dw`, frequency `en/De` -/
  nodes : List (ℤ × ℤ)
  /-- `ρ = rn/rd` -/
  rn : ℤ
  rd : ℕ

/-- the polynomial `Z = Σ_k n_k H_{4k+2}` of the Hermite part -/
def Cert.Z (C : Cert) : List ℤ := mkZ C.ns

noncomputable def Cert.rho (C : Cert) : ℝ := (C.rn : ℝ) / C.rd

/-- derivative chain of `(cos, sin)`: `cs i = (cos^{(i)}, sin^{(i)})` -/
noncomputable def cs : ℕ → ℝ → ℝ × ℝ
  | 0, x => (Real.cos x, Real.sin x)
  | i + 1, x => (-(cs i x).2, (cs i x).1)

lemma hasDerivAt_cs (i : ℕ) (x : ℝ) :
    HasDerivAt (fun x => (cs i x).1) (cs (i + 1) x).1 x ∧
    HasDerivAt (fun x => (cs i x).2) (cs (i + 1) x).2 x := by
  induction i with
  | zero => exact ⟨Real.hasDerivAt_cos x, Real.hasDerivAt_sin x⟩
  | succ i ih => exact ⟨ih.2.neg, ih.1⟩

lemma abs_cs_le (i : ℕ) (x : ℝ) : |(cs i x).1| ≤ 1 ∧ |(cs i x).2| ≤ 1 := by
  induction i with
  | zero => exact ⟨Real.abs_cos_le_one x, Real.abs_sin_le_one x⟩
  | succ i ih => exact ⟨by simpa [cs] using ih.2, ih.1⟩

/-- derivatives of `u² - ρ` -/
noncomputable def base (C : Cert) : ℕ → ℝ → ℝ
  | 0, u => u ^ 2 - C.rho
  | 1, u => 2 * u
  | 2, _ => 2
  | _ + 3, _ => 0

lemma hasDerivAt_base (C : Cert) (i : ℕ) (u : ℝ) : HasDerivAt (base C i) (base C (i + 1) u) u := by
  match i with
  | 0 =>
    show HasDerivAt (fun u : ℝ => u ^ 2 - C.rho) (2 * u) u
    have := ((hasDerivAt_id' u).pow 2).sub_const C.rho
    simpa using this
  | 1 =>
    show HasDerivAt (fun u : ℝ => 2 * u) 2 u
    have := (hasDerivAt_id' u).const_mul (2 : ℝ)
    simpa using this
  | 2 => exact hasDerivAt_const u (2 : ℝ)
  | _ + 3 => exact hasDerivAt_const u (0 : ℝ)

/-- the cosine part of the `i`-th derivative -/
noncomputable def cosPart (C : Cert) (i : ℕ) (u : ℝ) : ℝ :=
  (C.nodes.map fun p : ℤ × ℤ =>
    ((p.1 : ℝ) / C.Dw) * ((p.2 : ℝ) / C.De) ^ i * (cs i ((p.2 : ℝ) / C.De * u)).1).sum

lemma hasDerivAt_cosList (L : List (ℤ × ℤ)) (Dw De : ℝ) (i : ℕ) (u : ℝ) :
    HasDerivAt (fun u => (L.map fun p : ℤ × ℤ =>
        ((p.1 : ℝ) / Dw) * ((p.2 : ℝ) / De) ^ i * (cs i ((p.2 : ℝ) / De * u)).1).sum)
      ((L.map fun p : ℤ × ℤ =>
        ((p.1 : ℝ) / Dw) * ((p.2 : ℝ) / De) ^ (i + 1) * (cs (i + 1) ((p.2 : ℝ) / De * u)).1).sum) u := by
  induction L with
  | nil => simpa using hasDerivAt_const u (0 : ℝ)
  | cons p L ih =>
    simp only [List.map_cons, List.sum_cons]
    have h1 : HasDerivAt (fun u : ℝ => (cs i ((p.2 : ℝ) / De * u)).1)
        ((cs (i + 1) ((p.2 : ℝ) / De * u)).1 * ((p.2 : ℝ) / De)) u := by
      have := (hasDerivAt_cs i ((p.2 : ℝ) / De * u)).1.comp u
        ((hasDerivAt_id' u).const_mul ((p.2 : ℝ) / De))
      simpa [Function.comp_def] using this
    have h2 : HasDerivAt
        (fun u : ℝ => ((p.1 : ℝ) / Dw) * ((p.2 : ℝ) / De) ^ i * (cs i ((p.2 : ℝ) / De * u)).1)
        (((p.1 : ℝ) / Dw) * ((p.2 : ℝ) / De) ^ (i + 1) * (cs (i + 1) ((p.2 : ℝ) / De * u)).1) u := by
      have := h1.const_mul (((p.1 : ℝ) / Dw) * ((p.2 : ℝ) / De) ^ i)
      convert this using 1
      ring
    exact h2.add ih

lemma hasDerivAt_gauss (P : List ℤ) (u : ℝ) :
    HasDerivAt (fun u : ℝ => ev P u * Real.exp (-(u ^ 2 / 2)))
      (ev (gd P) u * Real.exp (-(u ^ 2 / 2))) u := by
  have h2 : HasDerivAt (fun u : ℝ => Real.exp (-(u ^ 2 / 2)))
      (Real.exp (-(u ^ 2 / 2)) * (-u)) u := by
    have := ((((hasDerivAt_id' u).pow 2).div_const 2).neg).exp
    convert this using 1
    simp
  have h := (hasDerivAt_ev P u).mul h2
  convert h using 1
  rw [ev_gd]; ring

/-- the `i`-th derivative of the slack function `G = Gf C 0` -/
noncomputable def Gf (C : Cert) (i : ℕ) (u : ℝ) : ℝ :=
  base C i u - ev (gd^[i] C.Z) u / C.D * Real.exp (-(u ^ 2 / 2)) - cosPart C i u

theorem hasDerivAt_Gf (C : Cert) (i : ℕ) (u : ℝ) : HasDerivAt (Gf C i) (Gf C (i + 1) u) u := by
  have h1 := hasDerivAt_base C i u
  have h2 : HasDerivAt (fun u : ℝ => ev (gd^[i] C.Z) u / C.D * Real.exp (-(u ^ 2 / 2)))
      (ev (gd^[i + 1] C.Z) u / C.D * Real.exp (-(u ^ 2 / 2))) u := by
    have := (hasDerivAt_gauss (gd^[i] C.Z) u).div_const (C.D : ℝ)
    rw [Function.iterate_succ_apply']
    convert this using 1
    · funext u; ring
    · ring
  have h3 : HasDerivAt (cosPart C i) (cosPart C (i + 1) u) u :=
    hasDerivAt_cosList C.nodes C.Dw C.De i u
  exact (h1.sub h2).sub h3

/-! ## bounds -/

lemma abs_ev_le (l : List ℤ) {u v : ℝ} (h : |u| ≤ v) : |ev l u| ≤ ev (l.map iabs) v := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, ev_cons]
    have h0 : 0 ≤ ev (l.map iabs) v := (abs_nonneg _).trans ih
    have hv : 0 ≤ v := (abs_nonneg _).trans h
    calc |(a : ℝ) + u * ev l u| ≤ |(a : ℝ)| + |u * ev l u| := abs_add_le _ _
      _ = |(a : ℝ)| + |u| * |ev l u| := by rw [abs_mul]
      _ ≤ ((iabs a : ℤ) : ℝ) + v * ev (l.map iabs) v := by
          rw [iabs_cast]
          exact add_le_add le_rfl (mul_le_mul h ih (abs_nonneg _) hv)

lemma abs_list_sum_le {α : Type*} (L : List α) (f g : α → ℝ) (h : ∀ a ∈ L, |f a| ≤ g a) :
    |(L.map f).sum| ≤ (L.map g).sum := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (abs_add_le _ _).trans (add_le_add (h a List.mem_cons_self)
      (ih fun a' ha' => h a' (List.mem_cons_of_mem _ ha')))

/-- the bound on the `(K+3)`-rd derivative used for the Taylor remainder -/
lemma abs_Gf_le (C : Cert) (K : ℕ) {a b u : ℝ} (ha : 0 ≤ a) (hau : a ≤ u) (hub : u ≤ b) :
    |Gf C (K + 3) u| ≤ ev ((gd^[K + 3] C.Z).map iabs) b / C.D * Real.exp (-(a ^ 2 / 2))
      + (C.nodes.map fun p : ℤ × ℤ =>
          |(p.1 : ℝ) / C.Dw| * |(p.2 : ℝ) / C.De| ^ (K + 3)).sum := by
  have hu0 : 0 ≤ u := ha.trans hau
  have h1 : |ev (gd^[K + 3] C.Z) u| ≤ ev ((gd^[K + 3] C.Z).map iabs) b :=
    abs_ev_le _ (by rw [abs_of_nonneg hu0]; exact hub)
  have h2 : Real.exp (-(u ^ 2 / 2)) ≤ Real.exp (-(a ^ 2 / 2)) := by
    apply Real.exp_le_exp.mpr
    have : a ^ 2 ≤ u ^ 2 := pow_le_pow_left₀ ha hau 2
    linarith
  have h3 : |cosPart C (K + 3) u| ≤ (C.nodes.map fun p : ℤ × ℤ =>
      |(p.1 : ℝ) / C.Dw| * |(p.2 : ℝ) / C.De| ^ (K + 3)).sum := by
    refine abs_list_sum_le _ _ _ fun p _ => ?_
    rw [abs_mul, abs_mul, abs_pow]
    exact mul_le_of_le_one_right (by positivity) (abs_cs_le _ _).1
  have hD : (0 : ℝ) ≤ C.D := Nat.cast_nonneg _
  have h4 : |ev (gd^[K + 3] C.Z) u / C.D * Real.exp (-(u ^ 2 / 2))|
      ≤ ev ((gd^[K + 3] C.Z).map iabs) b / C.D * Real.exp (-(a ^ 2 / 2)) := by
    rw [abs_mul, abs_div, abs_of_nonneg hD, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul (div_le_div_of_nonneg_right h1 hD) h2 (Real.exp_pos _).le
      (div_nonneg ((abs_nonneg _).trans h1) hD)
  have e : Gf C (K + 3) u
      = -(ev (gd^[K + 3] C.Z) u / C.D * Real.exp (-(u ^ 2 / 2))) - cosPart C (K + 3) u := by
    simp [Gf, base]
  rw [e]
  calc |-(ev (gd^[K + 3] C.Z) u / C.D * Real.exp (-(u ^ 2 / 2))) - cosPart C (K + 3) u|
      ≤ |-(ev (gd^[K + 3] C.Z) u / C.D * Real.exp (-(u ^ 2 / 2)))| + |cosPart C (K + 3) u| :=
        abs_sub _ _
    _ ≤ _ := by rw [abs_neg]; exact add_le_add h4 h3

/-! ## the tail `u ≥ U` -/

lemma pow_mul_gauss_antitone {U u : ℝ} (hU : 0 < U) (hUu : U ≤ u) {j : ℕ} (hj : (j : ℝ) ≤ U ^ 2) :
    u ^ j * Real.exp (-(u ^ 2 / 2)) ≤ U ^ j * Real.exp (-(U ^ 2 / 2)) := by
  have hu : 0 < u := hU.trans_le hUu
  have h1 : u / U ≤ Real.exp (u / U - 1) := by
    have := Real.add_one_le_exp (u / U - 1); linarith
  have h2 : (u / U) ^ j ≤ Real.exp ((j : ℝ) * (u / U - 1)) := by
    rw [Real.exp_natCast_mul]
    exact pow_le_pow_left₀ (by positivity) h1 j
  have h3 : (j : ℝ) * (u / U - 1) - u ^ 2 / 2 ≤ -(U ^ 2 / 2) := by
    have e : u / U - 1 = (u - U) / U := by field_simp
    have h4 : (j : ℝ) * ((u - U) / U) ≤ U * (u - U) := by
      rw [← mul_div_assoc, div_le_iff₀ hU]
      nlinarith [mul_le_mul_of_nonneg_right hj (sub_nonneg.mpr hUu)]
    rw [e]; nlinarith [sq_nonneg (u - U)]
  calc u ^ j * Real.exp (-(u ^ 2 / 2)) = U ^ j * ((u / U) ^ j * Real.exp (-(u ^ 2 / 2))) := by
        rw [div_pow]; field_simp
    _ ≤ U ^ j * (Real.exp ((j : ℝ) * (u / U - 1)) * Real.exp (-(u ^ 2 / 2))) := by
        gcongr
    _ = U ^ j * Real.exp ((j : ℝ) * (u / U - 1) - u ^ 2 / 2) := by
        rw [← Real.exp_add]; ring_nf
    _ ≤ U ^ j * Real.exp (-(U ^ 2 / 2)) := by
        gcongr

lemma ev_abs_gauss_antitone (l : List ℤ) {U u : ℝ} (hU : 0 < U) (hUu : U ≤ u) (k : ℕ)
    (hk : ((k + l.length : ℕ) : ℝ) ≤ U ^ 2 + 1) :
    u ^ k * ev (l.map iabs) u * Real.exp (-(u ^ 2 / 2))
      ≤ U ^ k * ev (l.map iabs) U * Real.exp (-(U ^ 2 / 2)) := by
  induction l generalizing k with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, ev_cons]
    have hk1 : (k : ℝ) ≤ U ^ 2 := by
      simp only [List.length_cons] at hk; push_cast at hk
      have : (0 : ℝ) ≤ (l.length : ℝ) := Nat.cast_nonneg _
      linarith
    have h1 := pow_mul_gauss_antitone hU hUu hk1
    have h2 := ih (k + 1) (by simp only [List.length_cons] at hk; push_cast at hk ⊢; linarith)
    have ha : (0 : ℝ) ≤ ((iabs a : ℤ) : ℝ) := by rw [iabs_cast]; exact abs_nonneg _
    have h3 := mul_le_mul_of_nonneg_left h1 ha
    calc u ^ k * (((iabs a : ℤ) : ℝ) + u * ev (l.map iabs) u) * Real.exp (-(u ^ 2 / 2))
        = ((iabs a : ℤ) : ℝ) * (u ^ k * Real.exp (-(u ^ 2 / 2)))
          + u ^ (k + 1) * ev (l.map iabs) u * Real.exp (-(u ^ 2 / 2)) := by ring
      _ ≤ ((iabs a : ℤ) : ℝ) * (U ^ k * Real.exp (-(U ^ 2 / 2)))
          + U ^ (k + 1) * ev (l.map iabs) U * Real.exp (-(U ^ 2 / 2)) := add_le_add h3 h2
      _ = _ := by ring

/-- tail bound: for `u ≥ U > 0` with `deg Z ≤ U²`,
`G(u) ≥ U² - ρ - (|Z|(U)/D) e^{-U²/2} - Σ|w_j|`. -/
lemma Gf_tail (C : Cert) {U u : ℝ} (hU : 0 < U) (hUu : U ≤ u)
    (hdeg : ((C.Z.length : ℕ) : ℝ) ≤ U ^ 2 + 1) :
    U ^ 2 - C.rho - ev (C.Z.map iabs) U / C.D * Real.exp (-(U ^ 2 / 2))
      - (C.nodes.map fun p : ℤ × ℤ => |(p.1 : ℝ) / C.Dw|).sum ≤ Gf C 0 u := by
  have hu : 0 < u := hU.trans_le hUu
  have hD : (0 : ℝ) ≤ C.D := Nat.cast_nonneg _
  have h1 : |ev C.Z u| ≤ ev (C.Z.map iabs) u := abs_ev_le _ (by rw [abs_of_pos hu])
  have h2 := ev_abs_gauss_antitone C.Z hU hUu 0 (by simpa using hdeg)
  simp only [pow_zero, one_mul] at h2
  have h3 : ev C.Z u / C.D * Real.exp (-(u ^ 2 / 2))
      ≤ ev (C.Z.map iabs) U / C.D * Real.exp (-(U ^ 2 / 2)) := by
    have e1 : ev C.Z u / C.D * Real.exp (-(u ^ 2 / 2))
        ≤ ev (C.Z.map iabs) u / C.D * Real.exp (-(u ^ 2 / 2)) :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right ((le_abs_self _).trans h1) hD)
        (Real.exp_pos _).le
    have e2 : ev (C.Z.map iabs) u / C.D * Real.exp (-(u ^ 2 / 2))
        = ev (C.Z.map iabs) u * Real.exp (-(u ^ 2 / 2)) / C.D := by ring
    have e3 : ev (C.Z.map iabs) U / C.D * Real.exp (-(U ^ 2 / 2))
        = ev (C.Z.map iabs) U * Real.exp (-(U ^ 2 / 2)) / C.D := by ring
    rw [e2] at e1; rw [e3]
    exact e1.trans (div_le_div_of_nonneg_right h2 hD)
  have h4 : cosPart C 0 u ≤ (C.nodes.map fun p : ℤ × ℤ => |(p.1 : ℝ) / C.Dw|).sum := by
    refine (le_abs_self _).trans (abs_list_sum_le _ _ _ fun p _ => ?_)
    rw [pow_zero, mul_one, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (abs_cs_le _ _).1
  have h5 : U ^ 2 ≤ u ^ 2 := pow_le_pow_left₀ hU.le hUu 2
  simp only [Gf, base, Function.iterate_zero, id_eq]
  linarith

/-! ## evenness -/

/-- all odd-degree coefficients vanish -/
def evenL : List ℤ → Bool
  | [] => true
  | [_] => true
  | _ :: b :: l => (b == 0) && evenL l

theorem ev_even : ∀ (l : List ℤ), evenL l = true → ∀ u : ℝ, ev l (-u) = ev l u
  | [], _, _ => rfl
  | [_], _, _ => by simp
  | a :: b :: l, h, u => by
    simp only [evenL, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨rfl, hl⟩ := h
    simp only [ev_cons, ev_even l hl u]
    push_cast; ring

lemma cs_zero_neg (x : ℝ) : (cs 0 (-x)).1 = (cs 0 x).1 := by simp [cs]

lemma Gf_even (C : Cert) (h : evenL C.Z = true) (u : ℝ) : Gf C 0 (-u) = Gf C 0 u := by
  have h1 : cosPart C 0 (-u) = cosPart C 0 u := by
    unfold cosPart
    have e : ∀ p : ℤ × ℤ, (cs 0 ((p.2 : ℝ) / C.De * -u)).1 = (cs 0 ((p.2 : ℝ) / C.De * u)).1 :=
      fun p => by rw [mul_neg, cs_zero_neg]
    simp only [e]
  have e1 : base C 0 (-u) = base C 0 u := by
    show (-u) ^ 2 - C.rho = u ^ 2 - C.rho
    rw [neg_sq]
  have e2 : ev (gd^[0] C.Z) (-u) = ev (gd^[0] C.Z) u := ev_even C.Z h u
  have e3 : Real.exp (-((-u) ^ 2 / 2)) = Real.exp (-(u ^ 2 / 2)) := by rw [neg_sq]
  show base C 0 (-u) - ev (gd^[0] C.Z) (-u) / C.D * Real.exp (-((-u) ^ 2 / 2)) - cosPart C 0 (-u)
    = base C 0 u - ev (gd^[0] C.Z) u / C.D * Real.exp (-(u ^ 2 / 2)) - cosPart C 0 u
  rw [e1, e2, e3, h1]

end Laue.Lower

import LaueConstant.Lower.N12
import LaueConstant.Lower.N28

/-!
# Unconditional lower bounds for Laue's constant by a direct dual certificate

* `Laue.laueConstant_ge_direct     : 0.84495  ≤ Λ`   (the `N = 28` certificate: 29 Hermite functions
  `H_{4k+2}`, `k ≤ 28`, 11 cosine atoms, `ρ = 0.9192117`, `ρ² = 0.84495014941689`);
* `Laue.laueConstant_ge_direct_N12 : 0.844928 ≤ Λ`   (the `N = 12` certificate: 13 Hermite functions,
  6 cosine atoms, `ρ = 0.9192`, `ρ² = 0.84492864`).

Both are unconditional: no hypothesis, no `sorry`, no `native_decide`, no new axiom.

Proof structure (all in `LaueConstant/Lower/`):
* `Duality.lean`  — weak duality `K_h + K_c ≤ x² - lam ⟹ 4π² lam² ≤ λ(p)` (`Laue.laue_ge_of_dual`):
  integrate against `p` and `p̂`, the anti-self-dual parts cancel by the multiplication formula,
  the cosine parts are `Σ w_j p̂(ξ_j) ≥ 0`, `Σ w_j p(ξ_j) ≥ 0`; then dilate `p` and optimise.
* `Hermite.lean`  — `𝓕(H_n(√(2π)x)e^{-πx²}) = (-i)^n H_n(√(2π)y)e^{-πy²}`; so
  `K_h = (1/2πD)·Σ_k n_k H_{4k+2}(√(2π)x) e^{-πx²}` satisfies `𝓕 K_h = -K_h`.
* `Taylor.lean`, `Chain.lean`, `Ball.lean`, `Elem.lean`, `Checker.lean` — a boolean checker for
  `G(u) = u² - ρ - (Z(u)/D)e^{-u²/2} - Σ_j w_j cos(η_j u) ≥ 0` (`u = √(2π)x`; all data rational, no
  `π`), run by the kernel on integers, with soundness theorems `cellOK_sound`, `checkCells_sound`.
* `Assemble.lean` — certificate ⟹ `ρ² ≤ Λ` (`laueConstant_ge_of_cert`).
* `N12Data/N12Cells*/N12.lean`, `N28Data/N28Cells*/N28.lean` — data and kernel runs
  (`decide +kernel`).
-/

namespace Laue

/-- For the reader: the slack function `G = Gf C 0` of a certificate, written out. -/
theorem Lower.Gf_zero_eq (C : Lower.Cert) (u : ℝ) :
    Lower.Gf C 0 u = u ^ 2 - (C.rn : ℝ) / C.rd
      - Lower.ev (Lower.mkZ C.ns) u / C.D * Real.exp (-(u ^ 2 / 2))
      - (C.nodes.map fun p : ℤ × ℤ => (p.1 : ℝ) / C.Dw * Real.cos ((p.2 : ℝ) / C.De * u)).sum := by
  simp [Lower.Gf, Lower.base, Lower.cosPart, Lower.cs, Lower.Cert.rho, Lower.Cert.Z]

/-- **Unconditional**: `λ(p) ≥ 0.844928` for every `p` in the Laue class (`N = 12` certificate). -/
theorem laue_ge_direct_N12 {p : ℝ → ℝ} (hp : LaueAdmissible p) :
    (844928 / 1000000 : ℝ) ≤ laue p :=
  le_trans (by norm_num) (Lower.N12.laue_ge hp)

/-- **Unconditional lower bound for Laue's constant**: `Λ ≥ 0.844928` (`N = 12` certificate). -/
theorem laueConstant_ge_direct_N12 : (844928 / 1000000 : ℝ) ≤ laueConstant :=
  le_trans (by norm_num) Lower.N12.laueConstant_ge

/-- **Unconditional**: `λ(p) ≥ 0.84495` for every `p` in the Laue class (`N = 28` certificate). -/
theorem laue_ge_direct {p : ℝ → ℝ} (hp : LaueAdmissible p) :
    (84495 / 100000 : ℝ) ≤ laue p :=
  le_trans (by norm_num) (Lower.N28.laue_ge hp)

/-- **Unconditional lower bound for Laue's constant**: `Λ ≥ 0.84495`. -/
theorem laueConstant_ge_direct : (84495 / 100000 : ℝ) ≤ laueConstant :=
  le_trans (by norm_num) Lower.N28.laueConstant_ge

/-- The same with all the digits the `N = 28` run gives: `Λ ≥ 0.9192117² > 0.8449501494`. -/
theorem laueConstant_ge_direct_N28 : (8449501494 / 10000000000 : ℝ) ≤ laueConstant :=
  le_trans (by norm_num) Lower.N28.laueConstant_ge

end Laue

#print axioms Laue.laue_ge_of_dual
#print axioms Laue.Lower.ft_Phi_herm
#print axioms Laue.Lower.asd_mkZ
#print axioms Laue.Lower.taylor_chain
#print axioms Laue.Lower.mem_bexpNeg
#print axioms Laue.Lower.mem_bcossin
#print axioms Laue.Lower.cellOK_sound
#print axioms Laue.Lower.checkCells_sound
#print axioms Laue.Lower.tailOK_sound
#print axioms Laue.Lower.G_nonneg
#print axioms Laue.Lower.laue_ge_of_cert
#print axioms Laue.Lower.laueConstant_ge_of_cert
#print axioms Laue.Lower.N12.chunk0
#print axioms Laue.Lower.N12.G_nonneg'
#print axioms Laue.Lower.N12.laueConstant_ge
#print axioms Laue.Lower.N28.chunk0
#print axioms Laue.Lower.N28.G_nonneg'
#print axioms Laue.Lower.N28.laueConstant_ge
#print axioms Laue.laue_ge_direct_N12
#print axioms Laue.laueConstant_ge_direct_N12
#print axioms Laue.laue_ge_direct
#print axioms Laue.laueConstant_ge_direct
#print axioms Laue.laueConstant_ge_direct_N28

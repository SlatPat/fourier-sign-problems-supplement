# Supplementary material

Code and data for the paper *Duality and zero sets in Fourier sign problems: Laue's constant and the sign uncertainty principle* by Malek Abdulla.

Python verifiers need Python 3.10+ with `python-flint` (Arb ball arithmetic) and `mpmath`:

```
python3 -m venv venv && venv/bin/pip install python-flint mpmath
```

Run the verifiers **without** `-O`. They refuse to run under `-O`, because their checks are `assert` statements.

## 1. Laue's constant: certified enclosure (`laue_certificates/`)

| Command | Result | Time |
|---|---|---|
| `python cert_dual2.py cert_dual_N28.json` | Λ ≥ 0.844950238182292 | < 1 s |
| `python cert_primal.py cert_primal_N64.json` | Λ < 0.844950250269033729 | ~3 s |

**Lower bound (`cert_dual2.py`).** The certificate file gives exact rational data for a dual function. That function is a sum of Hermite functions φ_{4k+2}(√(2π)x), which are anti-self-dual, plus cosine atoms with nonnegative weights. The verifier proves g(x) = x² − λ − K(x) > 0 on ℝ using Arb Taylor models on [0, X] and an explicit tail bound.

**Upper bound (`cert_primal.py`).** The certificate file gives f(x) = e^{−πx²} Σ_{k≤64} b_k H_{4k}(√(2π)x) with rational b_k. This f equals its own Fourier transform by construction. The verifier proves f > 0 by exact root isolation of a degree-128 polynomial, then evaluates ∫x²f / f(0) exactly.

Smaller certificates are included: `cert_dual_N12.json`, `cert_dual_N24.json`, `cert_primal_N32.json`.

**Three-term certificate for Remark 4.10 (`s1_mu_hi_indep.py`).** Requires `sympy` and `mpmath`. It checks exactly that f = b₀ψ₀ + b₁ψ₄ + b₂ψ₈ with b = (14097006025543/13947554300000, −999961/968362550, 825/821915014) is positive: the quartic P(z) = Σ b_k H_{4k}(√z) has P(0) > 0, positive leading coefficient and no real root (sympy exact real-root isolation). It also checks ρ = 103001757056041479100186017551/111011329267509821044044129551, hence μ < 0.147672 and Λ < 0.860904. Run: `python s1_mu_hi_indep.py`.

**Negative controls.** `cert_dual_N12_BAD1.json` and `cert_dual_N12_BAD2.json` are deliberately invalid and must be rejected.

## 2. Independent re-verification (`laue_audit/`)

These verifiers were written separately from those in Section 1 and do not use Cramér's inequality or the Hermite recurrence.

| Script | Checks | Method |
|---|---|---|
| `cert_arb.py <cert>` | dual certificates | Arb, polynomial × Gaussian closed form with exact Taylor shift |
| `cert_arb2.py <cert>` | dual certificates | Arb, Taylor expansion with the remainder bounded by interval evaluation |
| `primal_audit.py <cert>` | primal certificates | exact Sturm chain in ℚ[z] |
| `primal_pos_arb.py <cert>` | primal certificates | Fujiwara root bound plus Arb bisection, no root finding |

## 3. Lean 4 formalisation (`lean/`)

Requires Lean `leanprover/lean4` at the version in `lean-toolchain`, and Mathlib as pinned in `lake-manifest.json`.

```
lake exe cache get && lake build
```

A build from scratch takes about 15 minutes. It is mainly the N = 64 positivity check, which runs by kernel reduction with `decide +kernel`.

**Main theorems** (all `#print axioms` give `[propext, Classical.choice, Quot.sound]`):

- `Laue.laueConstant_ge_direct_N28 : (8449501494 / 10^10 : ℝ) ≤ laueConstant`
- `Laue.laueConstant_lt_844950250269033729 : laueConstant < 844950250269033729 / 10^18`
- `Laue.laue_ge_direct`: every admissible density p has `84495/100000 ≤ laue p`
- `Laue.exists_laueAdmissible_laue_lt`

The objects are defined in `LaueConstant/Defs.lean`.

**Combined statement (`coord_audit/`).** `CoordAudit.lean` states `coord_enclosure : (84495/100000 : ℝ) ≤ laueConstant ∧ laueConstant < 84495025027/10^11` and prints the axioms of all main theorems. `run.sh` is the script used for the clean rebuild and axiom audit; `audit.log` is its log (2026-12-06; build 13 min 45 s; axioms [propext, Classical.choice, Quot.sound]). To use it, copy `coord_audit/` into the project root and run `lake env lean coord_audit/CoordAudit.lean` after `lake build`.

The directories `mutations_upper/` and `mutations_lower/` contain deliberately broken copies of the certificates, and each must fail to compile.

## 4. Sign uncertainty principle (`sign_uncertainty/scripts/`)

These are numerical evaluations of the explicit constants in the root-density theorems: `constants.py`, `check_shells.py` and `d1_const.py`. They also include identity checks on known dual measures (ℤ, E₈, and the Cohn–Gonçalves formula in d = 12). The proofs in the paper do not depend on these scripts.

## 5. Numerical data

`nodes_weights.json` contains the nodes and weights of the numerical optimal dual measure for Laue's problem. Each entry carries its precision estimate. The data are numerical, not certified, and are used only in the section on numerical observations.

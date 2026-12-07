#!/usr/bin/env python3
"""Mutation tests.  Each mutant is a single-file concatenation of the library sources with one
textual change; we run `lake env lean` on it and record whether (and where) Lean rejects it.
Usage (from the project root):  python3 mutations/run_mutations.py
The mutants are written to mutations/Mutant_<name>.lean; results to mutations/results.log."""
import subprocess, re, os, sys
ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
FILES = ["Defs", "Basic", "Decoupling", "Scaling", "Gaussian", "Main"]

def source():
    out = ["import Mathlib\n"]
    for f in FILES:
        s = open(os.path.join(ROOT, "LaueConstant", f + ".lean")).read()
        s = "\n".join(l for l in s.split("\n") if not l.startswith("import "))
        # each file goes in its own section so that its `open`s do not leak into the next file
        out.append("\n-- ======== " + f + ".lean ========\nsection File" + f + "\n" + s + "\nend File" + f + "\n")
    return "\n".join(out)

def sub(s, old, new, count=None):
    n = s.count(old)
    assert n >= 1, "pattern not found: " + old
    if count is not None: assert n == count, "pattern %r found %d times, expected %d" % (old, n, count)
    return s.replace(old, new)

MUTANTS = [
 ("M0_control", "no change (must compile)", lambda s: s),
 ("M1_conclusion_082", "conclude lambda >= 0.82 instead of 0.817658 from the same hypothesis",
  lambda s: sub(s, "(817658 / 1000000 : ℝ)", "(82 / 100 : ℝ)")),
 ("M2_drop_ft_nonneg", "drop non-negativity of the Fourier transform from the class",
  lambda s: sub(s, "ft_nonneg : ∀ y, 0 ≤ (ft p y).re", "ft_nonneg : True", 1)),
 ("M3_scaling_constant", "T_scaling with 8 pi^2 in place of 9 pi^2",
  lambda s: sub(s, "∀ m : ℝ → ℝ, Admissible m → k₀ ^ 3 / (9 * π ^ 2) ≤ c m",
                   "∀ m : ℝ → ℝ, Admissible m → k₀ ^ 3 / (8 * π ^ 2) ≤ c m", 1)),
 ("M4_decoupling_constant", "decoupling identity with 2 pi^2 in place of 4 pi^2",
  lambda s: sub(s, "    laue p = 4 * π ^ 2 * c p * c (adjoint p) := by\n  have hp0 := h.pos_zero",
                   "    laue p = 2 * π ^ 2 * c p * c (adjoint p) := by\n  have hp0 := h.pos_zero", 1)),
 ("M5_weaker_hypothesis", "hypothesis kappa >= 2.338 (instead of 2.3382059), same conclusion 0.817658",
  lambda s: sub(s, "(23382059 / 10000000 : ℝ)", "(2338 / 1000 : ℝ)")),
 ("M6_drop_ft_integrable", "drop integrability of the Fourier transform from the class",
  lambda s: sub(s, "ft_integrable : Integrable (ft p)", "ft_integrable : True", 1)),
 ("M7_no_adjoint_variance", "claim adjoint in P without the finite-adjoint-variance hypothesis",
  lambda s: sub(s, "theorem LaueAdmissible.adjoint_admissible (h : LaueAdmissible p) : Admissible (adjoint p) := by\n  have ha := h.admissible",
                   "theorem LaueAdmissible.adjoint_admissible (h : Admissible p) : Admissible (adjoint p) := by\n  have ha := h", 1)),
 ("M8_drop_density_normalisation", "drop the normalisation  int p = 1  from the class",
  lambda s: sub(s, "integral_eq_one : ∫ x, p x = 1", "integral_eq_one : True", 1)),
 ("M9_wrong_weight", "hypothesis with weight 4 pi^2/4 instead of 4 pi^2/3 (T_scaling statement only)",
  lambda s: sub(s, "    (hκ : ∀ m : ℝ → ℝ, Admissible m → k₀ ≤ m 0 + 4 * π ^ 2 / 3 * secondMoment m) :",
                   "    (hκ : ∀ m : ℝ → ℝ, Admissible m → k₀ ≤ m 0 + 4 * π ^ 2 / 4 * secondMoment m) :", 1)),
]

def decl_at(lines, ln):
    for i in range(ln - 1, -1, -1):
        m = re.match(r"\s*(?:theorem|lemma|def|noncomputable def|structure)\s+(\S+)", lines[i])
        if m: return m.group(1)
    return "?"

base = source()
log = []
only = sys.argv[1:]
for name, desc, f in MUTANTS:
    if only and name not in only: continue
    src = f(base)
    path = os.path.join(ROOT, "mutations", "Mutant_%s.lean" % name)
    open(path, "w").write(src)
    r = subprocess.run(["lake", "env", "lean", path], cwd=ROOT, capture_output=True, text=True)
    out = r.stdout + r.stderr
    errs = re.findall(r"Mutant_\S+\.lean:(\d+):(\d+): error[^\n]*: ([^\n]*)", out)
    lines = src.split("\n")
    log.append("=== %s : %s" % (name, desc))
    log.append("    lean exit code %d, %d error(s)%s" % (r.returncode, len(errs), ", contains 'sorry'" if "sorry" in out else ""))
    seen = []
    for ln, col, msg in errs:
        d = decl_at(lines, int(ln))
        if d not in seen: seen.append(d)
        log.append("      line %s (in `%s`): %s" % (ln, d, msg[:150]))
    log.append("    failing declarations, in order: " + (", ".join(seen) if seen else "(none)"))
    print("\n".join(log[-(3 + len(errs)):]), flush=True)
open(os.path.join(ROOT, "mutations", "results.log"), "w").write("\n".join(log) + "\n")

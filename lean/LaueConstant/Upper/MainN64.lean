import LaueConstant.Upper.Main
import LaueConstant.Upper.CertN64

/-!
# Unconditional upper bound from the `N = 64` certificate (Hermite degree 256)

Same pipeline as `LaueConstant/Upper/Main.lean`; the polynomial has degree 128 in `z = 2πx²`,
integer coefficients of about 19 700 bits, and a positivity certificate of 369 steps
(the minimum of the polynomial over `[0,∞)` is of order `10⁻⁴⁰` at 32 near-double zeros).
-/

namespace Laue

/-- **`N = 64` certificate**: `Λ < 0.844950250269033729`. -/
theorem laueConstant_lt_844950250269033729 :
    laueConstant < 844950250269033729 / 1000000000000000000 := laueConstant_lt_N64

/-- Short form: `Λ < 0.84495025027`. -/
theorem laueConstant_lt_84495025027 : laueConstant < 84495025027 / 100000000000 :=
  lt_trans laueConstant_lt_N64 (by norm_num)

/-- The bound is witnessed by an explicit member of the Laue class. -/
theorem exists_laueAdmissible_laue_lt_N64 :
    ∃ p : ℝ → ℝ, LaueAdmissible p ∧ laue p < 84495025027 / 100000000000 := by
  refine ⟨Upper.dens Upper.qN64, Upper.dens_qN64_laueAdmissible, ?_⟩
  rw [Upper.laue_dens_qN64, Upper.rhoN64]
  norm_num

end Laue

#print axioms Laue.laueConstant_lt_844950250269033729
#print axioms Laue.laueConstant_lt_84495025027
#print axioms Laue.exists_laueAdmissible_laue_lt_N64

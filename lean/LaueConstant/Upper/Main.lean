import LaueConstant.Upper.CertK4
import LaueConstant.Upper.CertK12
import LaueConstant.Upper.CertN32

/-!
# Unconditional upper bounds for Laue's constant

Each bound comes from an explicit Fourier-self-dual density `p(x) = q(2πx²) e^{-πx²}`
(`q` a rational polynomial), for which the following are proved in Lean and checked by the kernel:

* `q > 0` on `[0,∞)`     (reflective positivity certificate, `decide +kernel`);
* `𝓕 p = p`              (`ft_dens` + the list identity `top q = q`, `decide +kernel`);
* `∫ p = 1`, `∫ x² p = ρ/(2π)` with `ρ = Σ_k q_k (2k+1)!!` rational (`integral_dens`);
* hence `LaueAdmissible p` and `laue p = ρ²` — a rational number (`π` cancels).

No hypothesis, no `sorry`, no `native_decide`; axioms: `propext`, `Classical.choice`, `Quot.sound`.
-/

namespace Laue

/-- **T1** (Hermite degree 16, the `K = 4` certificate): `Λ < 0.8470205`. -/
theorem laueConstant_lt_8470205 : laueConstant < 8470205 / 10000000 := laueConstant_lt_K4

/-- **T2** (Hermite degree 48, the `K = 12` certificate): `Λ < 0.8449963`. -/
theorem laueConstant_lt_8449963 : laueConstant < 8449963 / 10000000 := laueConstant_lt_K12

/-- **T3** (Hermite degree 128, the `N = 32` certificate): `Λ < 0.844950250734893551`. -/
theorem laueConstant_lt_844950250734893551 :
    laueConstant < 844950250734893551 / 1000000000000000000 := laueConstant_lt_N32

/-- **T3**, short form: `Λ < 0.8449502508`. -/
theorem laueConstant_lt_8449502508 : laueConstant < 8449502508 / 10000000000 :=
  lt_trans laueConstant_lt_N32 (by norm_num)

/-- The bound is witnessed by an explicit member of the Laue class. -/
theorem exists_laueAdmissible_laue_lt :
    ∃ p : ℝ → ℝ, LaueAdmissible p ∧ laue p < 8449502508 / 10000000000 := by
  refine ⟨Upper.dens Upper.qN32, Upper.dens_qN32_laueAdmissible, ?_⟩
  rw [Upper.laue_dens_qN32, Upper.rhoN32]
  norm_num

end Laue

#print axioms Laue.Upper.ft_dens
#print axioms Laue.Upper.integral_dens
#print axioms Laue.Upper.laueConstant_le_of_cert
#print axioms Laue.Upper.check_sound
#print axioms Laue.Upper.checkZ_sound
#print axioms Laue.Upper.segZ_sound
#print axioms Laue.laueConstant_lt_8470205
#print axioms Laue.laueConstant_lt_8449963
#print axioms Laue.laueConstant_lt_844950250734893551
#print axioms Laue.laueConstant_lt_8449502508
#print axioms Laue.exists_laueAdmissible_laue_lt

import LaueConstant
open Laue
/-- Coordinator's combined statement: two-sided unconditional enclosure. -/
theorem coord_enclosure :
    (84495 / 100000 : ℝ) ≤ laueConstant ∧ laueConstant < 84495025027 / 100000000000 :=
  ⟨laueConstant_ge_direct, laueConstant_lt_84495025027⟩
#print axioms coord_enclosure
#print axioms Laue.laueConstant_ge_direct
#print axioms Laue.laueConstant_ge_direct_N28
#print axioms Laue.laueConstant_ge_direct_N12
#print axioms Laue.laue_ge_of_dual
#print axioms Laue.laueConstant_lt_844950250269033729
#print axioms Laue.laueConstant_lt_844950250734893551
#print axioms Laue.laueConstant_lt_8449963
#print axioms Laue.laueConstant_lt_8470205
#print axioms Laue.Upper.laueConstant_le_of_cert
#print axioms Laue.Lower.laueConstant_ge_of_cert
#check @Laue.laueConstant
#print Laue.laueConstant
#print Laue.LaueAdmissible

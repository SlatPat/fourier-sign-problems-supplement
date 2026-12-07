import LaueConstant.Upper.CertN64Data

/-! Generated (see `CertN64Data.lean`): kernel checks of the positivity chunks [0, 6, 12, 18, 24, 30, 36]. -/

namespace Laue.Upper

set_option maxRecDepth 100000 in
theorem PN64_chunk0 : segZ (shiftZ 0 PN64) stepsN64_0 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem PN64_end0 : (0 : ℤ) + stepsN64_0.sum = 14186755346178477941566393524447462417235977 := by decide +kernel

set_option maxRecDepth 100000 in
theorem PN64_chunk6 : segZ (shiftZ 102104529539951686984996033651576186922336310 PN64) stepsN64_6 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem PN64_end6 : (102104529539951686984996033651576186922336310 : ℤ) + stepsN64_6.sum = 119152573241225979834086787637470512088612927 := by decide +kernel

set_option maxRecDepth 100000 in
theorem PN64_chunk12 : segZ (shiftZ 188263876462227236592697537905690533230018668 PN64) stepsN64_12 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem PN64_end12 : (188263876462227236592697537905690533230018668 : ℤ) + stepsN64_12.sum = 207300815609983169274601402433725014397157493 := by decide +kernel

set_option maxRecDepth 100000 in
theorem PN64_chunk18 : segZ (shiftZ 277644584482207233092525869267437290424107170 PN64) stepsN64_18 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem PN64_end18 : (277644584482207233092525869267437290424107170 : ℤ) + stepsN64_18.sum = 294032027011972658768094156183461099743477931 := by decide +kernel

set_option maxRecDepth 100000 in
theorem PN64_chunk24 : segZ (shiftZ 364619081198222189195580792256601263454552280 PN64) stepsN64_24 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem PN64_end24 : (364619081198222189195580792256601263454552280 : ℤ) + stepsN64_24.sum = 383522578182035698244260323092012136352710881 := by decide +kernel

set_option maxRecDepth 100000 in
theorem PN64_chunk30 : segZ (shiftZ 444741920965008095272838809377764569893568782 PN64) stepsN64_30 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem PN64_end30 : (444741920965008095272838809377764569893568782 : ℤ) + stepsN64_30.sum = 467867807033605836428103294945474974998069527 := by decide +kernel

set_option maxRecDepth 100000 in
theorem PN64_chunk36 : segZ (shiftZ 550570656850167912236487947215010034847056196 PN64) stepsN64_36 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem PN64_end36 : (550570656850167912236487947215010034847056196 : ℤ) + stepsN64_36.sum = 581762324740266069865184686706923311494634829 := by decide +kernel

end Laue.Upper

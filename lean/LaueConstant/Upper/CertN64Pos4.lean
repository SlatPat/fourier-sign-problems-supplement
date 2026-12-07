import LaueConstant.Upper.CertN64Pos3

/-! Generated (see `CertN64Data.lean`): kernel checks of the positivity chunks [4, 10, 16, 22, 28, 34, 40]. -/

namespace Laue.Upper

set_option maxRecDepth 100000 in
theorem PN64_chunk4 : segZ (shiftZ 67394326844310244502886563230838128524656676 PN64) stepsN64_4 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem PN64_end4 : (67394326844310244502886563230838128524656676 : ℤ) + stepsN64_4.sum = 83489440593586895354135833778597356667666477 := by decide +kernel

set_option maxRecDepth 100000 in
theorem PN64_chunk10 : segZ (shiftZ 167904426000832833601449207705097781504901210 PN64) stepsN64_10 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem PN64_end10 : (167904426000832833601449207705097781504901210 : ℤ) + stepsN64_10.sum = 172653322849731746671536100229904053192097891 := by decide +kernel

set_option maxRecDepth 100000 in
theorem PN64_chunk16 : segZ (shiftZ 257868416590474307415048412785709618277908624 PN64) stepsN64_16 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem PN64_end16 : (257868416590474307415048412785709618277908624 : ℤ) + stepsN64_16.sum = 258887001489723248108289921725616982327296153 := by decide +kernel

set_option maxRecDepth 100000 in
theorem PN64_chunk22 : segZ (shiftZ 329444225891656407583139831847599509080113350 PN64) stepsN64_22 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem PN64_end22 : (329444225891656407583139831847599509080113350 : ℤ) + stepsN64_22.sum = 347699554037301243370948954056164718831206607 := by decide +kernel

set_option maxRecDepth 100000 in
theorem PN64_chunk28 : segZ (shiftZ 423824637223591512364870754481927395691462908 PN64) stepsN64_28 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem PN64_end28 : (423824637223591512364870754481927395691462908 : ℤ) + stepsN64_28.sum = 441039589453373475784178020280173967513223429 := by decide +kernel

set_option maxRecDepth 100000 in
theorem PN64_chunk34 : segZ (shiftZ 521003649494059805133709084992335119711732018 PN64) stepsN64_34 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem PN64_end34 : (521003649494059805133709084992335119711732018 : ℤ) + stepsN64_34.sum = 550516429567178647559455775382222874546798907 := by decide +kernel

set_option maxRecDepth 100000 in
theorem PN64_chunk40 : checkZ (shiftZ 665205230296990784555139381574756742961608296 PN64) stepsN64_40 = true := by decide +kernel

end Laue.Upper

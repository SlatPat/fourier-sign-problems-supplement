import LaueConstant.Upper.CertN64Pos1

/-! Generated (see `CertN64Data.lean`): kernel checks of the positivity chunks [2, 8, 14, 20, 26, 32, 38]. -/

namespace Laue.Upper

set_option maxRecDepth 100000 in
theorem PN64_chunk2 : segZ (shiftZ 32057518665329907222687439577993650527797266 PN64) stepsN64_2 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem PN64_end2 : (32057518665329907222687439577993650527797266 : ℤ) + stepsN64_2.sum = 48766283467272350462167691142724371175440411 := by decide +kernel

set_option maxRecDepth 100000 in
theorem PN64_chunk8 : segZ (shiftZ 136704843229867695441011898891010831143665736 PN64) stepsN64_8 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem PN64_end8 : (136704843229867695441011898891010831143665736 : ℤ) + stepsN64_8.sum = 152515158219644382552507228572225032673034321 := by decide +kernel

set_option maxRecDepth 100000 in
theorem PN64_chunk14 : segZ (shiftZ 224202103270887508746681650032676972236111998 PN64) stepsN64_14 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem PN64_end14 : (224202103270887508746681650032676972236111998 : ℤ) + stepsN64_14.sum = 241930873551452096730291702712044055791927431 := by decide +kernel

set_option maxRecDepth 100000 in
theorem PN64_chunk20 : segZ (shiftZ 312426303301551750458604124200968383943934132 PN64) stepsN64_20 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem PN64_end20 : (312426303301551750458604124200968383943934132 : ℤ) + stepsN64_20.sum = 328438931444566898221670443068518289230528701 := by decide +kernel

set_option maxRecDepth 100000 in
theorem PN64_chunk26 : segZ (shiftZ 384489449043795073779973773258703328910508266 PN64) stepsN64_26 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem PN64_end26 : (384489449043795073779973773258703328910508266 : ℤ) + stepsN64_26.sum = 404921105685738006264391489532825552157671667 := by decide +kernel

set_option maxRecDepth 100000 in
theorem PN64_chunk32 : segZ (shiftZ 491656385846736375890546232461984306858819872 PN64) stepsN64_32 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem PN64_end32 : (491656385846736375890546232461984306858819872 : ℤ) + stepsN64_32.sum = 491894156924098490480280352259872809541435689 := by decide +kernel

set_option maxRecDepth 100000 in
theorem PN64_chunk38 : segZ (shiftZ 618193476002065861104031565254064363993025110 PN64) stepsN64_38 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem PN64_end38 : (618193476002065861104031565254064363993025110 : ℤ) + stepsN64_38.sum = 618456918240060962240840434589420376798251615 := by decide +kernel

end Laue.Upper

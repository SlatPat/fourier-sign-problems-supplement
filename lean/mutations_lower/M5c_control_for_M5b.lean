import LaueConstant.Lower.N12Data
open Laue.Lower
-- control for M5b: the same cells with the unmodified certificate: must SUCCEED
set_option maxRecDepth 100000 in
example : checkCells N12.cert N12.params 7168 4096 [256, 256, 128, 128, 128, 256, 256, 128] = true := by decide +kernel

import LaueConstant.Lower.N12Data
open Laue.Lower
-- control: first chunk of the real certificate (must SUCCEED)
set_option maxRecDepth 100000 in
example : checkCells N12.cert N12.params 2816 0 [128, 256, 256, 128, 256, 128, 256] = true := by decide +kernel
example : certOK N12.cert = true := by decide +kernel

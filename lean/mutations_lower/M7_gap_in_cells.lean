import LaueConstant.Lower.N12Data
open Laue.Lower
-- mutation: one cell removed from the control chunk (the cells no longer reach hi): must FAIL
set_option maxRecDepth 100000 in
example : checkCells N12.cert N12.params 2816 0 [128, 256, 256, 128, 256, 128] = true := by decide +kernel

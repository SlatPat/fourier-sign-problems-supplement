import LaueConstant.Lower.N12Data
open Laue.Lower
-- mutation: rho raised from 0.9192 to 0.9193 (above the certificate's optimum 0.91920004903...), same cells: must FAIL
def certM : Cert := { N12.cert with rn := 9193 }
set_option maxRecDepth 100000 in
example : checkCells certM N12.params 2816 0 [128, 256, 256, 128, 256, 128, 256] = true := by decide +kernel

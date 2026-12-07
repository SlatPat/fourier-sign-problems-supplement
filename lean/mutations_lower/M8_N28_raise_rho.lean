import LaueConstant.Lower.N28Data
open Laue.Lower
-- mutation (N = 28): rho = 0.9192118 > optimum 0.91921174764 of the rounded data.  G(0) = rho_opt - rho < 0, so
-- the smallest cell at the origin must be REJECTED: must FAIL
def certM : Cert := { N28.cert with rn := 9192118 }
set_option maxRecDepth 100000 in
example : cellOK certM N28.params 1 1 = true := by decide +kernel

import LaueConstant.Lower.N12Data
open Laue.Lower
-- mutation: rho = 0.9192001 (1e-7 above 0.9192; the true optimum of this data is 0.9192000490...).
-- G(0) = rho_opt - rho < 0, so even the smallest cell at the origin must be REJECTED: must FAIL
def certM : Cert := { N12.cert with rn := 9192001, rd := 10000000 }
set_option maxRecDepth 100000 in
example : cellOK certM N12.params 1 1 = true := by decide +kernel

import LaueConstant.Lower.N12Data
open Laue.Lower
-- mutation: first Hermite coefficient INcreased by a relative 1e-6; cells of the real certificate covering
-- [4096/4096, 7168/4096] = [1, 1.75] (where H_2 > 0): must FAIL
def certM : Cert := { N12.cert with ns := match N12.cert.ns with | a :: l => (a + a / 1000000) :: l | [] => [] }
set_option maxRecDepth 100000 in
example : checkCells certM N12.params 7168 4096 [256, 256, 128, 128, 128, 256, 256, 128] = true := by decide +kernel

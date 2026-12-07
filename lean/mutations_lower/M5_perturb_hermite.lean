import LaueConstant.Lower.N12Data
open Laue.Lower
-- mutation: first Hermite coefficient DEcreased by a relative 1e-6 (this raises K near u = 0 by ~4e-6,
-- far more than the slack 4.9e-8): must FAIL.
-- (Increasing it instead lowers K on |u| < 0.707, where this chunk lives, and is legitimately accepted there;
--  that variant is rejected further out, see M5b.)
def certM : Cert := { N12.cert with ns := match N12.cert.ns with | a :: l => (a - a / 1000000) :: l | [] => [] }
set_option maxRecDepth 100000 in
example : checkCells certM N12.params 2816 0 [128, 256, 256, 128, 256, 128, 256] = true := by decide +kernel

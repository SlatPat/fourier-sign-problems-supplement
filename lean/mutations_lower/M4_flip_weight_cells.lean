import LaueConstant.Lower.N12Data
open Laue.Lower
-- mutation: sign of the first cosine weight flipped: the cell check must FAIL as well
def certM : Cert := { N12.cert with nodes := match N12.cert.nodes with | (w, e) :: l => (-w, e) :: l | [] => [] }
set_option maxRecDepth 100000 in
example : checkCells certM N12.params 2816 0 [128, 256, 256, 128, 256, 128, 256] = true := by decide +kernel

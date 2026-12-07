import LaueConstant.Lower.N12Data
open Laue.Lower
-- mutation: sign of the first cosine weight flipped: certOK (non-negative weights) must FAIL
def certM : Cert := { N12.cert with nodes := match N12.cert.nodes with | (w, e) :: l => (-w, e) :: l | [] => [] }
example : certOK certM = true := by decide +kernel

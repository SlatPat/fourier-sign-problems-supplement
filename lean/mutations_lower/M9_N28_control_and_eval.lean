import LaueConstant.Lower.N28Data
open Laue.Lower
-- control (N = 28): the smallest cell at the origin with the real data: must SUCCEED
set_option maxRecDepth 100000 in
example : cellOK N28.cert N28.params 1 1 = true := by decide +kernel
def flipW : Cert := { N28.cert with nodes := match N28.cert.nodes with | (w, e) :: l => (-w, e) :: l | [] => [] }
#eval ("N28 control cell", cellOK N28.cert N28.params 1 1)
#eval ("N28 rho=0.9192118", cellOK { N28.cert with rn := 9192118 } N28.params 1 1)
#eval ("N28 flipped weight certOK", certOK flipW)
#eval ("N28 flipped weight first real cell", cellOK flipW N28.params 4096 4096, "real data:", cellOK N28.cert N28.params 4096 4096)

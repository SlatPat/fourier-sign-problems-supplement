import LaueConstant.Lower.N12Data
open Laue.Lower
-- compiled evaluation of the same booleans (not proofs; for the log)
def flipW : Cert := { N12.cert with nodes := match N12.cert.nodes with | (w, e) :: l => (-w, e) :: l | [] => [] }
def hm : Cert := { N12.cert with ns := match N12.cert.ns with | a :: l => (a - a / 1000000) :: l | [] => [] }
def hp : Cert := { N12.cert with ns := match N12.cert.ns with | a :: l => (a + a / 1000000) :: l | [] => [] }
#eval ("M0", checkCells N12.cert N12.params 2816 0 [128, 256, 256, 128, 256, 128, 256])
#eval ("M1", checkCells { N12.cert with rn := 9193 } N12.params 2816 0 [128, 256, 256, 128, 256, 128, 256])
#eval ("M2", cellOK { N12.cert with rn := 9192001, rd := 10000000 } N12.params 1 1)
#eval ("M3", certOK flipW)
#eval ("M4", checkCells flipW N12.params 2816 0 [128, 256, 256, 128, 256, 128, 256])
#eval ("M5", checkCells hm N12.params 2816 0 [128, 256, 256, 128, 256, 128, 256])
#eval ("M5b", checkCells hp N12.params 7168 4096 [256, 256, 128, 128, 128, 256, 256, 128])
#eval ("M5c", checkCells N12.cert N12.params 7168 4096 [256, 256, 128, 128, 128, 256, 256, 128])
#eval ("M7", checkCells N12.cert N12.params 2816 0 [128, 256, 256, 128, 256, 128])

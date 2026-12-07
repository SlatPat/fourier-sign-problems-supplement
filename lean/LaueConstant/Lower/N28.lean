import LaueConstant.Lower.N28Cells1
import LaueConstant.Lower.N28Cells2
import LaueConstant.Lower.N28Cells3
import LaueConstant.Lower.N28Cells4

/-! # Certificate `N28`: `G ≥ 0` on `ℝ` and the resulting lower bound for Laue's constant -/

open Laue.Lower

namespace Laue.Lower.N28

theorem certOK_cert : certOK cert = true := by decide +kernel

theorem paramsOK_params : paramsOK params = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem tailOK_cert : tailOK cert params 18 = true := by decide +kernel

theorem pos : Pos cert params := pos_of_ok certOK_cert paramsOK_params

/-- the cells cover `[0, 18)` -/
theorem cells {u : ℝ} (h0 : 0 ≤ u) (hU : u < 18) : 0 ≤ Gf cert 0 u := by
  have h0' : ((0 : ℤ) : ℝ) / (params.g : ℝ) ≤ u := by rw [Int.cast_zero, zero_div]; exact h0
  by_cases h0 : u < ((24576 : ℤ) : ℝ) / (params.g : ℝ)
  · exact checkCells_sound pos 24576 _ 0 chunk0 h0' h0
  by_cases h1 : u < ((36864 : ℤ) : ℝ) / (params.g : ℝ)
  · exact checkCells_sound pos 36864 _ 24576 chunk1 (not_lt.mp h0) h1
  by_cases h2 : u < ((49152 : ℤ) : ℝ) / (params.g : ℝ)
  · exact checkCells_sound pos 49152 _ 36864 chunk2 (not_lt.mp h1) h2
  by_cases h3 : u < ((61440 : ℤ) : ℝ) / (params.g : ℝ)
  · exact checkCells_sound pos 61440 _ 49152 chunk3 (not_lt.mp h2) h3
  by_cases h4 : u < ((67584 : ℤ) : ℝ) / (params.g : ℝ)
  · exact checkCells_sound pos 67584 _ 61440 chunk4 (not_lt.mp h3) h4
  by_cases h5 : u < ((73728 : ℤ) : ℝ) / (params.g : ℝ)
  · exact checkCells_sound pos 73728 _ 67584 chunk5 (not_lt.mp h4) h5
  by_cases h6 : u < ((79872 : ℤ) : ℝ) / (params.g : ℝ)
  · exact checkCells_sound pos 79872 _ 73728 chunk6 (not_lt.mp h5) h6
  by_cases h7 : u < ((84992 : ℤ) : ℝ) / (params.g : ℝ)
  · exact checkCells_sound pos 84992 _ 79872 chunk7 (not_lt.mp h6) h7
  by_cases h8 : u < ((89088 : ℤ) : ℝ) / (params.g : ℝ)
  · exact checkCells_sound pos 89088 _ 84992 chunk8 (not_lt.mp h7) h8
  by_cases h9 : u < ((91136 : ℤ) : ℝ) / (params.g : ℝ)
  · exact checkCells_sound pos 91136 _ 89088 chunk9 (not_lt.mp h8) h9
  by_cases h10 : u < ((96256 : ℤ) : ℝ) / (params.g : ℝ)
  · exact checkCells_sound pos 96256 _ 91136 chunk10 (not_lt.mp h9) h10
  by_cases h11 : u < ((98048 : ℤ) : ℝ) / (params.g : ℝ)
  · exact checkCells_sound pos 98048 _ 96256 chunk11 (not_lt.mp h10) h11
  by_cases h12 : u < ((101632 : ℤ) : ℝ) / (params.g : ℝ)
  · exact checkCells_sound pos 101632 _ 98048 chunk12 (not_lt.mp h11) h12
  by_cases h13 : u < ((104320 : ℤ) : ℝ) / (params.g : ℝ)
  · exact checkCells_sound pos 104320 _ 101632 chunk13 (not_lt.mp h12) h13
  by_cases h14 : u < ((105728 : ℤ) : ℝ) / (params.g : ℝ)
  · exact checkCells_sound pos 105728 _ 104320 chunk14 (not_lt.mp h13) h14
  by_cases h15 : u < ((111872 : ℤ) : ℝ) / (params.g : ℝ)
  · exact checkCells_sound pos 111872 _ 105728 chunk15 (not_lt.mp h14) h15
  by_cases h16 : u < ((115968 : ℤ) : ℝ) / (params.g : ℝ)
  · exact checkCells_sound pos 115968 _ 111872 chunk16 (not_lt.mp h15) h16
  by_cases h17 : u < ((117376 : ℤ) : ℝ) / (params.g : ℝ)
  · exact checkCells_sound pos 117376 _ 115968 chunk17 (not_lt.mp h16) h17
  by_cases h18 : u < ((118528 : ℤ) : ℝ) / (params.g : ℝ)
  · exact checkCells_sound pos 118528 _ 117376 chunk18 (not_lt.mp h17) h18
  by_cases h19 : u < ((119040 : ℤ) : ℝ) / (params.g : ℝ)
  · exact checkCells_sound pos 119040 _ 118528 chunk19 (not_lt.mp h18) h19
  by_cases h20 : u < ((120448 : ℤ) : ℝ) / (params.g : ℝ)
  · exact checkCells_sound pos 120448 _ 119040 chunk20 (not_lt.mp h19) h20
  by_cases h21 : u < ((126592 : ℤ) : ℝ) / (params.g : ℝ)
  · exact checkCells_sound pos 126592 _ 120448 chunk21 (not_lt.mp h20) h21
  by_cases h22 : u < ((130176 : ℤ) : ℝ) / (params.g : ℝ)
  · exact checkCells_sound pos 130176 _ 126592 chunk22 (not_lt.mp h21) h22
  by_cases h23 : u < ((131072 : ℤ) : ℝ) / (params.g : ℝ)
  · exact checkCells_sound pos 131072 _ 130176 chunk23 (not_lt.mp h22) h23
  by_cases h24 : u < ((131264 : ℤ) : ℝ) / (params.g : ℝ)
  · exact checkCells_sound pos 131264 _ 131072 chunk24 (not_lt.mp h23) h24
  by_cases h25 : u < ((132672 : ℤ) : ℝ) / (params.g : ℝ)
  · exact checkCells_sound pos 132672 _ 131264 chunk25 (not_lt.mp h24) h25
  by_cases h26 : u < ((135360 : ℤ) : ℝ) / (params.g : ℝ)
  · exact checkCells_sound pos 135360 _ 132672 chunk26 (not_lt.mp h25) h26
  by_cases h27 : u < ((135584 : ℤ) : ℝ) / (params.g : ℝ)
  · exact checkCells_sound pos 135584 _ 135360 chunk27 (not_lt.mp h26) h27
  by_cases h28 : u < ((135696 : ℤ) : ℝ) / (params.g : ℝ)
  · exact checkCells_sound pos 135696 _ 135584 chunk28 (not_lt.mp h27) h28
  by_cases h29 : u < ((140304 : ℤ) : ℝ) / (params.g : ℝ)
  · exact checkCells_sound pos 140304 _ 135696 chunk29 (not_lt.mp h28) h29
  by_cases h30 : u < ((146448 : ℤ) : ℝ) / (params.g : ℝ)
  · exact checkCells_sound pos 146448 _ 140304 chunk30 (not_lt.mp h29) h30
  by_cases h31 : u < ((151568 : ℤ) : ℝ) / (params.g : ℝ)
  · exact checkCells_sound pos 151568 _ 146448 chunk31 (not_lt.mp h30) h31
  by_cases h32 : u < ((153232 : ℤ) : ℝ) / (params.g : ℝ)
  · exact checkCells_sound pos 153232 _ 151568 chunk32 (not_lt.mp h31) h32
  by_cases h33 : u < ((153456 : ℤ) : ℝ) / (params.g : ℝ)
  · exact checkCells_sound pos 153456 _ 153232 chunk33 (not_lt.mp h32) h33
  by_cases h34 : u < ((153488 : ℤ) : ℝ) / (params.g : ℝ)
  · exact checkCells_sound pos 153488 _ 153456 chunk34 (not_lt.mp h33) h34
  by_cases h35 : u < ((156624 : ℤ) : ℝ) / (params.g : ℝ)
  · exact checkCells_sound pos 156624 _ 153488 chunk35 (not_lt.mp h34) h35
  by_cases h36 : u < ((162768 : ℤ) : ℝ) / (params.g : ℝ)
  · exact checkCells_sound pos 162768 _ 156624 chunk36 (not_lt.mp h35) h36
  by_cases h37 : u < ((165072 : ℤ) : ℝ) / (params.g : ℝ)
  · exact checkCells_sound pos 165072 _ 162768 chunk37 (not_lt.mp h36) h37
  by_cases h38 : u < ((165392 : ℤ) : ℝ) / (params.g : ℝ)
  · exact checkCells_sound pos 165392 _ 165072 chunk38 (not_lt.mp h37) h38
  by_cases h39 : u < ((165432 : ℤ) : ℝ) / (params.g : ℝ)
  · exact checkCells_sound pos 165432 _ 165392 chunk39 (not_lt.mp h38) h39
  by_cases h40 : u < ((165444 : ℤ) : ℝ) / (params.g : ℝ)
  · exact checkCells_sound pos 165444 _ 165432 chunk40 (not_lt.mp h39) h40
  by_cases h41 : u < ((169668 : ℤ) : ℝ) / (params.g : ℝ)
  · exact checkCells_sound pos 169668 _ 165444 chunk41 (not_lt.mp h40) h41
  by_cases h42 : u < ((175812 : ℤ) : ℝ) / (params.g : ℝ)
  · exact checkCells_sound pos 175812 _ 169668 chunk42 (not_lt.mp h41) h42
  by_cases h43 : u < ((177092 : ℤ) : ℝ) / (params.g : ℝ)
  · exact checkCells_sound pos 177092 _ 175812 chunk43 (not_lt.mp h42) h43
  by_cases h44 : u < ((177316 : ℤ) : ℝ) / (params.g : ℝ)
  · exact checkCells_sound pos 177316 _ 177092 chunk44 (not_lt.mp h43) h44
  by_cases h45 : u < ((177336 : ℤ) : ℝ) / (params.g : ℝ)
  · exact checkCells_sound pos 177336 _ 177316 chunk45 (not_lt.mp h44) h45
  by_cases h46 : u < ((178368 : ℤ) : ℝ) / (params.g : ℝ)
  · exact checkCells_sound pos 178368 _ 177336 chunk46 (not_lt.mp h45) h46
  by_cases h47 : u < ((183488 : ℤ) : ℝ) / (params.g : ℝ)
  · exact checkCells_sound pos 183488 _ 178368 chunk47 (not_lt.mp h46) h47
  by_cases h48 : u < ((188608 : ℤ) : ℝ) / (params.g : ℝ)
  · exact checkCells_sound pos 188608 _ 183488 chunk48 (not_lt.mp h47) h48
  by_cases h49 : u < ((190016 : ℤ) : ℝ) / (params.g : ℝ)
  · exact checkCells_sound pos 190016 _ 188608 chunk49 (not_lt.mp h48) h49
  by_cases h50 : u < ((190030 : ℤ) : ℝ) / (params.g : ℝ)
  · exact checkCells_sound pos 190030 _ 190016 chunk50 (not_lt.mp h49) h50
  by_cases h51 : u < ((190058 : ℤ) : ℝ) / (params.g : ℝ)
  · exact checkCells_sound pos 190058 _ 190030 chunk51 (not_lt.mp h50) h51
  by_cases h52 : u < ((190282 : ℤ) : ℝ) / (params.g : ℝ)
  · exact checkCells_sound pos 190282 _ 190058 chunk52 (not_lt.mp h51) h52
  by_cases h53 : u < ((193098 : ℤ) : ℝ) / (params.g : ℝ)
  · exact checkCells_sound pos 193098 _ 190282 chunk53 (not_lt.mp h52) h53
  by_cases h54 : u < ((201290 : ℤ) : ℝ) / (params.g : ℝ)
  · exact checkCells_sound pos 201290 _ 193098 chunk54 (not_lt.mp h53) h54
  by_cases h55 : u < ((213578 : ℤ) : ℝ) / (params.g : ℝ)
  · exact checkCells_sound pos 213578 _ 201290 chunk55 (not_lt.mp h54) h55
  by_cases h56 : u < ((225866 : ℤ) : ℝ) / (params.g : ℝ)
  · exact checkCells_sound pos 225866 _ 213578 chunk56 (not_lt.mp h55) h56
  by_cases h57 : u < ((238154 : ℤ) : ℝ) / (params.g : ℝ)
  · exact checkCells_sound pos 238154 _ 225866 chunk57 (not_lt.mp h56) h57
  by_cases h58 : u < ((250442 : ℤ) : ℝ) / (params.g : ℝ)
  · exact checkCells_sound pos 250442 _ 238154 chunk58 (not_lt.mp h57) h58
  by_cases h59 : u < ((262730 : ℤ) : ℝ) / (params.g : ℝ)
  · exact checkCells_sound pos 262730 _ 250442 chunk59 (not_lt.mp h58) h59
  by_cases h60 : u < ((279114 : ℤ) : ℝ) / (params.g : ℝ)
  · exact checkCells_sound pos 279114 _ 262730 chunk60 (not_lt.mp h59) h60
  have hlast : u < ((294912 : ℤ) : ℝ) / (params.g : ℝ) := by
    have e : ((294912 : ℤ) : ℝ) / (params.g : ℝ) = 18 := by
      show ((294912 : ℤ) : ℝ) / ((16384 : ℕ) : ℝ) = 18
      norm_num
    rw [e]; exact hU
  exact checkCells_sound pos 294912 _ 279114 chunk61 (not_lt.mp h60) hlast

/-- **The slack function of the certificate is non-negative on the whole real line.** -/
theorem G_nonneg' (u : ℝ) : 0 ≤ Gf cert 0 u :=
  G_nonneg certOK_cert paramsOK_params tailOK_cert (fun u h0 hU => cells h0 (by exact_mod_cast hU)) u

theorem laue_ge {p : ℝ → ℝ} (hp : LaueAdmissible p) : ((9192117 : ℝ) / 10000000) ^ 2 ≤ laue p := by
  have h := laue_ge_of_cert certOK_cert G_nonneg' hp
  have e : ((cert.rn : ℝ) / cert.rd) ^ 2 = ((9192117 : ℝ) / 10000000) ^ 2 := by
    show ((((9192117 : ℤ)) : ℝ) / ((10000000 : ℕ) : ℝ)) ^ 2 = ((9192117 : ℝ) / 10000000) ^ 2
    norm_num
  rwa [e] at h

theorem laueConstant_ge : ((9192117 : ℝ) / 10000000) ^ 2 ≤ laueConstant := by
  have h := laueConstant_ge_of_cert certOK_cert G_nonneg'
  have e : ((cert.rn : ℝ) / cert.rd) ^ 2 = ((9192117 : ℝ) / 10000000) ^ 2 := by
    show ((((9192117 : ℤ)) : ℝ) / ((10000000 : ℕ) : ℝ)) ^ 2 = ((9192117 : ℝ) / 10000000) ^ 2
    norm_num
  rwa [e] at h

end Laue.Lower.N28

import LaueConstant.Lower.N12Cells1
import LaueConstant.Lower.N12Cells2
import LaueConstant.Lower.N12Cells3

/-! # Certificate `N12`: `G ≥ 0` on `ℝ` and the resulting lower bound for Laue's constant -/

open Laue.Lower

namespace Laue.Lower.N12

theorem certOK_cert : certOK cert = true := by decide +kernel

theorem paramsOK_params : paramsOK params = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem tailOK_cert : tailOK cert params 12 = true := by decide +kernel

theorem pos : Pos cert params := pos_of_ok certOK_cert paramsOK_params

/-- the cells cover `[0, 12)` -/
theorem cells {u : ℝ} (h0 : 0 ≤ u) (hU : u < 12) : 0 ≤ Gf cert 0 u := by
  have h0' : ((0 : ℤ) : ℝ) / (params.g : ℝ) ≤ u := by rw [Int.cast_zero, zero_div]; exact h0
  by_cases h0 : u < ((3328 : ℤ) : ℝ) / (params.g : ℝ)
  · exact checkCells_sound pos 3328 _ 0 chunk0 h0' h0
  by_cases h1 : u < ((6400 : ℤ) : ℝ) / (params.g : ℝ)
  · exact checkCells_sound pos 6400 _ 3328 chunk1 (not_lt.mp h0) h1
  by_cases h2 : u < ((9088 : ℤ) : ℝ) / (params.g : ℝ)
  · exact checkCells_sound pos 9088 _ 6400 chunk2 (not_lt.mp h1) h2
  by_cases h3 : u < ((11072 : ℤ) : ℝ) / (params.g : ℝ)
  · exact checkCells_sound pos 11072 _ 9088 chunk3 (not_lt.mp h2) h3
  by_cases h4 : u < ((14496 : ℤ) : ℝ) / (params.g : ℝ)
  · exact checkCells_sound pos 14496 _ 11072 chunk4 (not_lt.mp h3) h4
  by_cases h5 : u < ((16288 : ℤ) : ℝ) / (params.g : ℝ)
  · exact checkCells_sound pos 16288 _ 14496 chunk5 (not_lt.mp h4) h5
  by_cases h6 : u < ((17472 : ℤ) : ℝ) / (params.g : ℝ)
  · exact checkCells_sound pos 17472 _ 16288 chunk6 (not_lt.mp h5) h6
  by_cases h7 : u < ((19248 : ℤ) : ℝ) / (params.g : ℝ)
  · exact checkCells_sound pos 19248 _ 17472 chunk7 (not_lt.mp h6) h7
  by_cases h8 : u < ((22048 : ℤ) : ℝ) / (params.g : ℝ)
  · exact checkCells_sound pos 22048 _ 19248 chunk8 (not_lt.mp h7) h8
  by_cases h9 : u < ((24196 : ℤ) : ℝ) / (params.g : ℝ)
  · exact checkCells_sound pos 24196 _ 22048 chunk9 (not_lt.mp h8) h9
  by_cases h10 : u < ((25700 : ℤ) : ℝ) / (params.g : ℝ)
  · exact checkCells_sound pos 25700 _ 24196 chunk10 (not_lt.mp h9) h10
  by_cases h11 : u < ((28846 : ℤ) : ℝ) / (params.g : ℝ)
  · exact checkCells_sound pos 28846 _ 25700 chunk11 (not_lt.mp h10) h11
  by_cases h12 : u < ((30486 : ℤ) : ℝ) / (params.g : ℝ)
  · exact checkCells_sound pos 30486 _ 28846 chunk12 (not_lt.mp h11) h12
  by_cases h13 : u < ((32036 : ℤ) : ℝ) / (params.g : ℝ)
  · exact checkCells_sound pos 32036 _ 30486 chunk13 (not_lt.mp h12) h13
  by_cases h14 : u < ((47396 : ℤ) : ℝ) / (params.g : ℝ)
  · exact checkCells_sound pos 47396 _ 32036 chunk14 (not_lt.mp h13) h14
  have hlast : u < ((49152 : ℤ) : ℝ) / (params.g : ℝ) := by
    have e : ((49152 : ℤ) : ℝ) / (params.g : ℝ) = 12 := by
      show ((49152 : ℤ) : ℝ) / ((4096 : ℕ) : ℝ) = 12
      norm_num
    rw [e]; exact hU
  exact checkCells_sound pos 49152 _ 47396 chunk15 (not_lt.mp h14) hlast

/-- **The slack function of the certificate is non-negative on the whole real line.** -/
theorem G_nonneg' (u : ℝ) : 0 ≤ Gf cert 0 u :=
  G_nonneg certOK_cert paramsOK_params tailOK_cert (fun u h0 hU => cells h0 (by exact_mod_cast hU)) u

theorem laue_ge {p : ℝ → ℝ} (hp : LaueAdmissible p) : ((9192 : ℝ) / 10000) ^ 2 ≤ laue p := by
  have h := laue_ge_of_cert certOK_cert G_nonneg' hp
  have e : ((cert.rn : ℝ) / cert.rd) ^ 2 = ((9192 : ℝ) / 10000) ^ 2 := by
    show ((((9192 : ℤ)) : ℝ) / ((10000 : ℕ) : ℝ)) ^ 2 = ((9192 : ℝ) / 10000) ^ 2
    norm_num
  rwa [e] at h

theorem laueConstant_ge : ((9192 : ℝ) / 10000) ^ 2 ≤ laueConstant := by
  have h := laueConstant_ge_of_cert certOK_cert G_nonneg'
  have e : ((cert.rn : ℝ) / cert.rd) ^ 2 = ((9192 : ℝ) / 10000) ^ 2 := by
    show ((((9192 : ℤ)) : ℝ) / ((10000 : ℕ) : ℝ)) ^ 2 = ((9192 : ℝ) / 10000) ^ 2
    norm_num
  rwa [e] at h

end Laue.Lower.N12

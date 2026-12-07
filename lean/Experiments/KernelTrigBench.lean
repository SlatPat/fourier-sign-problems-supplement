/-
Experiment for the certificate plan (lower certificate, cost measurement only).

Question: how expensive is it for the Lean *kernel* (`decide +kernel`, no `native_decide`) to
evaluate  S(y) = Σ_{j=1}^{J} c_j sin(2π b_j y)  at a dyadic point `y` with ~60 correct bits,
using exact integer Horner evaluation of the Taylor polynomials of sin/cos after exact
range reduction modulo π/2 (the reduced argument is `π·ρ/2` with `ρ` rational, |ρ| ≤ 1/2)?

No soundness theorem is attached to this file: it only measures kernel cost.  (Soundness of the
Taylor enclosure is prototyped separately in `Experiments/SinEnclosure.lean`.)
-/

namespace Bench

/-- `horner X2 D2 a0 fuel k` returns `(A, B)` with
`A/B = 1 - u/((2k+a0)(2k+a0+1)) (1 - u/((2k+a0+2)(2k+a0+3)) (1 - ...))`, `u = X2/D2`,
truncated after `fuel` factors.  `a0 = 2` gives `sin x / x`, `a0 = 1` gives `cos x`. -/
def horner (X2 D2 : Int) (a0 : Nat) : Nat → Nat → Int × Int
  | 0, _ => (1, 1)
  | f + 1, k =>
    let r := horner X2 D2 a0 f (k + 1)
    let m : Int := ((2 * k + a0) * (2 * k + a0 + 1) : Nat)
    let b' := r.2 * D2 * m
    (b' - X2 * r.1, b')

/-- fixed-point value `⌊2^P · sin(X/D)⌋` (Taylor degree `2n+1`), exact integer arithmetic -/
def sinFix (P : Nat) (X D : Int) (n : Nat) : Int :=
  let r := horner (X * X) (D * D) 2 n 0
  (X * r.1 * 2 ^ P) / (D * r.2)

/-- fixed-point value `⌊2^P · cos(X/D)⌋` (Taylor degree `2n`) -/
def cosFix (P : Nat) (X D : Int) (n : Nat) : Int :=
  let r := horner (X * X) (D * D) 1 n 0
  (r.1 * 2 ^ P) / r.2

/-- rational approximation of π (20 digits): `piN / piD` -/
def piN : Int := 314159265358979323846
def piD : Int := 100000000000000000000

/-- `⌊2^P sin(2π · (bN/bD) · (yN/yD))⌋` via exact reduction mod π/2. -/
def sin2piFix (P n : Nat) (bN bD yN yD : Int) : Int :=
  -- t = 4·b·y = T/E ;  k = round(t) ;  ρ = t - k ∈ [-1/2,1/2] ;  angle = (π/2)(k + ρ)
  let T := 4 * bN * yN
  let E := bD * yD
  let k := (2 * T + E) / (2 * E)
  let R := T - k * E            -- ρ = R / E
  -- x = π ρ / 2 = (piN · R) / (2 · piD · E)
  let X := piN * R
  let D := 2 * piD * E
  match (k % 4).toNat with
  | 0 => sinFix P X D n
  | 1 => cosFix P X D n
  | 2 => - sinFix P X D n
  | _ => - cosFix P X D n

/-- `Σ_{j=1}^{J} c_j · ⌊2^P sin(2π (j/80) y)⌋` with synthetic coefficients `c_j`. -/
def trigSum (P n : Nat) (yN yD : Int) : Nat → Int
  | 0 => 0
  | J + 1 => trigSum P n yN yD J +
      ((J : Int) * 7919 % 1000 - 500) * sin2piFix P n ((J : Int) + 1) 80 yN yD

/-- evaluate at `N` points `y_i = (3·2^19 + 12345·i)/2^30`, with `J` sines each, and
check a (trivially true) bound on every value: forces the kernel to do all the work. -/
def benchAll (P n J : Nat) : Nat → Bool
  | 0 => true
  | N + 1 => benchAll P n J N &&
      decide (trigSum P n ((3 * 2 ^ 19 + 12345 * (N : Int)) * 37) (2 ^ 30) J < 2 ^ (P + 40))

/-! ## Variant with rounding at every Horner step (fixed point, `P` fractional bits). -/

/-- `≈ 2^P · h_k(u)` with `U ≈ 2^P u`, floor-rounded at each step. -/
def hornerFix (P : Nat) (U : Int) (a0 : Nat) : Nat → Nat → Int
  | 0, _ => 2 ^ P
  | f + 1, k =>
    2 ^ P - (U * hornerFix P U a0 f (k + 1)) / (2 ^ P * (((2 * k + a0) * (2 * k + a0 + 1) : Nat) : Int))

def sin2piFix' (P n : Nat) (bN bD yN yD : Int) : Int :=
  let T := 4 * bN * yN
  let E := bD * yD
  let k := (2 * T + E) / (2 * E)
  let R := T - k * E
  let Xf := (piN * R * 2 ^ P) / (2 * piD * E)      -- ≈ 2^P x
  let U := (Xf * Xf) / 2 ^ P                        -- ≈ 2^P x²
  match (k % 4).toNat with
  | 0 => (Xf * hornerFix P U 2 n 0) / 2 ^ P
  | 1 => hornerFix P U 1 n 0
  | 2 => - ((Xf * hornerFix P U 2 n 0) / 2 ^ P)
  | _ => - hornerFix P U 1 n 0

def trigSum' (P n : Nat) (yN yD : Int) : Nat → Int
  | 0 => 0
  | J + 1 => trigSum' P n yN yD J +
      ((J : Int) * 7919 % 1000 - 500) * sin2piFix' P n ((J : Int) + 1) 80 yN yD

def benchAll' (P n J : Nat) : Nat → Bool
  | 0 => true
  | N + 1 => benchAll' P n J N &&
      decide (trigSum' P n ((3 * 2 ^ 19 + 12345 * (N : Int)) * 37) (2 ^ 30) J < 2 ^ (P + 40))

end Bench

-- sanity: values (compiled evaluator, not part of any proof)
#eval Bench.sin2piFix 64 12 1 80 12345 (2 ^ 20)
#eval (Float.sin (2 * 3.141592653589793 * (1.0 / 80) * (12345.0 / 1048576.0))) * 2 ^ 64
#eval Bench.sin2piFix 64 12 77 80 1234567 (2 ^ 20)
#eval (Float.sin (2 * 3.141592653589793 * (77.0 / 80) * (1234567.0 / 1048576.0))) * 2 ^ 64
#eval Bench.sin2piFix' 64 12 77 80 1234567 (2 ^ 20)
#eval Bench.sin2piFix' 96 12 77 80 1234567 (2 ^ 20)
#eval Bench.sin2piFix 96 12 77 80 1234567 (2 ^ 20)

import Experiments.KernelTrigBench
/-! Timing instance (not part of the default build).  Run:
  time lake env lean Experiments/Timing/Fixed96N10_32.lean
Arguments of `benchAll P n J N`: P fractional bits, Taylor terms n, J sines per point, N points. -/
set_option maxRecDepth 100000 in
example : Bench.benchAll' 96 10 80 32 = true := by decide +kernel

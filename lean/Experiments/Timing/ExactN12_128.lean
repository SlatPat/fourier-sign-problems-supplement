import Experiments.KernelTrigBench
/-! Timing instance (not part of the default build).  Run:
  time lake env lean Experiments/Timing/ExactN12_128.lean
Arguments of `benchAll P n J N`: P fractional bits, Taylor terms n, J sines per point, N points. -/
set_option maxRecDepth 100000 in
example : Bench.benchAll 64 12 80 128 = true := by decide +kernel

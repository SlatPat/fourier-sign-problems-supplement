import Experiments.KernelTrigBench
/-! Timing instance (not part of the default build).  Run:
  time lake env lean Experiments/Timing/ExactN8_256.lean -/
set_option maxRecDepth 100000 in
example : Bench.benchAll 64 8 80 256 = true := by decide +kernel

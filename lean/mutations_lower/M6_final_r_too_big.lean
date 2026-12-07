import LaueConstant.Lower.N12
-- mutation: the final numerical step with r = 0.844929 > 0.9192^2 = 0.84492864: must FAIL
example : (844929 / 1000000 : ℝ) ≤ ((9192 : ℝ) / 10000) ^ 2 := by norm_num

import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

example (a b : ℝ) : a ^ 2 + b ^ 2 ≥ 2 * a * b := by
  nlinarith [sq_nonneg (a - b)]

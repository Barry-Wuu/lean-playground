import RSBounds.HelfgottAppA.EBound
import TernaryGoldbach.Prelim.LambdaMu

/-!
# [H, (14.28)] at `x ≥ 3.577·10²⁵`: `E ≤ 3·10⁻¹¹ x`

`E = ∑_{n ≤ √x or n not prime} Λ(n)² η₊(n/x)²`. [H, §13.2, (14.28)] in the sharp form proved by
`RSBounds.HelfgottAppA.E_le_book_formula` (from `E_le_sharp`, Garald1/RSBounds):
`E ≤ (2.94325 log x + 5.12426) √x` for every `x ≥ 1`. Since `log x / √x` is decreasing for
`x ≥ e²`, at `x ≥ 3.577·10²⁵` we have `log x / √x ≤ 59 / 5.98·10¹²`, hence `E ≤ 3·10⁻¹¹ x`
(the sharp value at `3.577·10²⁵` is `≈ 2.981·10⁻¹¹ x`).
-/

open Finset
open scoped ArithmeticFunction.vonMangoldt

namespace TernaryGoldbach.MinorArcs

open TernaryGoldbach.Helfgott (etaPlus)

variable [Fact TernaryGoldbach.PlattGRH] in
/-- **[H, (14.28)] at the lowered threshold**: `E ≤ 3·10⁻¹¹ x` for `x ≥ 3.577·10²⁵`. -/
theorem E_le_14_28 {x : ℝ} (hx : 3.822e25 ≤ x) :
    ∑' n : ℕ, (if n.Prime ∧ √x < n then 0 else (Λ n * etaPlus (n / x)) ^ 2) ≤ 3e-11 * x := by
  have hx1 : 1 ≤ x := by linarith
  have hx0 : 0 < x := by linarith
  refine (_root_.RSBounds.HelfgottAppA.E_le_book_formula (fun n => (Prelim.psi_bounds n).1)
    (fun _ hy => Prelim.sum_vonMangoldt_nonprime_lt hy) hx1).trans ?_
  set s := √x with hs
  set L := Real.log x with hL
  have hs0 : 0 < s := Real.sqrt_pos.2 hx0
  have hss : s * s = x := Real.mul_self_sqrt hx0.le
  have hs12 : (5.98e12 : ℝ) ≤ s := by
    rw [hs]; exact Real.le_sqrt_of_sq_le (by norm_num; linarith)
  have hL0 : 0 ≤ L := Real.log_nonneg hx1
  have hLs : L / s ≤ 59 / 5.98e12 := by
    have he2 : Real.exp 2 ≤ (3.822e25 : ℝ) := by
      have := Real.exp_one_lt_d9
      have h : Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
      rw [h]; nlinarith [Real.exp_pos 1]
    have hanti := Real.log_div_sqrt_antitoneOn (Set.mem_Ici.2 he2) (Set.mem_Ici.2 (he2.trans hx)) hx
    simp only at hanti
    have hl : Real.log (3.822e25 : ℝ) ≤ 59 := by
      rw [Real.log_le_iff_le_exp (by norm_num)]
      have h1 : (2.7182818283 : ℝ) ≤ Real.exp 1 := le_of_lt Real.exp_one_gt_d9
      have h3 : (2.7182818283 : ℝ) ^ 58 ≤ Real.exp 1 ^ 58 := pow_le_pow_left₀ (by norm_num) h1 58
      have h4 : (3.822e25 : ℝ) ≤ (2.7182818283 : ℝ) ^ 58 * 2.7182818283 := by norm_num
      have h5 : 0 ≤ (2.7182818283 : ℝ) ^ 58 := by positivity
      have h6 := mul_le_mul h3 h1 (by norm_num : (0:ℝ) ≤ 2.7182818283) (by positivity : (0:ℝ) ≤ Real.exp 1 ^ 58)
      have e : Real.exp 59 = Real.exp 1 ^ 58 * Real.exp 1 := by
        rw [← Real.exp_nat_mul, ← Real.exp_add]; norm_num
      rw [e]
      linarith
    have hsq : (5.98e12 : ℝ) ≤ √(3.822e25 : ℝ) := Real.le_sqrt_of_sq_le (by norm_num)
    refine hanti.trans ?_
    calc Real.log (3.822e25 : ℝ) / √(3.822e25 : ℝ) ≤ 59 / √(3.822e25 : ℝ) :=
          div_le_div_of_nonneg_right hl (Real.sqrt_nonneg _)
      _ ≤ 59 / 5.98e12 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hsq
  have hLs' : L ≤ 59 / 5.98e12 * s := by rwa [div_le_iff₀ hs0] at hLs
  rw [← hss]
  nlinarith

end TernaryGoldbach.MinorArcs

import TernaryGoldbach.MinorArcs.NumericsAsymp

/-!
# `numerics_M`: the numerical inequality of the repaired minor-arc bound, for all `x ≥ 3.577·10²⁵`

Cells `cell0`–`cell16` (generated, `scripts/gen_cells.py`) cover `x ∈ [3.577·10²⁵, 4.9·10¹⁰¹`];
`asymp_goal` covers `x ≥ 4.9·10¹⁰¹`. Proved, with no `sorry`.
-/

namespace TernaryGoldbach.MinorArcs

theorem numerics_M {x : ℝ} (hx : 3.822e25 ≤ x) : NumericsGoal x := by
  unfold NumericsGoal
  rcases le_or_gt x 39200000000000000000000000 with h0 | h0
  · exact cell0 (by linarith) (by linarith)
  rcases le_or_gt x 49000000000000000000000000 with h1 | h1
  · exact cell1 (by linarith) (by linarith)
  rcases le_or_gt x 63700000000000000000000000 with h2 | h2
  · exact cell2 (by linarith) (by linarith)
  rcases le_or_gt x 83300000000000000000000000 with h3 | h3
  · exact cell3 (by linarith) (by linarith)
  rcases le_or_gt x 112700000000000000000000000 with h4 | h4
  · exact cell4 (by linarith) (by linarith)
  rcases le_or_gt x 156800000000000000000000000 with h5 | h5
  · exact cell5 (by linarith) (by linarith)
  rcases le_or_gt x 245000000000000000000000000 with h6 | h6
  · exact cell6 (by linarith) (by linarith)
  rcases le_or_gt x 490000000000000000000000000 with h7 | h7
  · exact cell7 (by linarith) (by linarith)
  rcases le_or_gt x 1470000000000000000000000000 with h8 | h8
  · exact cell8 (by linarith) (by linarith)
  rcases le_or_gt x 4900000000000000000000000000 with h9 | h9
  · exact cell9 (by linarith) (by linarith)
  rcases le_or_gt x 49000000000000000000000000000 with h10 | h10
  · exact cell10 (by linarith) (by linarith)
  rcases le_or_gt x 490000000000000000000000000000 with h11 | h11
  · exact cell11 (by linarith) (by linarith)
  rcases le_or_gt x 49000000000000000000000000000000 with h12 | h12
  · exact cell12 (by linarith) (by linarith)
  rcases le_or_gt x 490000000000000000000000000000000000 with h13 | h13
  · exact cell13 (by linarith) (by linarith)
  rcases le_or_gt x 49000000000000000000000000000000000000000000 with h14 | h14
  · exact cell14 (by linarith) (by linarith)
  rcases le_or_gt x 490000000000000000000000000000000000000000000000000000000000 with h15 | h15
  · exact cell15 (by linarith) (by linarith)
  rcases le_or_gt x 490000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 with h16 | h16
  · exact cell16 (by linarith) (by linarith)
  exact asymp_goal h16.le

end TernaryGoldbach.MinorArcs

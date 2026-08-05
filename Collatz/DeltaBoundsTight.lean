import Mathlib
import Collatz.DeltaBounds

/-!
# Tight certified rational bounds on `δ = log₂ 3 = Real.log 3 / Real.log 2`

This file extends `Collatz/DeltaBounds.lean` from the `d9` precision ceiling
(`≈ 10⁻⁹`) to a bracket of width `< 10⁻⁴³` around

  `δ := Real.log 3 / Real.log 2
      = 1.58496250072115618145373894394781650875981440769…`

## Method (identical engine to `DeltaBounds.lean`, higher order)

Both `log 2` and `log 3` are bounded via the Taylor-with-remainder estimate
`Real.abs_log_sub_add_sum_range_le`, exactly as `log_two_near_20` does, but at
the orders needed for `~10⁻⁴⁵` precision:

* `log 2` : `x = 1/2`, `n = 150` terms, remainder `≤ (1/2)^150 ≈ 7·10⁻⁴⁶`.
* `log 3` : rather than the slow `x = 2/3` series, use
  `log 3 = log 2 + ∑_{k≥1} (1/3)^k / k`
  (the `x = 1/3` series for `log(2/3) = log 2 - log 3`), which converges with
  ratio `1/3`; `n = 95` terms give remainder `≤ 1/(2·3^95) ≈ 2·10⁻⁴⁶`.

The finite rational sums are evaluated by `norm_num [Finset.sum_range_succ]`.
The rational bounds on `log 2`, `log 3` are then combined into bounds on `δ`
via `lt_div_iff₀ / div_lt_iff₀ (Real.log_two_pos)` + `linarith`, exactly as in
`DeltaBounds.delta_bounds`.

The proven bracket is
  `D_LO < δ < D_HI` with
  `D_LO = 158496250072115618145373894394781650875981440473979 / 10^50`
  `D_HI = 158496250072115618145373894394781650875981441064591 / 10^50`
so `D_HI - D_LO = 590612 / 10^56 ≈ 5.9·10⁻⁴⁵ < 10⁻⁴³`, and
`D_LO < δ < D_HI` is verified against the reference value above.
-/

namespace Collatz

open Real

/-! ## Taylor-with-remainder cores (sums kept symbolic here). -/

/-- `log 2` to order 150: `|log 2 - ∑_{i<150} (1/2)^(i+1)/(i+1)| ≤ 1/2^150`.
    Same proof shape as `DeltaBounds.log_two_near_20`, at `n = 150`. -/
theorem log_two_near_150 :
    |Real.log 2 - (∑ i ∈ Finset.range 150, (2⁻¹ : ℝ) ^ (i + 1) / (i + 1))| ≤ 1 / 2 ^ 150 := by
  have t : |(2⁻¹ : ℝ)| = 2⁻¹ := by rw [abs_of_pos]; norm_num
  have z := Real.abs_log_sub_add_sum_range_le (show |(2⁻¹ : ℝ)| < 1 by rw [t]; norm_num) 150
  rw [t, show (1 - (2 : ℝ)⁻¹) = (2 : ℝ)⁻¹ by norm_num, Real.log_inv, ← sub_eq_add_neg,
      _root_.abs_sub_comm] at z
  calc |Real.log 2 - (∑ i ∈ Finset.range 150, (2⁻¹ : ℝ) ^ (i + 1) / (i + 1))|
      ≤ (2⁻¹ : ℝ) ^ (150 + 1) / 2⁻¹ := z
    _ = 1 / 2 ^ 150 := by norm_num

/-- `log 3 - log 2` to order 95 via the `x = 1/3` series:
    `|log 3 - log 2 - ∑_{i<95} (1/3)^(i+1)/(i+1)| ≤ 1/(2·3^95)`. -/
theorem log_three_sub_two_near_95 :
    |Real.log 3 - Real.log 2 - (∑ i ∈ Finset.range 95, (3⁻¹ : ℝ) ^ (i + 1) / (i + 1))|
      ≤ 1 / (2 * 3 ^ 95) := by
  have t : |(3⁻¹ : ℝ)| = 3⁻¹ := by rw [abs_of_pos]; norm_num
  have z := Real.abs_log_sub_add_sum_range_le (show |(3⁻¹ : ℝ)| < 1 by rw [t]; norm_num) 95
  rw [t, show (1 - (3 : ℝ)⁻¹) = 2 / 3 by norm_num,
      Real.log_div (by norm_num) (by norm_num)] at z
  -- z : |∑ + (log 2 - log 3)| ≤ (3⁻¹)^(95+1) / (1 - 3⁻¹) ... with (1-3⁻¹) rewritten below
  rw [show (∑ i ∈ Finset.range 95, (3⁻¹ : ℝ) ^ (i + 1) / (i + 1)) + (Real.log 2 - Real.log 3)
        = -(Real.log 3 - Real.log 2 - (∑ i ∈ Finset.range 95, (3⁻¹ : ℝ) ^ (i + 1) / (i + 1)))
        by ring, abs_neg] at z
  calc |Real.log 3 - Real.log 2 - (∑ i ∈ Finset.range 95, (3⁻¹ : ℝ) ^ (i + 1) / (i + 1))|
      ≤ (3⁻¹ : ℝ) ^ (95 + 1) / (2 / 3) := z
    _ = 1 / (2 * 3 ^ 95) := by norm_num

/-! ## Rational bounds on `log 2` and `log 3`. -/

theorem log_two_lb :
    (173286795139986327354308030364544142018875033413749 : ℝ) /
      250000000000000000000000000000000000000000000000000 < Real.log 2 := by
  have key := log_two_near_150
  rw [abs_le] at key
  have hs :
      (173286795139986327354308030364544142018875033413749 : ℝ) /
          250000000000000000000000000000000000000000000000000
        < (∑ i ∈ Finset.range 150, (2⁻¹ : ℝ) ^ (i + 1) / (i + 1)) - 1 / 2 ^ 150 := by
    norm_num [Finset.sum_range_succ]
  linarith [key.1, hs]

theorem log_two_ub :
    Real.log 2 < (3465735902799726547086160607290882840377500675281473 : ℝ) /
      5000000000000000000000000000000000000000000000000000 := by
  have key := log_two_near_150
  rw [abs_le] at key
  have hs :
      (∑ i ∈ Finset.range 150, (2⁻¹ : ℝ) ^ (i + 1) / (i + 1)) + 1 / 2 ^ 150
        < (3465735902799726547086160607290882840377500675281473 : ℝ) /
          5000000000000000000000000000000000000000000000000000 := by
    norm_num [Finset.sum_range_succ]
  linarith [key.2, hs]

theorem log_three_lb :
    (5493061443340548456976226184612628523237452784396487 : ℝ) /
      5000000000000000000000000000000000000000000000000000 < Real.log 3 := by
  have key := log_three_sub_two_near_95
  rw [abs_le] at key
  have hs :
      (5493061443340548456976226184612628523237452784396487 : ℝ) /
          5000000000000000000000000000000000000000000000000000
        < (173286795139986327354308030364544142018875033413749 : ℝ) /
              250000000000000000000000000000000000000000000000000
          + (∑ i ∈ Finset.range 95, (3⁻¹ : ℝ) ^ (i + 1) / (i + 1)) - 1 / (2 * 3 ^ 95) := by
    norm_num [Finset.sum_range_succ]
  linarith [key.1, log_two_lb, hs]

theorem log_three_ub :
    Real.log 3 < (1373265360835137114244056546153157130809363198440119 : ℝ) /
      1250000000000000000000000000000000000000000000000000 := by
  have key := log_three_sub_two_near_95
  rw [abs_le] at key
  have hs :
      (3465735902799726547086160607290882840377500675281473 : ℝ) /
              5000000000000000000000000000000000000000000000000000
          + (∑ i ∈ Finset.range 95, (3⁻¹ : ℝ) ^ (i + 1) / (i + 1)) + 1 / (2 * 3 ^ 95)
        < (1373265360835137114244056546153157130809363198440119 : ℝ) /
          1250000000000000000000000000000000000000000000000000 := by
    norm_num [Finset.sum_range_succ]
  linarith [key.2, log_two_ub, hs]

/-! ## The tight bracket on `δ`. -/

/-- Certified lower bound: `D_LO < δ` with
    `D_LO = 158496250072115618145373894394781650875981440473979 / 10^50`. -/
theorem delta_lb :
    (158496250072115618145373894394781650875981440473979 : ℝ) /
      100000000000000000000000000000000000000000000000000 < Real.log 3 / Real.log 2 := by
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [lt_div_iff₀ h2]
  linarith [log_two_ub, log_three_lb]

/-- Certified upper bound: `δ < D_HI` with
    `D_HI = 158496250072115618145373894394781650875981441064591 / 10^50`. -/
theorem delta_ub :
    Real.log 3 / Real.log 2 < (158496250072115618145373894394781650875981441064591 : ℝ) /
      100000000000000000000000000000000000000000000000000 := by
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [div_lt_iff₀ h2]
  linarith [log_two_lb, log_three_ub]

/-- The two bounds combined: `D_LO < δ < D_HI`, width `< 10⁻⁴³`. -/
theorem delta_bounds_e43 :
    (158496250072115618145373894394781650875981440473979 : ℝ) /
        100000000000000000000000000000000000000000000000000 < Real.log 3 / Real.log 2 ∧
      Real.log 3 / Real.log 2 < (158496250072115618145373894394781650875981441064591 : ℝ) /
        100000000000000000000000000000000000000000000000000 :=
  ⟨delta_lb, delta_ub⟩

end Collatz

#print axioms Collatz.delta_lb
#print axioms Collatz.delta_ub

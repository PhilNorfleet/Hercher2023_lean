import Mathlib

/-!
# Certified rational bounds on `δ = log₂ 3 = Real.log 3 / Real.log 2`

This file establishes the certified-arithmetic foundation for bounding

  `δ := Real.log 3 / Real.log 2 ≈ 1.5849625007211562…`

to controlled precision in Lean 4 / Mathlib, as the enabling layer for the
numerical core of a Collatz theorem.

## Method

`δ = log 3 / log 2` with `log 2 > 0`. For positive rationals we have the
elementary equivalences (via `lt_div_iff₀` / `div_lt_iff₀`)

  `c < log 3 / log 2  ↔  c * log 2 < log 3`
  `log 3 / log 2 < c  ↔  log 3 < c * log 2`

so a two-sided bound on `δ` reduces to *linear* inequalities in `log 2` and
`log 3`, which are discharged from certified numeric bounds on those two
constants. Mathlib supplies such bounds:

* `Real.log_two_gt_d9`  : `0.6931471803 < log 2`
* `Real.log_two_lt_d9`  : `log 2 < 0.6931471808`
* `Real.log_three_gt_d9`: `1.0986122885 < log 3`
* `Real.log_three_lt_d9`: `log 3 < 1.0986122888`

all ultimately derived from the Taylor-with-remainder estimate
`Real.abs_log_sub_add_sum_range_le`, which bounds the truncated series for
`log (1 - x)` by `|x|^(n+1) / (1 - |x|)` and therefore reaches *arbitrary*
precision by increasing `n` (see `log_two_near_20` below).

The interval `(log 3 / log 2)` forced by the `d9` constants is
`(1.5849624999297…, 1.5849625015059…)`, of width `≈ 1.58e-9`; this is the
precision ceiling of the built-in constants. `delta_bounds_tight` achieves a
clean decimal bracket of width `3e-9` at that ceiling.
-/

namespace Collatz

open Real

/-- Warm-up lower base case: `3/2 < δ`, i.e. `2^3 < 3^2` (`8 < 9`).
    Proved exactly, independently of the numeric `d9` constants. -/
theorem delta_gt_half : (3 : ℝ) / 2 < Real.log 3 / Real.log 2 := by
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [lt_div_iff₀ h2]
  have e8 : Real.log 8 = 3 * Real.log 2 := by
    rw [show (8 : ℝ) = 2 ^ (3 : ℕ) by norm_num, Real.log_pow]; push_cast; ring
  have e9 : Real.log 9 = 2 * Real.log 3 := by
    rw [show (9 : ℝ) = 3 ^ (2 : ℕ) by norm_num, Real.log_pow]; push_cast; ring
  have hlt : Real.log 8 < Real.log 9 := Real.log_lt_log (by norm_num) (by norm_num)
  linarith [hlt, e8, e9]

/-- Warm-up upper base case: `δ < 2`, i.e. `3 < 2^2` (`3 < 4`).
    Proved exactly, independently of the numeric `d9` constants. -/
theorem delta_lt_two : Real.log 3 / Real.log 2 < 2 := by
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [div_lt_iff₀ h2]
  have e4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]; push_cast; ring
  have hlt : Real.log 3 < Real.log 4 := Real.log_lt_log (by norm_num) (by norm_num)
  linarith [hlt, e4]

/-- Two-sided bound bracketing `δ` by the continued-fraction convergents
    `1054/665` (below) and `485/306` (above), of width `≈ 4.9e-6`.

    (Note: `1054/665 ≈ 1.5849624` and `485/306 ≈ 1.5849673`; these are the
    8th and 7th convergents of `δ`. The value `665/419 ≈ 1.5871` mentioned in
    some drafts is *not* a lower bracket — it lies above `δ`.) -/
theorem delta_bounds :
    (1054 : ℝ) / 665 < Real.log 3 / Real.log 2 ∧
      Real.log 3 / Real.log 2 < (485 : ℝ) / 306 := by
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨?_, ?_⟩
  · rw [lt_div_iff₀ h2]; linarith [Real.log_two_lt_d9, Real.log_three_gt_d9]
  · rw [div_lt_iff₀ h2]; linarith [Real.log_two_gt_d9, Real.log_three_lt_d9]

/-- Tight decimal bracket at the precision ceiling of the built-in `d9`
    constants: `1.584962499 < δ < 1.584962502`, width `3e-9`. -/
theorem delta_bounds_tight :
    (1584962499 : ℝ) / 10 ^ 9 < Real.log 3 / Real.log 2 ∧
      Real.log 3 / Real.log 2 < (1584962502 : ℝ) / 10 ^ 9 := by
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨?_, ?_⟩
  · rw [lt_div_iff₀ h2]; linarith [Real.log_two_lt_d9, Real.log_three_gt_d9]
  · rw [div_lt_iff₀ h2]; linarith [Real.log_two_gt_d9, Real.log_three_lt_d9]

/-- Scaling demonstration: the same Taylor-with-remainder engine used for the
    `d9` constants reaches `≈ 10⁻²⁰` for `log 2` merely by taking `n = 67`
    terms (`x = 1/2`, remainder `≤ 2⁻⁶⁷ < 10⁻²⁰`). This certifies that the
    method is precision-agnostic: the only cost of higher precision is a longer
    (kernel-checkable) rational sum. -/
theorem log_two_near_20 :
    |Real.log 2 - (∑ i ∈ Finset.range 67, (2⁻¹ : ℝ) ^ (i + 1) / (i + 1))| ≤ 1 / 2 ^ 67 := by
  have t : |(2⁻¹ : ℝ)| = 2⁻¹ := by rw [abs_of_pos]; norm_num
  have z := Real.abs_log_sub_add_sum_range_le (show |(2⁻¹ : ℝ)| < 1 by rw [t]; norm_num) 67
  rw [t, show (1 - (2 : ℝ)⁻¹) = (2 : ℝ)⁻¹ by norm_num, Real.log_inv, ← sub_eq_add_neg,
      _root_.abs_sub_comm] at z
  calc |Real.log 2 - (∑ i ∈ Finset.range 67, (2⁻¹ : ℝ) ^ (i + 1) / (i + 1))|
      ≤ (2⁻¹ : ℝ) ^ (67 + 1) / 2⁻¹ := z
    _ = 1 / 2 ^ 67 := by norm_num

end Collatz

#print axioms Collatz.delta_gt_half
#print axioms Collatz.delta_lt_two
#print axioms Collatz.delta_bounds
#print axioms Collatz.delta_bounds_tight
#print axioms Collatz.log_two_near_20

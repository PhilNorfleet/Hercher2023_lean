import Mathlib
import Collatz.CFBestApprox
import Collatz.DeltaBoundsTight
import Collatz.DeltaConvergents
import Collatz.DeltaCFDepth

/-! # CF depth tower for δ = log₂3, closed-form complete-quotient levels 0..36 -/

namespace Collatz.CFDepth36
open GenContFract
open GenContFract (of)

/-- The complete-quotient (Gauss iterate) sequence of δ: `dtail 0 = δ`,
    `dtail (k+1) = (Int.fract (dtail k))⁻¹`. -/
noncomputable def dtail : ℕ → ℝ
  | 0 => (Real.log 3 / Real.log 2)
  | (k+1) => (Int.fract (dtail k))⁻¹

theorem dtail_den_pos_0 : (0:ℝ) < (1 : ℝ) + (0)*(Real.log 3 / Real.log 2) := by
  nlinarith [Collatz.delta_lb, Collatz.delta_ub]
theorem dtail_closed_0 : dtail 0 = ((0 : ℝ) + (1)*(Real.log 3 / Real.log 2)) / ((1 : ℝ) + (0)*(Real.log 3 / Real.log 2)) := by
  show (Real.log 3 / Real.log 2) = _
  rw [eq_div_iff (dtail_den_pos_0).ne']; ring
theorem dtail_lb_0 : (1 : ℝ) < dtail 0 := by
  rw [dtail_closed_0, lt_div_iff₀ dtail_den_pos_0]
  nlinarith [Collatz.delta_lb, Collatz.delta_ub]
theorem dtail_ub_0 : dtail 0 < (2 : ℝ) := by
  rw [dtail_closed_0, div_lt_iff₀ dtail_den_pos_0]
  nlinarith [Collatz.delta_lb, Collatz.delta_ub]
theorem dtail_floor_0 : ⌊dtail 0⌋ = (1 : ℤ) := by
  rw [Int.floor_eq_iff]
  refine ⟨?_, ?_⟩
  · push_cast; linarith [dtail_lb_0]
  · push_cast; linarith [dtail_ub_0]
theorem dtail_fract_ne_0 : Int.fract (dtail 0) ≠ 0 := by
  rw [Int.fract, dtail_floor_0]
  have hlb := dtail_lb_0
  push_cast at hlb ⊢
  exact sub_ne_zero.mpr (ne_of_gt hlb)

theorem dtail_den_pos_1 : (0:ℝ) < (-1 : ℝ) + (1)*(Real.log 3 / Real.log 2) := by
  nlinarith [Collatz.delta_lb, Collatz.delta_ub]
theorem dtail_closed_1 : dtail 1 = ((1 : ℝ) + (0)*(Real.log 3 / Real.log 2)) / ((-1 : ℝ) + (1)*(Real.log 3 / Real.log 2)) := by
  have hd0 : ((1 : ℝ) + (0)*(Real.log 3 / Real.log 2)) ≠ 0 := (dtail_den_pos_0).ne'
  have key : dtail 1 = (dtail 0 - (1 : ℝ))⁻¹ := by
    rw [show dtail 1 = (Int.fract (dtail 0))⁻¹ from rfl, Int.fract, dtail_floor_0]
    push_cast; ring
  have hstep : ((0 : ℝ) + (1)*(Real.log 3 / Real.log 2)) / ((1 : ℝ) + (0)*(Real.log 3 / Real.log 2)) - (1 : ℝ)
      = ((-1 : ℝ) + (1)*(Real.log 3 / Real.log 2))/((1 : ℝ) + (0)*(Real.log 3 / Real.log 2)) := by
    rw [eq_div_iff hd0, sub_mul, div_mul_cancel₀ _ hd0]; ring
  rw [key, dtail_closed_0, hstep, inv_div]
theorem dtail_lb_1 : (1 : ℝ) < dtail 1 := by
  rw [dtail_closed_1, lt_div_iff₀ dtail_den_pos_1]
  nlinarith [Collatz.delta_lb, Collatz.delta_ub]
theorem dtail_ub_1 : dtail 1 < (2 : ℝ) := by
  rw [dtail_closed_1, div_lt_iff₀ dtail_den_pos_1]
  nlinarith [Collatz.delta_lb, Collatz.delta_ub]
theorem dtail_floor_1 : ⌊dtail 1⌋ = (1 : ℤ) := by
  rw [Int.floor_eq_iff]
  refine ⟨?_, ?_⟩
  · push_cast; linarith [dtail_lb_1]
  · push_cast; linarith [dtail_ub_1]
theorem dtail_fract_ne_1 : Int.fract (dtail 1) ≠ 0 := by
  rw [Int.fract, dtail_floor_1]
  have hlb := dtail_lb_1
  push_cast at hlb ⊢
  exact sub_ne_zero.mpr (ne_of_gt hlb)

theorem dtail_den_pos_2 : (0:ℝ) < (2 : ℝ) + (-1)*(Real.log 3 / Real.log 2) := by
  nlinarith [Collatz.delta_lb, Collatz.delta_ub]
theorem dtail_closed_2 : dtail 2 = ((-1 : ℝ) + (1)*(Real.log 3 / Real.log 2)) / ((2 : ℝ) + (-1)*(Real.log 3 / Real.log 2)) := by
  have hd0 : ((-1 : ℝ) + (1)*(Real.log 3 / Real.log 2)) ≠ 0 := (dtail_den_pos_1).ne'
  have key : dtail 2 = (dtail 1 - (1 : ℝ))⁻¹ := by
    rw [show dtail 2 = (Int.fract (dtail 1))⁻¹ from rfl, Int.fract, dtail_floor_1]
    push_cast; ring
  have hstep : ((1 : ℝ) + (0)*(Real.log 3 / Real.log 2)) / ((-1 : ℝ) + (1)*(Real.log 3 / Real.log 2)) - (1 : ℝ)
      = ((2 : ℝ) + (-1)*(Real.log 3 / Real.log 2))/((-1 : ℝ) + (1)*(Real.log 3 / Real.log 2)) := by
    rw [eq_div_iff hd0, sub_mul, div_mul_cancel₀ _ hd0]; ring
  rw [key, dtail_closed_1, hstep, inv_div]
theorem dtail_lb_2 : (1 : ℝ) < dtail 2 := by
  rw [dtail_closed_2, lt_div_iff₀ dtail_den_pos_2]
  nlinarith [Collatz.delta_lb, Collatz.delta_ub]
theorem dtail_ub_2 : dtail 2 < (2 : ℝ) := by
  rw [dtail_closed_2, div_lt_iff₀ dtail_den_pos_2]
  nlinarith [Collatz.delta_lb, Collatz.delta_ub]
theorem dtail_floor_2 : ⌊dtail 2⌋ = (1 : ℤ) := by
  rw [Int.floor_eq_iff]
  refine ⟨?_, ?_⟩
  · push_cast; linarith [dtail_lb_2]
  · push_cast; linarith [dtail_ub_2]
theorem dtail_fract_ne_2 : Int.fract (dtail 2) ≠ 0 := by
  rw [Int.fract, dtail_floor_2]
  have hlb := dtail_lb_2
  push_cast at hlb ⊢
  exact sub_ne_zero.mpr (ne_of_gt hlb)

theorem dtail_den_pos_3 : (0:ℝ) < (-3 : ℝ) + (2)*(Real.log 3 / Real.log 2) := by
  nlinarith [Collatz.delta_lb, Collatz.delta_ub]
theorem dtail_closed_3 : dtail 3 = ((2 : ℝ) + (-1)*(Real.log 3 / Real.log 2)) / ((-3 : ℝ) + (2)*(Real.log 3 / Real.log 2)) := by
  have hd0 : ((2 : ℝ) + (-1)*(Real.log 3 / Real.log 2)) ≠ 0 := (dtail_den_pos_2).ne'
  have key : dtail 3 = (dtail 2 - (1 : ℝ))⁻¹ := by
    rw [show dtail 3 = (Int.fract (dtail 2))⁻¹ from rfl, Int.fract, dtail_floor_2]
    push_cast; ring
  have hstep : ((-1 : ℝ) + (1)*(Real.log 3 / Real.log 2)) / ((2 : ℝ) + (-1)*(Real.log 3 / Real.log 2)) - (1 : ℝ)
      = ((-3 : ℝ) + (2)*(Real.log 3 / Real.log 2))/((2 : ℝ) + (-1)*(Real.log 3 / Real.log 2)) := by
    rw [eq_div_iff hd0, sub_mul, div_mul_cancel₀ _ hd0]; ring
  rw [key, dtail_closed_2, hstep, inv_div]
theorem dtail_lb_3 : (2 : ℝ) < dtail 3 := by
  rw [dtail_closed_3, lt_div_iff₀ dtail_den_pos_3]
  nlinarith [Collatz.delta_lb, Collatz.delta_ub]
theorem dtail_ub_3 : dtail 3 < (3 : ℝ) := by
  rw [dtail_closed_3, div_lt_iff₀ dtail_den_pos_3]
  nlinarith [Collatz.delta_lb, Collatz.delta_ub]
theorem dtail_floor_3 : ⌊dtail 3⌋ = (2 : ℤ) := by
  rw [Int.floor_eq_iff]
  refine ⟨?_, ?_⟩
  · push_cast; linarith [dtail_lb_3]
  · push_cast; linarith [dtail_ub_3]
theorem dtail_fract_ne_3 : Int.fract (dtail 3) ≠ 0 := by
  rw [Int.fract, dtail_floor_3]
  have hlb := dtail_lb_3
  push_cast at hlb ⊢
  exact sub_ne_zero.mpr (ne_of_gt hlb)

theorem dtail_den_pos_4 : (0:ℝ) < (8 : ℝ) + (-5)*(Real.log 3 / Real.log 2) := by
  nlinarith [Collatz.delta_lb, Collatz.delta_ub]
theorem dtail_closed_4 : dtail 4 = ((-3 : ℝ) + (2)*(Real.log 3 / Real.log 2)) / ((8 : ℝ) + (-5)*(Real.log 3 / Real.log 2)) := by
  have hd0 : ((-3 : ℝ) + (2)*(Real.log 3 / Real.log 2)) ≠ 0 := (dtail_den_pos_3).ne'
  have key : dtail 4 = (dtail 3 - (2 : ℝ))⁻¹ := by
    rw [show dtail 4 = (Int.fract (dtail 3))⁻¹ from rfl, Int.fract, dtail_floor_3]
    push_cast; ring
  have hstep : ((2 : ℝ) + (-1)*(Real.log 3 / Real.log 2)) / ((-3 : ℝ) + (2)*(Real.log 3 / Real.log 2)) - (2 : ℝ)
      = ((8 : ℝ) + (-5)*(Real.log 3 / Real.log 2))/((-3 : ℝ) + (2)*(Real.log 3 / Real.log 2)) := by
    rw [eq_div_iff hd0, sub_mul, div_mul_cancel₀ _ hd0]; ring
  rw [key, dtail_closed_3, hstep, inv_div]
theorem dtail_lb_4 : (2 : ℝ) < dtail 4 := by
  rw [dtail_closed_4, lt_div_iff₀ dtail_den_pos_4]
  nlinarith [Collatz.delta_lb, Collatz.delta_ub]
theorem dtail_ub_4 : dtail 4 < (3 : ℝ) := by
  rw [dtail_closed_4, div_lt_iff₀ dtail_den_pos_4]
  nlinarith [Collatz.delta_lb, Collatz.delta_ub]
theorem dtail_floor_4 : ⌊dtail 4⌋ = (2 : ℤ) := by
  rw [Int.floor_eq_iff]
  refine ⟨?_, ?_⟩
  · push_cast; linarith [dtail_lb_4]
  · push_cast; linarith [dtail_ub_4]
theorem dtail_fract_ne_4 : Int.fract (dtail 4) ≠ 0 := by
  rw [Int.fract, dtail_floor_4]
  have hlb := dtail_lb_4
  push_cast at hlb ⊢
  exact sub_ne_zero.mpr (ne_of_gt hlb)

theorem dtail_den_pos_5 : (0:ℝ) < (-19 : ℝ) + (12)*(Real.log 3 / Real.log 2) := by
  nlinarith [Collatz.delta_lb, Collatz.delta_ub]
theorem dtail_closed_5 : dtail 5 = ((8 : ℝ) + (-5)*(Real.log 3 / Real.log 2)) / ((-19 : ℝ) + (12)*(Real.log 3 / Real.log 2)) := by
  have hd0 : ((8 : ℝ) + (-5)*(Real.log 3 / Real.log 2)) ≠ 0 := (dtail_den_pos_4).ne'
  have key : dtail 5 = (dtail 4 - (2 : ℝ))⁻¹ := by
    rw [show dtail 5 = (Int.fract (dtail 4))⁻¹ from rfl, Int.fract, dtail_floor_4]
    push_cast; ring
  have hstep : ((-3 : ℝ) + (2)*(Real.log 3 / Real.log 2)) / ((8 : ℝ) + (-5)*(Real.log 3 / Real.log 2)) - (2 : ℝ)
      = ((-19 : ℝ) + (12)*(Real.log 3 / Real.log 2))/((8 : ℝ) + (-5)*(Real.log 3 / Real.log 2)) := by
    rw [eq_div_iff hd0, sub_mul, div_mul_cancel₀ _ hd0]; ring
  rw [key, dtail_closed_4, hstep, inv_div]
theorem dtail_lb_5 : (3 : ℝ) < dtail 5 := by
  rw [dtail_closed_5, lt_div_iff₀ dtail_den_pos_5]
  nlinarith [Collatz.delta_lb, Collatz.delta_ub]
theorem dtail_ub_5 : dtail 5 < (4 : ℝ) := by
  rw [dtail_closed_5, div_lt_iff₀ dtail_den_pos_5]
  nlinarith [Collatz.delta_lb, Collatz.delta_ub]
theorem dtail_floor_5 : ⌊dtail 5⌋ = (3 : ℤ) := by
  rw [Int.floor_eq_iff]
  refine ⟨?_, ?_⟩
  · push_cast; linarith [dtail_lb_5]
  · push_cast; linarith [dtail_ub_5]
theorem dtail_fract_ne_5 : Int.fract (dtail 5) ≠ 0 := by
  rw [Int.fract, dtail_floor_5]
  have hlb := dtail_lb_5
  push_cast at hlb ⊢
  exact sub_ne_zero.mpr (ne_of_gt hlb)

theorem dtail_den_pos_6 : (0:ℝ) < (65 : ℝ) + (-41)*(Real.log 3 / Real.log 2) := by
  nlinarith [Collatz.delta_lb, Collatz.delta_ub]
theorem dtail_closed_6 : dtail 6 = ((-19 : ℝ) + (12)*(Real.log 3 / Real.log 2)) / ((65 : ℝ) + (-41)*(Real.log 3 / Real.log 2)) := by
  have hd0 : ((-19 : ℝ) + (12)*(Real.log 3 / Real.log 2)) ≠ 0 := (dtail_den_pos_5).ne'
  have key : dtail 6 = (dtail 5 - (3 : ℝ))⁻¹ := by
    rw [show dtail 6 = (Int.fract (dtail 5))⁻¹ from rfl, Int.fract, dtail_floor_5]
    push_cast; ring
  have hstep : ((8 : ℝ) + (-5)*(Real.log 3 / Real.log 2)) / ((-19 : ℝ) + (12)*(Real.log 3 / Real.log 2)) - (3 : ℝ)
      = ((65 : ℝ) + (-41)*(Real.log 3 / Real.log 2))/((-19 : ℝ) + (12)*(Real.log 3 / Real.log 2)) := by
    rw [eq_div_iff hd0, sub_mul, div_mul_cancel₀ _ hd0]; ring
  rw [key, dtail_closed_5, hstep, inv_div]
theorem dtail_lb_6 : (1 : ℝ) < dtail 6 := by
  rw [dtail_closed_6, lt_div_iff₀ dtail_den_pos_6]
  nlinarith [Collatz.delta_lb, Collatz.delta_ub]
theorem dtail_ub_6 : dtail 6 < (2 : ℝ) := by
  rw [dtail_closed_6, div_lt_iff₀ dtail_den_pos_6]
  nlinarith [Collatz.delta_lb, Collatz.delta_ub]
theorem dtail_floor_6 : ⌊dtail 6⌋ = (1 : ℤ) := by
  rw [Int.floor_eq_iff]
  refine ⟨?_, ?_⟩
  · push_cast; linarith [dtail_lb_6]
  · push_cast; linarith [dtail_ub_6]
theorem dtail_fract_ne_6 : Int.fract (dtail 6) ≠ 0 := by
  rw [Int.fract, dtail_floor_6]
  have hlb := dtail_lb_6
  push_cast at hlb ⊢
  exact sub_ne_zero.mpr (ne_of_gt hlb)

theorem dtail_den_pos_7 : (0:ℝ) < (-84 : ℝ) + (53)*(Real.log 3 / Real.log 2) := by
  nlinarith [Collatz.delta_lb, Collatz.delta_ub]
theorem dtail_closed_7 : dtail 7 = ((65 : ℝ) + (-41)*(Real.log 3 / Real.log 2)) / ((-84 : ℝ) + (53)*(Real.log 3 / Real.log 2)) := by
  have hd0 : ((65 : ℝ) + (-41)*(Real.log 3 / Real.log 2)) ≠ 0 := (dtail_den_pos_6).ne'
  have key : dtail 7 = (dtail 6 - (1 : ℝ))⁻¹ := by
    rw [show dtail 7 = (Int.fract (dtail 6))⁻¹ from rfl, Int.fract, dtail_floor_6]
    push_cast; ring
  have hstep : ((-19 : ℝ) + (12)*(Real.log 3 / Real.log 2)) / ((65 : ℝ) + (-41)*(Real.log 3 / Real.log 2)) - (1 : ℝ)
      = ((-84 : ℝ) + (53)*(Real.log 3 / Real.log 2))/((65 : ℝ) + (-41)*(Real.log 3 / Real.log 2)) := by
    rw [eq_div_iff hd0, sub_mul, div_mul_cancel₀ _ hd0]; ring
  rw [key, dtail_closed_6, hstep, inv_div]
theorem dtail_lb_7 : (5 : ℝ) < dtail 7 := by
  rw [dtail_closed_7, lt_div_iff₀ dtail_den_pos_7]
  nlinarith [Collatz.delta_lb, Collatz.delta_ub]
theorem dtail_ub_7 : dtail 7 < (6 : ℝ) := by
  rw [dtail_closed_7, div_lt_iff₀ dtail_den_pos_7]
  nlinarith [Collatz.delta_lb, Collatz.delta_ub]
theorem dtail_floor_7 : ⌊dtail 7⌋ = (5 : ℤ) := by
  rw [Int.floor_eq_iff]
  refine ⟨?_, ?_⟩
  · push_cast; linarith [dtail_lb_7]
  · push_cast; linarith [dtail_ub_7]
theorem dtail_fract_ne_7 : Int.fract (dtail 7) ≠ 0 := by
  rw [Int.fract, dtail_floor_7]
  have hlb := dtail_lb_7
  push_cast at hlb ⊢
  exact sub_ne_zero.mpr (ne_of_gt hlb)

theorem dtail_den_pos_8 : (0:ℝ) < (485 : ℝ) + (-306)*(Real.log 3 / Real.log 2) := by
  nlinarith [Collatz.delta_lb, Collatz.delta_ub]
theorem dtail_closed_8 : dtail 8 = ((-84 : ℝ) + (53)*(Real.log 3 / Real.log 2)) / ((485 : ℝ) + (-306)*(Real.log 3 / Real.log 2)) := by
  have hd0 : ((-84 : ℝ) + (53)*(Real.log 3 / Real.log 2)) ≠ 0 := (dtail_den_pos_7).ne'
  have key : dtail 8 = (dtail 7 - (5 : ℝ))⁻¹ := by
    rw [show dtail 8 = (Int.fract (dtail 7))⁻¹ from rfl, Int.fract, dtail_floor_7]
    push_cast; ring
  have hstep : ((65 : ℝ) + (-41)*(Real.log 3 / Real.log 2)) / ((-84 : ℝ) + (53)*(Real.log 3 / Real.log 2)) - (5 : ℝ)
      = ((485 : ℝ) + (-306)*(Real.log 3 / Real.log 2))/((-84 : ℝ) + (53)*(Real.log 3 / Real.log 2)) := by
    rw [eq_div_iff hd0, sub_mul, div_mul_cancel₀ _ hd0]; ring
  rw [key, dtail_closed_7, hstep, inv_div]
theorem dtail_lb_8 : (2 : ℝ) < dtail 8 := by
  rw [dtail_closed_8, lt_div_iff₀ dtail_den_pos_8]
  nlinarith [Collatz.delta_lb, Collatz.delta_ub]
theorem dtail_ub_8 : dtail 8 < (3 : ℝ) := by
  rw [dtail_closed_8, div_lt_iff₀ dtail_den_pos_8]
  nlinarith [Collatz.delta_lb, Collatz.delta_ub]
theorem dtail_floor_8 : ⌊dtail 8⌋ = (2 : ℤ) := by
  rw [Int.floor_eq_iff]
  refine ⟨?_, ?_⟩
  · push_cast; linarith [dtail_lb_8]
  · push_cast; linarith [dtail_ub_8]
theorem dtail_fract_ne_8 : Int.fract (dtail 8) ≠ 0 := by
  rw [Int.fract, dtail_floor_8]
  have hlb := dtail_lb_8
  push_cast at hlb ⊢
  exact sub_ne_zero.mpr (ne_of_gt hlb)

theorem dtail_den_pos_9 : (0:ℝ) < (-1054 : ℝ) + (665)*(Real.log 3 / Real.log 2) := by
  nlinarith [Collatz.delta_lb, Collatz.delta_ub]
theorem dtail_closed_9 : dtail 9 = ((485 : ℝ) + (-306)*(Real.log 3 / Real.log 2)) / ((-1054 : ℝ) + (665)*(Real.log 3 / Real.log 2)) := by
  have hd0 : ((485 : ℝ) + (-306)*(Real.log 3 / Real.log 2)) ≠ 0 := (dtail_den_pos_8).ne'
  have key : dtail 9 = (dtail 8 - (2 : ℝ))⁻¹ := by
    rw [show dtail 9 = (Int.fract (dtail 8))⁻¹ from rfl, Int.fract, dtail_floor_8]
    push_cast; ring
  have hstep : ((-84 : ℝ) + (53)*(Real.log 3 / Real.log 2)) / ((485 : ℝ) + (-306)*(Real.log 3 / Real.log 2)) - (2 : ℝ)
      = ((-1054 : ℝ) + (665)*(Real.log 3 / Real.log 2))/((485 : ℝ) + (-306)*(Real.log 3 / Real.log 2)) := by
    rw [eq_div_iff hd0, sub_mul, div_mul_cancel₀ _ hd0]; ring
  rw [key, dtail_closed_8, hstep, inv_div]
theorem dtail_lb_9 : (23 : ℝ) < dtail 9 := by
  rw [dtail_closed_9, lt_div_iff₀ dtail_den_pos_9]
  nlinarith [Collatz.delta_lb, Collatz.delta_ub]
theorem dtail_ub_9 : dtail 9 < (24 : ℝ) := by
  rw [dtail_closed_9, div_lt_iff₀ dtail_den_pos_9]
  nlinarith [Collatz.delta_lb, Collatz.delta_ub]
theorem dtail_floor_9 : ⌊dtail 9⌋ = (23 : ℤ) := by
  rw [Int.floor_eq_iff]
  refine ⟨?_, ?_⟩
  · push_cast; linarith [dtail_lb_9]
  · push_cast; linarith [dtail_ub_9]
theorem dtail_fract_ne_9 : Int.fract (dtail 9) ≠ 0 := by
  rw [Int.fract, dtail_floor_9]
  have hlb := dtail_lb_9
  push_cast at hlb ⊢
  exact sub_ne_zero.mpr (ne_of_gt hlb)

theorem dtail_den_pos_10 : (0:ℝ) < (24727 : ℝ) + (-15601)*(Real.log 3 / Real.log 2) := by
  nlinarith [Collatz.delta_lb, Collatz.delta_ub]
theorem dtail_closed_10 : dtail 10 = ((-1054 : ℝ) + (665)*(Real.log 3 / Real.log 2)) / ((24727 : ℝ) + (-15601)*(Real.log 3 / Real.log 2)) := by
  have hd0 : ((-1054 : ℝ) + (665)*(Real.log 3 / Real.log 2)) ≠ 0 := (dtail_den_pos_9).ne'
  have key : dtail 10 = (dtail 9 - (23 : ℝ))⁻¹ := by
    rw [show dtail 10 = (Int.fract (dtail 9))⁻¹ from rfl, Int.fract, dtail_floor_9]
    push_cast; ring
  have hstep : ((485 : ℝ) + (-306)*(Real.log 3 / Real.log 2)) / ((-1054 : ℝ) + (665)*(Real.log 3 / Real.log 2)) - (23 : ℝ)
      = ((24727 : ℝ) + (-15601)*(Real.log 3 / Real.log 2))/((-1054 : ℝ) + (665)*(Real.log 3 / Real.log 2)) := by
    rw [eq_div_iff hd0, sub_mul, div_mul_cancel₀ _ hd0]; ring
  rw [key, dtail_closed_9, hstep, inv_div]
theorem dtail_lb_10 : (2 : ℝ) < dtail 10 := by
  rw [dtail_closed_10, lt_div_iff₀ dtail_den_pos_10]
  nlinarith [Collatz.delta_lb, Collatz.delta_ub]
theorem dtail_ub_10 : dtail 10 < (3 : ℝ) := by
  rw [dtail_closed_10, div_lt_iff₀ dtail_den_pos_10]
  nlinarith [Collatz.delta_lb, Collatz.delta_ub]
theorem dtail_floor_10 : ⌊dtail 10⌋ = (2 : ℤ) := by
  rw [Int.floor_eq_iff]
  refine ⟨?_, ?_⟩
  · push_cast; linarith [dtail_lb_10]
  · push_cast; linarith [dtail_ub_10]
theorem dtail_fract_ne_10 : Int.fract (dtail 10) ≠ 0 := by
  rw [Int.fract, dtail_floor_10]
  have hlb := dtail_lb_10
  push_cast at hlb ⊢
  exact sub_ne_zero.mpr (ne_of_gt hlb)

theorem dtail_den_pos_11 : (0:ℝ) < (-50508 : ℝ) + (31867)*(Real.log 3 / Real.log 2) := by
  nlinarith [Collatz.delta_lb, Collatz.delta_ub]
theorem dtail_closed_11 : dtail 11 = ((24727 : ℝ) + (-15601)*(Real.log 3 / Real.log 2)) / ((-50508 : ℝ) + (31867)*(Real.log 3 / Real.log 2)) := by
  have hd0 : ((24727 : ℝ) + (-15601)*(Real.log 3 / Real.log 2)) ≠ 0 := (dtail_den_pos_10).ne'
  have key : dtail 11 = (dtail 10 - (2 : ℝ))⁻¹ := by
    rw [show dtail 11 = (Int.fract (dtail 10))⁻¹ from rfl, Int.fract, dtail_floor_10]
    push_cast; ring
  have hstep : ((-1054 : ℝ) + (665)*(Real.log 3 / Real.log 2)) / ((24727 : ℝ) + (-15601)*(Real.log 3 / Real.log 2)) - (2 : ℝ)
      = ((-50508 : ℝ) + (31867)*(Real.log 3 / Real.log 2))/((24727 : ℝ) + (-15601)*(Real.log 3 / Real.log 2)) := by
    rw [eq_div_iff hd0, sub_mul, div_mul_cancel₀ _ hd0]; ring
  rw [key, dtail_closed_10, hstep, inv_div]
theorem dtail_lb_11 : (2 : ℝ) < dtail 11 := by
  rw [dtail_closed_11, lt_div_iff₀ dtail_den_pos_11]
  nlinarith [Collatz.delta_lb, Collatz.delta_ub]
theorem dtail_ub_11 : dtail 11 < (3 : ℝ) := by
  rw [dtail_closed_11, div_lt_iff₀ dtail_den_pos_11]
  nlinarith [Collatz.delta_lb, Collatz.delta_ub]
theorem dtail_floor_11 : ⌊dtail 11⌋ = (2 : ℤ) := by
  rw [Int.floor_eq_iff]
  refine ⟨?_, ?_⟩
  · push_cast; linarith [dtail_lb_11]
  · push_cast; linarith [dtail_ub_11]
theorem dtail_fract_ne_11 : Int.fract (dtail 11) ≠ 0 := by
  rw [Int.fract, dtail_floor_11]
  have hlb := dtail_lb_11
  push_cast at hlb ⊢
  exact sub_ne_zero.mpr (ne_of_gt hlb)

theorem dtail_den_pos_12 : (0:ℝ) < (125743 : ℝ) + (-79335)*(Real.log 3 / Real.log 2) := by
  nlinarith [Collatz.delta_lb, Collatz.delta_ub]
theorem dtail_closed_12 : dtail 12 = ((-50508 : ℝ) + (31867)*(Real.log 3 / Real.log 2)) / ((125743 : ℝ) + (-79335)*(Real.log 3 / Real.log 2)) := by
  have hd0 : ((-50508 : ℝ) + (31867)*(Real.log 3 / Real.log 2)) ≠ 0 := (dtail_den_pos_11).ne'
  have key : dtail 12 = (dtail 11 - (2 : ℝ))⁻¹ := by
    rw [show dtail 12 = (Int.fract (dtail 11))⁻¹ from rfl, Int.fract, dtail_floor_11]
    push_cast; ring
  have hstep : ((24727 : ℝ) + (-15601)*(Real.log 3 / Real.log 2)) / ((-50508 : ℝ) + (31867)*(Real.log 3 / Real.log 2)) - (2 : ℝ)
      = ((125743 : ℝ) + (-79335)*(Real.log 3 / Real.log 2))/((-50508 : ℝ) + (31867)*(Real.log 3 / Real.log 2)) := by
    rw [eq_div_iff hd0, sub_mul, div_mul_cancel₀ _ hd0]; ring
  rw [key, dtail_closed_11, hstep, inv_div]
theorem dtail_lb_12 : (1 : ℝ) < dtail 12 := by
  rw [dtail_closed_12, lt_div_iff₀ dtail_den_pos_12]
  nlinarith [Collatz.delta_lb, Collatz.delta_ub]
theorem dtail_ub_12 : dtail 12 < (2 : ℝ) := by
  rw [dtail_closed_12, div_lt_iff₀ dtail_den_pos_12]
  nlinarith [Collatz.delta_lb, Collatz.delta_ub]
theorem dtail_floor_12 : ⌊dtail 12⌋ = (1 : ℤ) := by
  rw [Int.floor_eq_iff]
  refine ⟨?_, ?_⟩
  · push_cast; linarith [dtail_lb_12]
  · push_cast; linarith [dtail_ub_12]
theorem dtail_fract_ne_12 : Int.fract (dtail 12) ≠ 0 := by
  rw [Int.fract, dtail_floor_12]
  have hlb := dtail_lb_12
  push_cast at hlb ⊢
  exact sub_ne_zero.mpr (ne_of_gt hlb)

theorem dtail_den_pos_13 : (0:ℝ) < (-176251 : ℝ) + (111202)*(Real.log 3 / Real.log 2) := by
  nlinarith [Collatz.delta_lb, Collatz.delta_ub]
theorem dtail_closed_13 : dtail 13 = ((125743 : ℝ) + (-79335)*(Real.log 3 / Real.log 2)) / ((-176251 : ℝ) + (111202)*(Real.log 3 / Real.log 2)) := by
  have hd0 : ((125743 : ℝ) + (-79335)*(Real.log 3 / Real.log 2)) ≠ 0 := (dtail_den_pos_12).ne'
  have key : dtail 13 = (dtail 12 - (1 : ℝ))⁻¹ := by
    rw [show dtail 13 = (Int.fract (dtail 12))⁻¹ from rfl, Int.fract, dtail_floor_12]
    push_cast; ring
  have hstep : ((-50508 : ℝ) + (31867)*(Real.log 3 / Real.log 2)) / ((125743 : ℝ) + (-79335)*(Real.log 3 / Real.log 2)) - (1 : ℝ)
      = ((-176251 : ℝ) + (111202)*(Real.log 3 / Real.log 2))/((125743 : ℝ) + (-79335)*(Real.log 3 / Real.log 2)) := by
    rw [eq_div_iff hd0, sub_mul, div_mul_cancel₀ _ hd0]; ring
  rw [key, dtail_closed_12, hstep, inv_div]
theorem dtail_lb_13 : (1 : ℝ) < dtail 13 := by
  rw [dtail_closed_13, lt_div_iff₀ dtail_den_pos_13]
  nlinarith [Collatz.delta_lb, Collatz.delta_ub]
theorem dtail_ub_13 : dtail 13 < (2 : ℝ) := by
  rw [dtail_closed_13, div_lt_iff₀ dtail_den_pos_13]
  nlinarith [Collatz.delta_lb, Collatz.delta_ub]
theorem dtail_floor_13 : ⌊dtail 13⌋ = (1 : ℤ) := by
  rw [Int.floor_eq_iff]
  refine ⟨?_, ?_⟩
  · push_cast; linarith [dtail_lb_13]
  · push_cast; linarith [dtail_ub_13]
theorem dtail_fract_ne_13 : Int.fract (dtail 13) ≠ 0 := by
  rw [Int.fract, dtail_floor_13]
  have hlb := dtail_lb_13
  push_cast at hlb ⊢
  exact sub_ne_zero.mpr (ne_of_gt hlb)

theorem dtail_den_pos_14 : (0:ℝ) < (301994 : ℝ) + (-190537)*(Real.log 3 / Real.log 2) := by
  nlinarith [Collatz.delta_lb, Collatz.delta_ub]
theorem dtail_closed_14 : dtail 14 = ((-176251 : ℝ) + (111202)*(Real.log 3 / Real.log 2)) / ((301994 : ℝ) + (-190537)*(Real.log 3 / Real.log 2)) := by
  have hd0 : ((-176251 : ℝ) + (111202)*(Real.log 3 / Real.log 2)) ≠ 0 := (dtail_den_pos_13).ne'
  have key : dtail 14 = (dtail 13 - (1 : ℝ))⁻¹ := by
    rw [show dtail 14 = (Int.fract (dtail 13))⁻¹ from rfl, Int.fract, dtail_floor_13]
    push_cast; ring
  have hstep : ((125743 : ℝ) + (-79335)*(Real.log 3 / Real.log 2)) / ((-176251 : ℝ) + (111202)*(Real.log 3 / Real.log 2)) - (1 : ℝ)
      = ((301994 : ℝ) + (-190537)*(Real.log 3 / Real.log 2))/((-176251 : ℝ) + (111202)*(Real.log 3 / Real.log 2)) := by
    rw [eq_div_iff hd0, sub_mul, div_mul_cancel₀ _ hd0]; ring
  rw [key, dtail_closed_13, hstep, inv_div]
theorem dtail_lb_14 : (55 : ℝ) < dtail 14 := by
  rw [dtail_closed_14, lt_div_iff₀ dtail_den_pos_14]
  nlinarith [Collatz.delta_lb, Collatz.delta_ub]
theorem dtail_ub_14 : dtail 14 < (56 : ℝ) := by
  rw [dtail_closed_14, div_lt_iff₀ dtail_den_pos_14]
  nlinarith [Collatz.delta_lb, Collatz.delta_ub]
theorem dtail_floor_14 : ⌊dtail 14⌋ = (55 : ℤ) := by
  rw [Int.floor_eq_iff]
  refine ⟨?_, ?_⟩
  · push_cast; linarith [dtail_lb_14]
  · push_cast; linarith [dtail_ub_14]
theorem dtail_fract_ne_14 : Int.fract (dtail 14) ≠ 0 := by
  rw [Int.fract, dtail_floor_14]
  have hlb := dtail_lb_14
  push_cast at hlb ⊢
  exact sub_ne_zero.mpr (ne_of_gt hlb)

theorem dtail_den_pos_15 : (0:ℝ) < (-16785921 : ℝ) + (10590737)*(Real.log 3 / Real.log 2) := by
  nlinarith [Collatz.delta_lb, Collatz.delta_ub]
theorem dtail_closed_15 : dtail 15 = ((301994 : ℝ) + (-190537)*(Real.log 3 / Real.log 2)) / ((-16785921 : ℝ) + (10590737)*(Real.log 3 / Real.log 2)) := by
  have hd0 : ((301994 : ℝ) + (-190537)*(Real.log 3 / Real.log 2)) ≠ 0 := (dtail_den_pos_14).ne'
  have key : dtail 15 = (dtail 14 - (55 : ℝ))⁻¹ := by
    rw [show dtail 15 = (Int.fract (dtail 14))⁻¹ from rfl, Int.fract, dtail_floor_14]
    push_cast; ring
  have hstep : ((-176251 : ℝ) + (111202)*(Real.log 3 / Real.log 2)) / ((301994 : ℝ) + (-190537)*(Real.log 3 / Real.log 2)) - (55 : ℝ)
      = ((-16785921 : ℝ) + (10590737)*(Real.log 3 / Real.log 2))/((301994 : ℝ) + (-190537)*(Real.log 3 / Real.log 2)) := by
    rw [eq_div_iff hd0, sub_mul, div_mul_cancel₀ _ hd0]; ring
  rw [key, dtail_closed_14, hstep, inv_div]
theorem dtail_lb_15 : (1 : ℝ) < dtail 15 := by
  rw [dtail_closed_15, lt_div_iff₀ dtail_den_pos_15]
  nlinarith [Collatz.delta_lb, Collatz.delta_ub]
theorem dtail_ub_15 : dtail 15 < (2 : ℝ) := by
  rw [dtail_closed_15, div_lt_iff₀ dtail_den_pos_15]
  nlinarith [Collatz.delta_lb, Collatz.delta_ub]
theorem dtail_floor_15 : ⌊dtail 15⌋ = (1 : ℤ) := by
  rw [Int.floor_eq_iff]
  refine ⟨?_, ?_⟩
  · push_cast; linarith [dtail_lb_15]
  · push_cast; linarith [dtail_ub_15]
theorem dtail_fract_ne_15 : Int.fract (dtail 15) ≠ 0 := by
  rw [Int.fract, dtail_floor_15]
  have hlb := dtail_lb_15
  push_cast at hlb ⊢
  exact sub_ne_zero.mpr (ne_of_gt hlb)

theorem dtail_den_pos_16 : (0:ℝ) < (17087915 : ℝ) + (-10781274)*(Real.log 3 / Real.log 2) := by
  nlinarith [Collatz.delta_lb, Collatz.delta_ub]
theorem dtail_closed_16 : dtail 16 = ((-16785921 : ℝ) + (10590737)*(Real.log 3 / Real.log 2)) / ((17087915 : ℝ) + (-10781274)*(Real.log 3 / Real.log 2)) := by
  have hd0 : ((-16785921 : ℝ) + (10590737)*(Real.log 3 / Real.log 2)) ≠ 0 := (dtail_den_pos_15).ne'
  have key : dtail 16 = (dtail 15 - (1 : ℝ))⁻¹ := by
    rw [show dtail 16 = (Int.fract (dtail 15))⁻¹ from rfl, Int.fract, dtail_floor_15]
    push_cast; ring
  have hstep : ((301994 : ℝ) + (-190537)*(Real.log 3 / Real.log 2)) / ((-16785921 : ℝ) + (10590737)*(Real.log 3 / Real.log 2)) - (1 : ℝ)
      = ((17087915 : ℝ) + (-10781274)*(Real.log 3 / Real.log 2))/((-16785921 : ℝ) + (10590737)*(Real.log 3 / Real.log 2)) := by
    rw [eq_div_iff hd0, sub_mul, div_mul_cancel₀ _ hd0]; ring
  rw [key, dtail_closed_15, hstep, inv_div]
theorem dtail_lb_16 : (4 : ℝ) < dtail 16 := by
  rw [dtail_closed_16, lt_div_iff₀ dtail_den_pos_16]
  nlinarith [Collatz.delta_lb, Collatz.delta_ub]
theorem dtail_ub_16 : dtail 16 < (5 : ℝ) := by
  rw [dtail_closed_16, div_lt_iff₀ dtail_den_pos_16]
  nlinarith [Collatz.delta_lb, Collatz.delta_ub]
theorem dtail_floor_16 : ⌊dtail 16⌋ = (4 : ℤ) := by
  rw [Int.floor_eq_iff]
  refine ⟨?_, ?_⟩
  · push_cast; linarith [dtail_lb_16]
  · push_cast; linarith [dtail_ub_16]
theorem dtail_fract_ne_16 : Int.fract (dtail 16) ≠ 0 := by
  rw [Int.fract, dtail_floor_16]
  have hlb := dtail_lb_16
  push_cast at hlb ⊢
  exact sub_ne_zero.mpr (ne_of_gt hlb)

theorem dtail_den_pos_17 : (0:ℝ) < (-85137581 : ℝ) + (53715833)*(Real.log 3 / Real.log 2) := by
  nlinarith [Collatz.delta_lb, Collatz.delta_ub]
theorem dtail_closed_17 : dtail 17 = ((17087915 : ℝ) + (-10781274)*(Real.log 3 / Real.log 2)) / ((-85137581 : ℝ) + (53715833)*(Real.log 3 / Real.log 2)) := by
  have hd0 : ((17087915 : ℝ) + (-10781274)*(Real.log 3 / Real.log 2)) ≠ 0 := (dtail_den_pos_16).ne'
  have key : dtail 17 = (dtail 16 - (4 : ℝ))⁻¹ := by
    rw [show dtail 17 = (Int.fract (dtail 16))⁻¹ from rfl, Int.fract, dtail_floor_16]
    push_cast; ring
  have hstep : ((-16785921 : ℝ) + (10590737)*(Real.log 3 / Real.log 2)) / ((17087915 : ℝ) + (-10781274)*(Real.log 3 / Real.log 2)) - (4 : ℝ)
      = ((-85137581 : ℝ) + (53715833)*(Real.log 3 / Real.log 2))/((17087915 : ℝ) + (-10781274)*(Real.log 3 / Real.log 2)) := by
    rw [eq_div_iff hd0, sub_mul, div_mul_cancel₀ _ hd0]; ring
  rw [key, dtail_closed_16, hstep, inv_div]
theorem dtail_lb_17 : (3 : ℝ) < dtail 17 := by
  rw [dtail_closed_17, lt_div_iff₀ dtail_den_pos_17]
  nlinarith [Collatz.delta_lb, Collatz.delta_ub]
theorem dtail_ub_17 : dtail 17 < (4 : ℝ) := by
  rw [dtail_closed_17, div_lt_iff₀ dtail_den_pos_17]
  nlinarith [Collatz.delta_lb, Collatz.delta_ub]
theorem dtail_floor_17 : ⌊dtail 17⌋ = (3 : ℤ) := by
  rw [Int.floor_eq_iff]
  refine ⟨?_, ?_⟩
  · push_cast; linarith [dtail_lb_17]
  · push_cast; linarith [dtail_ub_17]
theorem dtail_fract_ne_17 : Int.fract (dtail 17) ≠ 0 := by
  rw [Int.fract, dtail_floor_17]
  have hlb := dtail_lb_17
  push_cast at hlb ⊢
  exact sub_ne_zero.mpr (ne_of_gt hlb)

theorem dtail_den_pos_18 : (0:ℝ) < (272500658 : ℝ) + (-171928773)*(Real.log 3 / Real.log 2) := by
  nlinarith [Collatz.delta_lb, Collatz.delta_ub]
theorem dtail_closed_18 : dtail 18 = ((-85137581 : ℝ) + (53715833)*(Real.log 3 / Real.log 2)) / ((272500658 : ℝ) + (-171928773)*(Real.log 3 / Real.log 2)) := by
  have hd0 : ((-85137581 : ℝ) + (53715833)*(Real.log 3 / Real.log 2)) ≠ 0 := (dtail_den_pos_17).ne'
  have key : dtail 18 = (dtail 17 - (3 : ℝ))⁻¹ := by
    rw [show dtail 18 = (Int.fract (dtail 17))⁻¹ from rfl, Int.fract, dtail_floor_17]
    push_cast; ring
  have hstep : ((17087915 : ℝ) + (-10781274)*(Real.log 3 / Real.log 2)) / ((-85137581 : ℝ) + (53715833)*(Real.log 3 / Real.log 2)) - (3 : ℝ)
      = ((272500658 : ℝ) + (-171928773)*(Real.log 3 / Real.log 2))/((-85137581 : ℝ) + (53715833)*(Real.log 3 / Real.log 2)) := by
    rw [eq_div_iff hd0, sub_mul, div_mul_cancel₀ _ hd0]; ring
  rw [key, dtail_closed_17, hstep, inv_div]
theorem dtail_lb_18 : (1 : ℝ) < dtail 18 := by
  rw [dtail_closed_18, lt_div_iff₀ dtail_den_pos_18]
  nlinarith [Collatz.delta_lb, Collatz.delta_ub]
theorem dtail_ub_18 : dtail 18 < (2 : ℝ) := by
  rw [dtail_closed_18, div_lt_iff₀ dtail_den_pos_18]
  nlinarith [Collatz.delta_lb, Collatz.delta_ub]
theorem dtail_floor_18 : ⌊dtail 18⌋ = (1 : ℤ) := by
  rw [Int.floor_eq_iff]
  refine ⟨?_, ?_⟩
  · push_cast; linarith [dtail_lb_18]
  · push_cast; linarith [dtail_ub_18]
theorem dtail_fract_ne_18 : Int.fract (dtail 18) ≠ 0 := by
  rw [Int.fract, dtail_floor_18]
  have hlb := dtail_lb_18
  push_cast at hlb ⊢
  exact sub_ne_zero.mpr (ne_of_gt hlb)

theorem dtail_den_pos_19 : (0:ℝ) < (-357638239 : ℝ) + (225644606)*(Real.log 3 / Real.log 2) := by
  nlinarith [Collatz.delta_lb, Collatz.delta_ub]
theorem dtail_closed_19 : dtail 19 = ((272500658 : ℝ) + (-171928773)*(Real.log 3 / Real.log 2)) / ((-357638239 : ℝ) + (225644606)*(Real.log 3 / Real.log 2)) := by
  have hd0 : ((272500658 : ℝ) + (-171928773)*(Real.log 3 / Real.log 2)) ≠ 0 := (dtail_den_pos_18).ne'
  have key : dtail 19 = (dtail 18 - (1 : ℝ))⁻¹ := by
    rw [show dtail 19 = (Int.fract (dtail 18))⁻¹ from rfl, Int.fract, dtail_floor_18]
    push_cast; ring
  have hstep : ((-85137581 : ℝ) + (53715833)*(Real.log 3 / Real.log 2)) / ((272500658 : ℝ) + (-171928773)*(Real.log 3 / Real.log 2)) - (1 : ℝ)
      = ((-357638239 : ℝ) + (225644606)*(Real.log 3 / Real.log 2))/((272500658 : ℝ) + (-171928773)*(Real.log 3 / Real.log 2)) := by
    rw [eq_div_iff hd0, sub_mul, div_mul_cancel₀ _ hd0]; ring
  rw [key, dtail_closed_18, hstep, inv_div]
theorem dtail_lb_19 : (1 : ℝ) < dtail 19 := by
  rw [dtail_closed_19, lt_div_iff₀ dtail_den_pos_19]
  nlinarith [Collatz.delta_lb, Collatz.delta_ub]
theorem dtail_ub_19 : dtail 19 < (2 : ℝ) := by
  rw [dtail_closed_19, div_lt_iff₀ dtail_den_pos_19]
  nlinarith [Collatz.delta_lb, Collatz.delta_ub]
theorem dtail_floor_19 : ⌊dtail 19⌋ = (1 : ℤ) := by
  rw [Int.floor_eq_iff]
  refine ⟨?_, ?_⟩
  · push_cast; linarith [dtail_lb_19]
  · push_cast; linarith [dtail_ub_19]
theorem dtail_fract_ne_19 : Int.fract (dtail 19) ≠ 0 := by
  rw [Int.fract, dtail_floor_19]
  have hlb := dtail_lb_19
  push_cast at hlb ⊢
  exact sub_ne_zero.mpr (ne_of_gt hlb)

theorem dtail_den_pos_20 : (0:ℝ) < (630138897 : ℝ) + (-397573379)*(Real.log 3 / Real.log 2) := by
  nlinarith [Collatz.delta_lb, Collatz.delta_ub]
theorem dtail_closed_20 : dtail 20 = ((-357638239 : ℝ) + (225644606)*(Real.log 3 / Real.log 2)) / ((630138897 : ℝ) + (-397573379)*(Real.log 3 / Real.log 2)) := by
  have hd0 : ((-357638239 : ℝ) + (225644606)*(Real.log 3 / Real.log 2)) ≠ 0 := (dtail_den_pos_19).ne'
  have key : dtail 20 = (dtail 19 - (1 : ℝ))⁻¹ := by
    rw [show dtail 20 = (Int.fract (dtail 19))⁻¹ from rfl, Int.fract, dtail_floor_19]
    push_cast; ring
  have hstep : ((272500658 : ℝ) + (-171928773)*(Real.log 3 / Real.log 2)) / ((-357638239 : ℝ) + (225644606)*(Real.log 3 / Real.log 2)) - (1 : ℝ)
      = ((630138897 : ℝ) + (-397573379)*(Real.log 3 / Real.log 2))/((-357638239 : ℝ) + (225644606)*(Real.log 3 / Real.log 2)) := by
    rw [eq_div_iff hd0, sub_mul, div_mul_cancel₀ _ hd0]; ring
  rw [key, dtail_closed_19, hstep, inv_div]
theorem dtail_lb_20 : (15 : ℝ) < dtail 20 := by
  rw [dtail_closed_20, lt_div_iff₀ dtail_den_pos_20]
  nlinarith [Collatz.delta_lb, Collatz.delta_ub]
theorem dtail_ub_20 : dtail 20 < (16 : ℝ) := by
  rw [dtail_closed_20, div_lt_iff₀ dtail_den_pos_20]
  nlinarith [Collatz.delta_lb, Collatz.delta_ub]
theorem dtail_floor_20 : ⌊dtail 20⌋ = (15 : ℤ) := by
  rw [Int.floor_eq_iff]
  refine ⟨?_, ?_⟩
  · push_cast; linarith [dtail_lb_20]
  · push_cast; linarith [dtail_ub_20]
theorem dtail_fract_ne_20 : Int.fract (dtail 20) ≠ 0 := by
  rw [Int.fract, dtail_floor_20]
  have hlb := dtail_lb_20
  push_cast at hlb ⊢
  exact sub_ne_zero.mpr (ne_of_gt hlb)

theorem dtail_den_pos_21 : (0:ℝ) < (-9809721694 : ℝ) + (6189245291)*(Real.log 3 / Real.log 2) := by
  nlinarith [Collatz.delta_lb, Collatz.delta_ub]
theorem dtail_closed_21 : dtail 21 = ((630138897 : ℝ) + (-397573379)*(Real.log 3 / Real.log 2)) / ((-9809721694 : ℝ) + (6189245291)*(Real.log 3 / Real.log 2)) := by
  have hd0 : ((630138897 : ℝ) + (-397573379)*(Real.log 3 / Real.log 2)) ≠ 0 := (dtail_den_pos_20).ne'
  have key : dtail 21 = (dtail 20 - (15 : ℝ))⁻¹ := by
    rw [show dtail 21 = (Int.fract (dtail 20))⁻¹ from rfl, Int.fract, dtail_floor_20]
    push_cast; ring
  have hstep : ((-357638239 : ℝ) + (225644606)*(Real.log 3 / Real.log 2)) / ((630138897 : ℝ) + (-397573379)*(Real.log 3 / Real.log 2)) - (15 : ℝ)
      = ((-9809721694 : ℝ) + (6189245291)*(Real.log 3 / Real.log 2))/((630138897 : ℝ) + (-397573379)*(Real.log 3 / Real.log 2)) := by
    rw [eq_div_iff hd0, sub_mul, div_mul_cancel₀ _ hd0]; ring
  rw [key, dtail_closed_20, hstep, inv_div]
theorem dtail_lb_21 : (1 : ℝ) < dtail 21 := by
  rw [dtail_closed_21, lt_div_iff₀ dtail_den_pos_21]
  nlinarith [Collatz.delta_lb, Collatz.delta_ub]
theorem dtail_ub_21 : dtail 21 < (2 : ℝ) := by
  rw [dtail_closed_21, div_lt_iff₀ dtail_den_pos_21]
  nlinarith [Collatz.delta_lb, Collatz.delta_ub]
theorem dtail_floor_21 : ⌊dtail 21⌋ = (1 : ℤ) := by
  rw [Int.floor_eq_iff]
  refine ⟨?_, ?_⟩
  · push_cast; linarith [dtail_lb_21]
  · push_cast; linarith [dtail_ub_21]
theorem dtail_fract_ne_21 : Int.fract (dtail 21) ≠ 0 := by
  rw [Int.fract, dtail_floor_21]
  have hlb := dtail_lb_21
  push_cast at hlb ⊢
  exact sub_ne_zero.mpr (ne_of_gt hlb)

theorem dtail_den_pos_22 : (0:ℝ) < (10439860591 : ℝ) + (-6586818670)*(Real.log 3 / Real.log 2) := by
  nlinarith [Collatz.delta_lb, Collatz.delta_ub]
theorem dtail_closed_22 : dtail 22 = ((-9809721694 : ℝ) + (6189245291)*(Real.log 3 / Real.log 2)) / ((10439860591 : ℝ) + (-6586818670)*(Real.log 3 / Real.log 2)) := by
  have hd0 : ((-9809721694 : ℝ) + (6189245291)*(Real.log 3 / Real.log 2)) ≠ 0 := (dtail_den_pos_21).ne'
  have key : dtail 22 = (dtail 21 - (1 : ℝ))⁻¹ := by
    rw [show dtail 22 = (Int.fract (dtail 21))⁻¹ from rfl, Int.fract, dtail_floor_21]
    push_cast; ring
  have hstep : ((630138897 : ℝ) + (-397573379)*(Real.log 3 / Real.log 2)) / ((-9809721694 : ℝ) + (6189245291)*(Real.log 3 / Real.log 2)) - (1 : ℝ)
      = ((10439860591 : ℝ) + (-6586818670)*(Real.log 3 / Real.log 2))/((-9809721694 : ℝ) + (6189245291)*(Real.log 3 / Real.log 2)) := by
    rw [eq_div_iff hd0, sub_mul, div_mul_cancel₀ _ hd0]; ring
  rw [key, dtail_closed_21, hstep, inv_div]
theorem dtail_lb_22 : (9 : ℝ) < dtail 22 := by
  rw [dtail_closed_22, lt_div_iff₀ dtail_den_pos_22]
  nlinarith [Collatz.delta_lb, Collatz.delta_ub]
theorem dtail_ub_22 : dtail 22 < (10 : ℝ) := by
  rw [dtail_closed_22, div_lt_iff₀ dtail_den_pos_22]
  nlinarith [Collatz.delta_lb, Collatz.delta_ub]
theorem dtail_floor_22 : ⌊dtail 22⌋ = (9 : ℤ) := by
  rw [Int.floor_eq_iff]
  refine ⟨?_, ?_⟩
  · push_cast; linarith [dtail_lb_22]
  · push_cast; linarith [dtail_ub_22]
theorem dtail_fract_ne_22 : Int.fract (dtail 22) ≠ 0 := by
  rw [Int.fract, dtail_floor_22]
  have hlb := dtail_lb_22
  push_cast at hlb ⊢
  exact sub_ne_zero.mpr (ne_of_gt hlb)

theorem dtail_den_pos_23 : (0:ℝ) < (-103768467013 : ℝ) + (65470613321)*(Real.log 3 / Real.log 2) := by
  nlinarith [Collatz.delta_lb, Collatz.delta_ub]
theorem dtail_closed_23 : dtail 23 = ((10439860591 : ℝ) + (-6586818670)*(Real.log 3 / Real.log 2)) / ((-103768467013 : ℝ) + (65470613321)*(Real.log 3 / Real.log 2)) := by
  have hd0 : ((10439860591 : ℝ) + (-6586818670)*(Real.log 3 / Real.log 2)) ≠ 0 := (dtail_den_pos_22).ne'
  have key : dtail 23 = (dtail 22 - (9 : ℝ))⁻¹ := by
    rw [show dtail 23 = (Int.fract (dtail 22))⁻¹ from rfl, Int.fract, dtail_floor_22]
    push_cast; ring
  have hstep : ((-9809721694 : ℝ) + (6189245291)*(Real.log 3 / Real.log 2)) / ((10439860591 : ℝ) + (-6586818670)*(Real.log 3 / Real.log 2)) - (9 : ℝ)
      = ((-103768467013 : ℝ) + (65470613321)*(Real.log 3 / Real.log 2))/((10439860591 : ℝ) + (-6586818670)*(Real.log 3 / Real.log 2)) := by
    rw [eq_div_iff hd0, sub_mul, div_mul_cancel₀ _ hd0]; ring
  rw [key, dtail_closed_22, hstep, inv_div]
theorem dtail_lb_23 : (2 : ℝ) < dtail 23 := by
  rw [dtail_closed_23, lt_div_iff₀ dtail_den_pos_23]
  nlinarith [Collatz.delta_lb, Collatz.delta_ub]
theorem dtail_ub_23 : dtail 23 < (3 : ℝ) := by
  rw [dtail_closed_23, div_lt_iff₀ dtail_den_pos_23]
  nlinarith [Collatz.delta_lb, Collatz.delta_ub]
theorem dtail_floor_23 : ⌊dtail 23⌋ = (2 : ℤ) := by
  rw [Int.floor_eq_iff]
  refine ⟨?_, ?_⟩
  · push_cast; linarith [dtail_lb_23]
  · push_cast; linarith [dtail_ub_23]
theorem dtail_fract_ne_23 : Int.fract (dtail 23) ≠ 0 := by
  rw [Int.fract, dtail_floor_23]
  have hlb := dtail_lb_23
  push_cast at hlb ⊢
  exact sub_ne_zero.mpr (ne_of_gt hlb)

theorem dtail_den_pos_24 : (0:ℝ) < (217976794617 : ℝ) + (-137528045312)*(Real.log 3 / Real.log 2) := by
  nlinarith [Collatz.delta_lb, Collatz.delta_ub]
theorem dtail_closed_24 : dtail 24 = ((-103768467013 : ℝ) + (65470613321)*(Real.log 3 / Real.log 2)) / ((217976794617 : ℝ) + (-137528045312)*(Real.log 3 / Real.log 2)) := by
  have hd0 : ((-103768467013 : ℝ) + (65470613321)*(Real.log 3 / Real.log 2)) ≠ 0 := (dtail_den_pos_23).ne'
  have key : dtail 24 = (dtail 23 - (2 : ℝ))⁻¹ := by
    rw [show dtail 24 = (Int.fract (dtail 23))⁻¹ from rfl, Int.fract, dtail_floor_23]
    push_cast; ring
  have hstep : ((10439860591 : ℝ) + (-6586818670)*(Real.log 3 / Real.log 2)) / ((-103768467013 : ℝ) + (65470613321)*(Real.log 3 / Real.log 2)) - (2 : ℝ)
      = ((217976794617 : ℝ) + (-137528045312)*(Real.log 3 / Real.log 2))/((-103768467013 : ℝ) + (65470613321)*(Real.log 3 / Real.log 2)) := by
    rw [eq_div_iff hd0, sub_mul, div_mul_cancel₀ _ hd0]; ring
  rw [key, dtail_closed_23, hstep, inv_div]
theorem dtail_lb_24 : (5 : ℝ) < dtail 24 := by
  rw [dtail_closed_24, lt_div_iff₀ dtail_den_pos_24]
  nlinarith [Collatz.delta_lb, Collatz.delta_ub]
theorem dtail_ub_24 : dtail 24 < (6 : ℝ) := by
  rw [dtail_closed_24, div_lt_iff₀ dtail_den_pos_24]
  nlinarith [Collatz.delta_lb, Collatz.delta_ub]
theorem dtail_floor_24 : ⌊dtail 24⌋ = (5 : ℤ) := by
  rw [Int.floor_eq_iff]
  refine ⟨?_, ?_⟩
  · push_cast; linarith [dtail_lb_24]
  · push_cast; linarith [dtail_ub_24]
theorem dtail_fract_ne_24 : Int.fract (dtail 24) ≠ 0 := by
  rw [Int.fract, dtail_floor_24]
  have hlb := dtail_lb_24
  push_cast at hlb ⊢
  exact sub_ne_zero.mpr (ne_of_gt hlb)

theorem dtail_den_pos_25 : (0:ℝ) < (-1193652440098 : ℝ) + (753110839881)*(Real.log 3 / Real.log 2) := by
  nlinarith [Collatz.delta_lb, Collatz.delta_ub]
theorem dtail_closed_25 : dtail 25 = ((217976794617 : ℝ) + (-137528045312)*(Real.log 3 / Real.log 2)) / ((-1193652440098 : ℝ) + (753110839881)*(Real.log 3 / Real.log 2)) := by
  have hd0 : ((217976794617 : ℝ) + (-137528045312)*(Real.log 3 / Real.log 2)) ≠ 0 := (dtail_den_pos_24).ne'
  have key : dtail 25 = (dtail 24 - (5 : ℝ))⁻¹ := by
    rw [show dtail 25 = (Int.fract (dtail 24))⁻¹ from rfl, Int.fract, dtail_floor_24]
    push_cast; ring
  have hstep : ((-103768467013 : ℝ) + (65470613321)*(Real.log 3 / Real.log 2)) / ((217976794617 : ℝ) + (-137528045312)*(Real.log 3 / Real.log 2)) - (5 : ℝ)
      = ((-1193652440098 : ℝ) + (753110839881)*(Real.log 3 / Real.log 2))/((217976794617 : ℝ) + (-137528045312)*(Real.log 3 / Real.log 2)) := by
    rw [eq_div_iff hd0, sub_mul, div_mul_cancel₀ _ hd0]; ring
  rw [key, dtail_closed_24, hstep, inv_div]
theorem dtail_lb_25 : (7 : ℝ) < dtail 25 := by
  rw [dtail_closed_25, lt_div_iff₀ dtail_den_pos_25]
  nlinarith [Collatz.delta_lb, Collatz.delta_ub]
theorem dtail_ub_25 : dtail 25 < (8 : ℝ) := by
  rw [dtail_closed_25, div_lt_iff₀ dtail_den_pos_25]
  nlinarith [Collatz.delta_lb, Collatz.delta_ub]
theorem dtail_floor_25 : ⌊dtail 25⌋ = (7 : ℤ) := by
  rw [Int.floor_eq_iff]
  refine ⟨?_, ?_⟩
  · push_cast; linarith [dtail_lb_25]
  · push_cast; linarith [dtail_ub_25]
theorem dtail_fract_ne_25 : Int.fract (dtail 25) ≠ 0 := by
  rw [Int.fract, dtail_floor_25]
  have hlb := dtail_lb_25
  push_cast at hlb ⊢
  exact sub_ne_zero.mpr (ne_of_gt hlb)

theorem dtail_den_pos_26 : (0:ℝ) < (8573543875303 : ℝ) + (-5409303924479)*(Real.log 3 / Real.log 2) := by
  nlinarith [Collatz.delta_lb, Collatz.delta_ub]
theorem dtail_closed_26 : dtail 26 = ((-1193652440098 : ℝ) + (753110839881)*(Real.log 3 / Real.log 2)) / ((8573543875303 : ℝ) + (-5409303924479)*(Real.log 3 / Real.log 2)) := by
  have hd0 : ((-1193652440098 : ℝ) + (753110839881)*(Real.log 3 / Real.log 2)) ≠ 0 := (dtail_den_pos_25).ne'
  have key : dtail 26 = (dtail 25 - (7 : ℝ))⁻¹ := by
    rw [show dtail 26 = (Int.fract (dtail 25))⁻¹ from rfl, Int.fract, dtail_floor_25]
    push_cast; ring
  have hstep : ((217976794617 : ℝ) + (-137528045312)*(Real.log 3 / Real.log 2)) / ((-1193652440098 : ℝ) + (753110839881)*(Real.log 3 / Real.log 2)) - (7 : ℝ)
      = ((8573543875303 : ℝ) + (-5409303924479)*(Real.log 3 / Real.log 2))/((-1193652440098 : ℝ) + (753110839881)*(Real.log 3 / Real.log 2)) := by
    rw [eq_div_iff hd0, sub_mul, div_mul_cancel₀ _ hd0]; ring
  rw [key, dtail_closed_25, hstep, inv_div]
theorem dtail_lb_26 : (1 : ℝ) < dtail 26 := by
  rw [dtail_closed_26, lt_div_iff₀ dtail_den_pos_26]
  nlinarith [Collatz.delta_lb, Collatz.delta_ub]
theorem dtail_ub_26 : dtail 26 < (2 : ℝ) := by
  rw [dtail_closed_26, div_lt_iff₀ dtail_den_pos_26]
  nlinarith [Collatz.delta_lb, Collatz.delta_ub]
theorem dtail_floor_26 : ⌊dtail 26⌋ = (1 : ℤ) := by
  rw [Int.floor_eq_iff]
  refine ⟨?_, ?_⟩
  · push_cast; linarith [dtail_lb_26]
  · push_cast; linarith [dtail_ub_26]
theorem dtail_fract_ne_26 : Int.fract (dtail 26) ≠ 0 := by
  rw [Int.fract, dtail_floor_26]
  have hlb := dtail_lb_26
  push_cast at hlb ⊢
  exact sub_ne_zero.mpr (ne_of_gt hlb)

theorem dtail_den_pos_27 : (0:ℝ) < (-9767196315401 : ℝ) + (6162414764360)*(Real.log 3 / Real.log 2) := by
  nlinarith [Collatz.delta_lb, Collatz.delta_ub]
theorem dtail_closed_27 : dtail 27 = ((8573543875303 : ℝ) + (-5409303924479)*(Real.log 3 / Real.log 2)) / ((-9767196315401 : ℝ) + (6162414764360)*(Real.log 3 / Real.log 2)) := by
  have hd0 : ((8573543875303 : ℝ) + (-5409303924479)*(Real.log 3 / Real.log 2)) ≠ 0 := (dtail_den_pos_26).ne'
  have key : dtail 27 = (dtail 26 - (1 : ℝ))⁻¹ := by
    rw [show dtail 27 = (Int.fract (dtail 26))⁻¹ from rfl, Int.fract, dtail_floor_26]
    push_cast; ring
  have hstep : ((-1193652440098 : ℝ) + (753110839881)*(Real.log 3 / Real.log 2)) / ((8573543875303 : ℝ) + (-5409303924479)*(Real.log 3 / Real.log 2)) - (1 : ℝ)
      = ((-9767196315401 : ℝ) + (6162414764360)*(Real.log 3 / Real.log 2))/((8573543875303 : ℝ) + (-5409303924479)*(Real.log 3 / Real.log 2)) := by
    rw [eq_div_iff hd0, sub_mul, div_mul_cancel₀ _ hd0]; ring
  rw [key, dtail_closed_26, hstep, inv_div]
theorem dtail_lb_27 : (1 : ℝ) < dtail 27 := by
  rw [dtail_closed_27, lt_div_iff₀ dtail_den_pos_27]
  nlinarith [Collatz.delta_lb, Collatz.delta_ub]
theorem dtail_ub_27 : dtail 27 < (2 : ℝ) := by
  rw [dtail_closed_27, div_lt_iff₀ dtail_den_pos_27]
  nlinarith [Collatz.delta_lb, Collatz.delta_ub]
theorem dtail_floor_27 : ⌊dtail 27⌋ = (1 : ℤ) := by
  rw [Int.floor_eq_iff]
  refine ⟨?_, ?_⟩
  · push_cast; linarith [dtail_lb_27]
  · push_cast; linarith [dtail_ub_27]
theorem dtail_fract_ne_27 : Int.fract (dtail 27) ≠ 0 := by
  rw [Int.fract, dtail_floor_27]
  have hlb := dtail_lb_27
  push_cast at hlb ⊢
  exact sub_ne_zero.mpr (ne_of_gt hlb)

theorem dtail_den_pos_28 : (0:ℝ) < (18340740190704 : ℝ) + (-11571718688839)*(Real.log 3 / Real.log 2) := by
  nlinarith [Collatz.delta_lb, Collatz.delta_ub]
theorem dtail_closed_28 : dtail 28 = ((-9767196315401 : ℝ) + (6162414764360)*(Real.log 3 / Real.log 2)) / ((18340740190704 : ℝ) + (-11571718688839)*(Real.log 3 / Real.log 2)) := by
  have hd0 : ((-9767196315401 : ℝ) + (6162414764360)*(Real.log 3 / Real.log 2)) ≠ 0 := (dtail_den_pos_27).ne'
  have key : dtail 28 = (dtail 27 - (1 : ℝ))⁻¹ := by
    rw [show dtail 28 = (Int.fract (dtail 27))⁻¹ from rfl, Int.fract, dtail_floor_27]
    push_cast; ring
  have hstep : ((8573543875303 : ℝ) + (-5409303924479)*(Real.log 3 / Real.log 2)) / ((-9767196315401 : ℝ) + (6162414764360)*(Real.log 3 / Real.log 2)) - (1 : ℝ)
      = ((18340740190704 : ℝ) + (-11571718688839)*(Real.log 3 / Real.log 2))/((-9767196315401 : ℝ) + (6162414764360)*(Real.log 3 / Real.log 2)) := by
    rw [eq_div_iff hd0, sub_mul, div_mul_cancel₀ _ hd0]; ring
  rw [key, dtail_closed_27, hstep, inv_div]
theorem dtail_lb_28 : (4 : ℝ) < dtail 28 := by
  rw [dtail_closed_28, lt_div_iff₀ dtail_den_pos_28]
  nlinarith [Collatz.delta_lb, Collatz.delta_ub]
theorem dtail_ub_28 : dtail 28 < (5 : ℝ) := by
  rw [dtail_closed_28, div_lt_iff₀ dtail_den_pos_28]
  nlinarith [Collatz.delta_lb, Collatz.delta_ub]
theorem dtail_floor_28 : ⌊dtail 28⌋ = (4 : ℤ) := by
  rw [Int.floor_eq_iff]
  refine ⟨?_, ?_⟩
  · push_cast; linarith [dtail_lb_28]
  · push_cast; linarith [dtail_ub_28]
theorem dtail_fract_ne_28 : Int.fract (dtail 28) ≠ 0 := by
  rw [Int.fract, dtail_floor_28]
  have hlb := dtail_lb_28
  push_cast at hlb ⊢
  exact sub_ne_zero.mpr (ne_of_gt hlb)

theorem dtail_den_pos_29 : (0:ℝ) < (-83130157078217 : ℝ) + (52449289519716)*(Real.log 3 / Real.log 2) := by
  nlinarith [Collatz.delta_lb, Collatz.delta_ub]
theorem dtail_closed_29 : dtail 29 = ((18340740190704 : ℝ) + (-11571718688839)*(Real.log 3 / Real.log 2)) / ((-83130157078217 : ℝ) + (52449289519716)*(Real.log 3 / Real.log 2)) := by
  have hd0 : ((18340740190704 : ℝ) + (-11571718688839)*(Real.log 3 / Real.log 2)) ≠ 0 := (dtail_den_pos_28).ne'
  have key : dtail 29 = (dtail 28 - (4 : ℝ))⁻¹ := by
    rw [show dtail 29 = (Int.fract (dtail 28))⁻¹ from rfl, Int.fract, dtail_floor_28]
    push_cast; ring
  have hstep : ((-9767196315401 : ℝ) + (6162414764360)*(Real.log 3 / Real.log 2)) / ((18340740190704 : ℝ) + (-11571718688839)*(Real.log 3 / Real.log 2)) - (4 : ℝ)
      = ((-83130157078217 : ℝ) + (52449289519716)*(Real.log 3 / Real.log 2))/((18340740190704 : ℝ) + (-11571718688839)*(Real.log 3 / Real.log 2)) := by
    rw [eq_div_iff hd0, sub_mul, div_mul_cancel₀ _ hd0]; ring
  rw [key, dtail_closed_28, hstep, inv_div]
theorem dtail_lb_29 : (8 : ℝ) < dtail 29 := by
  rw [dtail_closed_29, lt_div_iff₀ dtail_den_pos_29]
  nlinarith [Collatz.delta_lb, Collatz.delta_ub]
theorem dtail_ub_29 : dtail 29 < (9 : ℝ) := by
  rw [dtail_closed_29, div_lt_iff₀ dtail_den_pos_29]
  nlinarith [Collatz.delta_lb, Collatz.delta_ub]
theorem dtail_floor_29 : ⌊dtail 29⌋ = (8 : ℤ) := by
  rw [Int.floor_eq_iff]
  refine ⟨?_, ?_⟩
  · push_cast; linarith [dtail_lb_29]
  · push_cast; linarith [dtail_ub_29]
theorem dtail_fract_ne_29 : Int.fract (dtail 29) ≠ 0 := by
  rw [Int.fract, dtail_floor_29]
  have hlb := dtail_lb_29
  push_cast at hlb ⊢
  exact sub_ne_zero.mpr (ne_of_gt hlb)

theorem dtail_den_pos_30 : (0:ℝ) < (683381996816440 : ℝ) + (-431166034846567)*(Real.log 3 / Real.log 2) := by
  nlinarith [Collatz.delta_lb, Collatz.delta_ub]
theorem dtail_closed_30 : dtail 30 = ((-83130157078217 : ℝ) + (52449289519716)*(Real.log 3 / Real.log 2)) / ((683381996816440 : ℝ) + (-431166034846567)*(Real.log 3 / Real.log 2)) := by
  have hd0 : ((-83130157078217 : ℝ) + (52449289519716)*(Real.log 3 / Real.log 2)) ≠ 0 := (dtail_den_pos_29).ne'
  have key : dtail 30 = (dtail 29 - (8 : ℝ))⁻¹ := by
    rw [show dtail 30 = (Int.fract (dtail 29))⁻¹ from rfl, Int.fract, dtail_floor_29]
    push_cast; ring
  have hstep : ((18340740190704 : ℝ) + (-11571718688839)*(Real.log 3 / Real.log 2)) / ((-83130157078217 : ℝ) + (52449289519716)*(Real.log 3 / Real.log 2)) - (8 : ℝ)
      = ((683381996816440 : ℝ) + (-431166034846567)*(Real.log 3 / Real.log 2))/((-83130157078217 : ℝ) + (52449289519716)*(Real.log 3 / Real.log 2)) := by
    rw [eq_div_iff hd0, sub_mul, div_mul_cancel₀ _ hd0]; ring
  rw [key, dtail_closed_29, hstep, inv_div]
theorem dtail_lb_30 : (1 : ℝ) < dtail 30 := by
  rw [dtail_closed_30, lt_div_iff₀ dtail_den_pos_30]
  nlinarith [Collatz.delta_lb, Collatz.delta_ub]
theorem dtail_ub_30 : dtail 30 < (2 : ℝ) := by
  rw [dtail_closed_30, div_lt_iff₀ dtail_den_pos_30]
  nlinarith [Collatz.delta_lb, Collatz.delta_ub]
theorem dtail_floor_30 : ⌊dtail 30⌋ = (1 : ℤ) := by
  rw [Int.floor_eq_iff]
  refine ⟨?_, ?_⟩
  · push_cast; linarith [dtail_lb_30]
  · push_cast; linarith [dtail_ub_30]
theorem dtail_fract_ne_30 : Int.fract (dtail 30) ≠ 0 := by
  rw [Int.fract, dtail_floor_30]
  have hlb := dtail_lb_30
  push_cast at hlb ⊢
  exact sub_ne_zero.mpr (ne_of_gt hlb)

theorem dtail_den_pos_31 : (0:ℝ) < (-766512153894657 : ℝ) + (483615324366283)*(Real.log 3 / Real.log 2) := by
  nlinarith [Collatz.delta_lb, Collatz.delta_ub]
theorem dtail_closed_31 : dtail 31 = ((683381996816440 : ℝ) + (-431166034846567)*(Real.log 3 / Real.log 2)) / ((-766512153894657 : ℝ) + (483615324366283)*(Real.log 3 / Real.log 2)) := by
  have hd0 : ((683381996816440 : ℝ) + (-431166034846567)*(Real.log 3 / Real.log 2)) ≠ 0 := (dtail_den_pos_30).ne'
  have key : dtail 31 = (dtail 30 - (1 : ℝ))⁻¹ := by
    rw [show dtail 31 = (Int.fract (dtail 30))⁻¹ from rfl, Int.fract, dtail_floor_30]
    push_cast; ring
  have hstep : ((-83130157078217 : ℝ) + (52449289519716)*(Real.log 3 / Real.log 2)) / ((683381996816440 : ℝ) + (-431166034846567)*(Real.log 3 / Real.log 2)) - (1 : ℝ)
      = ((-766512153894657 : ℝ) + (483615324366283)*(Real.log 3 / Real.log 2))/((683381996816440 : ℝ) + (-431166034846567)*(Real.log 3 / Real.log 2)) := by
    rw [eq_div_iff hd0, sub_mul, div_mul_cancel₀ _ hd0]; ring
  rw [key, dtail_closed_30, hstep, inv_div]
theorem dtail_lb_31 : (11 : ℝ) < dtail 31 := by
  rw [dtail_closed_31, lt_div_iff₀ dtail_den_pos_31]
  nlinarith [Collatz.delta_lb, Collatz.delta_ub]
theorem dtail_ub_31 : dtail 31 < (12 : ℝ) := by
  rw [dtail_closed_31, div_lt_iff₀ dtail_den_pos_31]
  nlinarith [Collatz.delta_lb, Collatz.delta_ub]
theorem dtail_floor_31 : ⌊dtail 31⌋ = (11 : ℤ) := by
  rw [Int.floor_eq_iff]
  refine ⟨?_, ?_⟩
  · push_cast; linarith [dtail_lb_31]
  · push_cast; linarith [dtail_ub_31]
theorem dtail_fract_ne_31 : Int.fract (dtail 31) ≠ 0 := by
  rw [Int.fract, dtail_floor_31]
  have hlb := dtail_lb_31
  push_cast at hlb ⊢
  exact sub_ne_zero.mpr (ne_of_gt hlb)

theorem dtail_den_pos_32 : (0:ℝ) < (9115015689657667 : ℝ) + (-5750934602875680)*(Real.log 3 / Real.log 2) := by
  nlinarith [Collatz.delta_lb, Collatz.delta_ub]
theorem dtail_closed_32 : dtail 32 = ((-766512153894657 : ℝ) + (483615324366283)*(Real.log 3 / Real.log 2)) / ((9115015689657667 : ℝ) + (-5750934602875680)*(Real.log 3 / Real.log 2)) := by
  have hd0 : ((-766512153894657 : ℝ) + (483615324366283)*(Real.log 3 / Real.log 2)) ≠ 0 := (dtail_den_pos_31).ne'
  have key : dtail 32 = (dtail 31 - (11 : ℝ))⁻¹ := by
    rw [show dtail 32 = (Int.fract (dtail 31))⁻¹ from rfl, Int.fract, dtail_floor_31]
    push_cast; ring
  have hstep : ((683381996816440 : ℝ) + (-431166034846567)*(Real.log 3 / Real.log 2)) / ((-766512153894657 : ℝ) + (483615324366283)*(Real.log 3 / Real.log 2)) - (11 : ℝ)
      = ((9115015689657667 : ℝ) + (-5750934602875680)*(Real.log 3 / Real.log 2))/((-766512153894657 : ℝ) + (483615324366283)*(Real.log 3 / Real.log 2)) := by
    rw [eq_div_iff hd0, sub_mul, div_mul_cancel₀ _ hd0]; ring
  rw [key, dtail_closed_31, hstep, inv_div]
theorem dtail_lb_32 : (1 : ℝ) < dtail 32 := by
  rw [dtail_closed_32, lt_div_iff₀ dtail_den_pos_32]
  nlinarith [Collatz.delta_lb, Collatz.delta_ub]
theorem dtail_ub_32 : dtail 32 < (2 : ℝ) := by
  rw [dtail_closed_32, div_lt_iff₀ dtail_den_pos_32]
  nlinarith [Collatz.delta_lb, Collatz.delta_ub]
theorem dtail_floor_32 : ⌊dtail 32⌋ = (1 : ℤ) := by
  rw [Int.floor_eq_iff]
  refine ⟨?_, ?_⟩
  · push_cast; linarith [dtail_lb_32]
  · push_cast; linarith [dtail_ub_32]
theorem dtail_fract_ne_32 : Int.fract (dtail 32) ≠ 0 := by
  rw [Int.fract, dtail_floor_32]
  have hlb := dtail_lb_32
  push_cast at hlb ⊢
  exact sub_ne_zero.mpr (ne_of_gt hlb)

theorem dtail_den_pos_33 : (0:ℝ) < (-9881527843552324 : ℝ) + (6234549927241963)*(Real.log 3 / Real.log 2) := by
  nlinarith [Collatz.delta_lb, Collatz.delta_ub]
theorem dtail_closed_33 : dtail 33 = ((9115015689657667 : ℝ) + (-5750934602875680)*(Real.log 3 / Real.log 2)) / ((-9881527843552324 : ℝ) + (6234549927241963)*(Real.log 3 / Real.log 2)) := by
  have hd0 : ((9115015689657667 : ℝ) + (-5750934602875680)*(Real.log 3 / Real.log 2)) ≠ 0 := (dtail_den_pos_32).ne'
  have key : dtail 33 = (dtail 32 - (1 : ℝ))⁻¹ := by
    rw [show dtail 33 = (Int.fract (dtail 32))⁻¹ from rfl, Int.fract, dtail_floor_32]
    push_cast; ring
  have hstep : ((-766512153894657 : ℝ) + (483615324366283)*(Real.log 3 / Real.log 2)) / ((9115015689657667 : ℝ) + (-5750934602875680)*(Real.log 3 / Real.log 2)) - (1 : ℝ)
      = ((-9881527843552324 : ℝ) + (6234549927241963)*(Real.log 3 / Real.log 2))/((9115015689657667 : ℝ) + (-5750934602875680)*(Real.log 3 / Real.log 2)) := by
    rw [eq_div_iff hd0, sub_mul, div_mul_cancel₀ _ hd0]; ring
  rw [key, dtail_closed_32, hstep, inv_div]
theorem dtail_lb_33 : (20 : ℝ) < dtail 33 := by
  rw [dtail_closed_33, lt_div_iff₀ dtail_den_pos_33]
  nlinarith [Collatz.delta_lb, Collatz.delta_ub]
theorem dtail_ub_33 : dtail 33 < (21 : ℝ) := by
  rw [dtail_closed_33, div_lt_iff₀ dtail_den_pos_33]
  nlinarith [Collatz.delta_lb, Collatz.delta_ub]
theorem dtail_floor_33 : ⌊dtail 33⌋ = (20 : ℤ) := by
  rw [Int.floor_eq_iff]
  refine ⟨?_, ?_⟩
  · push_cast; linarith [dtail_lb_33]
  · push_cast; linarith [dtail_ub_33]
theorem dtail_fract_ne_33 : Int.fract (dtail 33) ≠ 0 := by
  rw [Int.fract, dtail_floor_33]
  have hlb := dtail_lb_33
  push_cast at hlb ⊢
  exact sub_ne_zero.mpr (ne_of_gt hlb)

theorem dtail_den_pos_34 : (0:ℝ) < (206745572560704147 : ℝ) + (-130441933147714940)*(Real.log 3 / Real.log 2) := by
  nlinarith [Collatz.delta_lb, Collatz.delta_ub]
theorem dtail_closed_34 : dtail 34 = ((-9881527843552324 : ℝ) + (6234549927241963)*(Real.log 3 / Real.log 2)) / ((206745572560704147 : ℝ) + (-130441933147714940)*(Real.log 3 / Real.log 2)) := by
  have hd0 : ((-9881527843552324 : ℝ) + (6234549927241963)*(Real.log 3 / Real.log 2)) ≠ 0 := (dtail_den_pos_33).ne'
  have key : dtail 34 = (dtail 33 - (20 : ℝ))⁻¹ := by
    rw [show dtail 34 = (Int.fract (dtail 33))⁻¹ from rfl, Int.fract, dtail_floor_33]
    push_cast; ring
  have hstep : ((9115015689657667 : ℝ) + (-5750934602875680)*(Real.log 3 / Real.log 2)) / ((-9881527843552324 : ℝ) + (6234549927241963)*(Real.log 3 / Real.log 2)) - (20 : ℝ)
      = ((206745572560704147 : ℝ) + (-130441933147714940)*(Real.log 3 / Real.log 2))/((-9881527843552324 : ℝ) + (6234549927241963)*(Real.log 3 / Real.log 2)) := by
    rw [eq_div_iff hd0, sub_mul, div_mul_cancel₀ _ hd0]; ring
  rw [key, dtail_closed_33, hstep, inv_div]
theorem dtail_lb_34 : (2 : ℝ) < dtail 34 := by
  rw [dtail_closed_34, lt_div_iff₀ dtail_den_pos_34]
  nlinarith [Collatz.delta_lb, Collatz.delta_ub]
theorem dtail_ub_34 : dtail 34 < (3 : ℝ) := by
  rw [dtail_closed_34, div_lt_iff₀ dtail_den_pos_34]
  nlinarith [Collatz.delta_lb, Collatz.delta_ub]
theorem dtail_floor_34 : ⌊dtail 34⌋ = (2 : ℤ) := by
  rw [Int.floor_eq_iff]
  refine ⟨?_, ?_⟩
  · push_cast; linarith [dtail_lb_34]
  · push_cast; linarith [dtail_ub_34]
theorem dtail_fract_ne_34 : Int.fract (dtail 34) ≠ 0 := by
  rw [Int.fract, dtail_floor_34]
  have hlb := dtail_lb_34
  push_cast at hlb ⊢
  exact sub_ne_zero.mpr (ne_of_gt hlb)

theorem dtail_den_pos_35 : (0:ℝ) < (-423372672964960618 : ℝ) + (267118416222671843)*(Real.log 3 / Real.log 2) := by
  nlinarith [Collatz.delta_lb, Collatz.delta_ub]
theorem dtail_closed_35 : dtail 35 = ((206745572560704147 : ℝ) + (-130441933147714940)*(Real.log 3 / Real.log 2)) / ((-423372672964960618 : ℝ) + (267118416222671843)*(Real.log 3 / Real.log 2)) := by
  have hd0 : ((206745572560704147 : ℝ) + (-130441933147714940)*(Real.log 3 / Real.log 2)) ≠ 0 := (dtail_den_pos_34).ne'
  have key : dtail 35 = (dtail 34 - (2 : ℝ))⁻¹ := by
    rw [show dtail 35 = (Int.fract (dtail 34))⁻¹ from rfl, Int.fract, dtail_floor_34]
    push_cast; ring
  have hstep : ((-9881527843552324 : ℝ) + (6234549927241963)*(Real.log 3 / Real.log 2)) / ((206745572560704147 : ℝ) + (-130441933147714940)*(Real.log 3 / Real.log 2)) - (2 : ℝ)
      = ((-423372672964960618 : ℝ) + (267118416222671843)*(Real.log 3 / Real.log 2))/((206745572560704147 : ℝ) + (-130441933147714940)*(Real.log 3 / Real.log 2)) := by
    rw [eq_div_iff hd0, sub_mul, div_mul_cancel₀ _ hd0]; ring
  rw [key, dtail_closed_34, hstep, inv_div]
theorem dtail_lb_35 : (1 : ℝ) < dtail 35 := by
  rw [dtail_closed_35, lt_div_iff₀ dtail_den_pos_35]
  nlinarith [Collatz.delta_lb, Collatz.delta_ub]
theorem dtail_ub_35 : dtail 35 < (2 : ℝ) := by
  rw [dtail_closed_35, div_lt_iff₀ dtail_den_pos_35]
  nlinarith [Collatz.delta_lb, Collatz.delta_ub]
theorem dtail_floor_35 : ⌊dtail 35⌋ = (1 : ℤ) := by
  rw [Int.floor_eq_iff]
  refine ⟨?_, ?_⟩
  · push_cast; linarith [dtail_lb_35]
  · push_cast; linarith [dtail_ub_35]
theorem dtail_fract_ne_35 : Int.fract (dtail 35) ≠ 0 := by
  rw [Int.fract, dtail_floor_35]
  have hlb := dtail_lb_35
  push_cast at hlb ⊢
  exact sub_ne_zero.mpr (ne_of_gt hlb)

theorem dtail_den_pos_36 : (0:ℝ) < (630118245525664765 : ℝ) + (-397560349370386783)*(Real.log 3 / Real.log 2) := by
  nlinarith [Collatz.delta_lb, Collatz.delta_ub]
theorem dtail_closed_36 : dtail 36 = ((-423372672964960618 : ℝ) + (267118416222671843)*(Real.log 3 / Real.log 2)) / ((630118245525664765 : ℝ) + (-397560349370386783)*(Real.log 3 / Real.log 2)) := by
  have hd0 : ((-423372672964960618 : ℝ) + (267118416222671843)*(Real.log 3 / Real.log 2)) ≠ 0 := (dtail_den_pos_35).ne'
  have key : dtail 36 = (dtail 35 - (1 : ℝ))⁻¹ := by
    rw [show dtail 36 = (Int.fract (dtail 35))⁻¹ from rfl, Int.fract, dtail_floor_35]
    push_cast; ring
  have hstep : ((206745572560704147 : ℝ) + (-130441933147714940)*(Real.log 3 / Real.log 2)) / ((-423372672964960618 : ℝ) + (267118416222671843)*(Real.log 3 / Real.log 2)) - (1 : ℝ)
      = ((630118245525664765 : ℝ) + (-397560349370386783)*(Real.log 3 / Real.log 2))/((-423372672964960618 : ℝ) + (267118416222671843)*(Real.log 3 / Real.log 2)) := by
    rw [eq_div_iff hd0, sub_mul, div_mul_cancel₀ _ hd0]; ring
  rw [key, dtail_closed_35, hstep, inv_div]
theorem dtail_lb_36 : (10 : ℝ) < dtail 36 := by
  rw [dtail_closed_36, lt_div_iff₀ dtail_den_pos_36]
  nlinarith [Collatz.delta_lb, Collatz.delta_ub]
theorem dtail_ub_36 : dtail 36 < (11 : ℝ) := by
  rw [dtail_closed_36, div_lt_iff₀ dtail_den_pos_36]
  nlinarith [Collatz.delta_lb, Collatz.delta_ub]
theorem dtail_floor_36 : ⌊dtail 36⌋ = (10 : ℤ) := by
  rw [Int.floor_eq_iff]
  refine ⟨?_, ?_⟩
  · push_cast; linarith [dtail_lb_36]
  · push_cast; linarith [dtail_ub_36]
theorem dtail_fract_ne_36 : Int.fract (dtail 36) ≠ 0 := by
  rw [Int.fract, dtail_floor_36]
  have hlb := dtail_lb_36
  push_cast at hlb ⊢
  exact sub_ne_zero.mpr (ne_of_gt hlb)

theorem partDens_peel : ∀ (n i : ℕ),
    (of (dtail i)).partDens.get? n = (of (dtail (i + n))).partDens.get? 0 := by
  intro n
  induction n with
  | zero => intro i; simp
  | succ n ih =>
      intro i
      rw [CFBestApprox.partDens_get?_succ (dtail i) n,
          show (Int.fract (dtail i))⁻¹ = dtail (i+1) from rfl, ih (i+1),
          show i + 1 + n = i + (n+1) from by omega]

theorem delta_pd_0 : (of (Real.log 3 / Real.log 2)).partDens.get? 0 = some ((1 : ℤ) : ℝ) := by
  have h1 : (of (Real.log 3 / Real.log 2)).partDens.get? 0 = (of (dtail 0)).partDens.get? 0 :=
    partDens_peel 0 0
  rw [h1, CFBestApprox.partDens_get?_zero (dtail_fract_ne_0),
      show (Int.fract (dtail 0))⁻¹ = dtail 1 from rfl, of_h_eq_floor,
      dtail_floor_1]
theorem delta_pd_1 : (of (Real.log 3 / Real.log 2)).partDens.get? 1 = some ((1 : ℤ) : ℝ) := by
  have h1 : (of (Real.log 3 / Real.log 2)).partDens.get? 1 = (of (dtail 1)).partDens.get? 0 :=
    partDens_peel 1 0
  rw [h1, CFBestApprox.partDens_get?_zero (dtail_fract_ne_1),
      show (Int.fract (dtail 1))⁻¹ = dtail 2 from rfl, of_h_eq_floor,
      dtail_floor_2]
theorem delta_pd_2 : (of (Real.log 3 / Real.log 2)).partDens.get? 2 = some ((2 : ℤ) : ℝ) := by
  have h1 : (of (Real.log 3 / Real.log 2)).partDens.get? 2 = (of (dtail 2)).partDens.get? 0 :=
    partDens_peel 2 0
  rw [h1, CFBestApprox.partDens_get?_zero (dtail_fract_ne_2),
      show (Int.fract (dtail 2))⁻¹ = dtail 3 from rfl, of_h_eq_floor,
      dtail_floor_3]
theorem delta_pd_3 : (of (Real.log 3 / Real.log 2)).partDens.get? 3 = some ((2 : ℤ) : ℝ) := by
  have h1 : (of (Real.log 3 / Real.log 2)).partDens.get? 3 = (of (dtail 3)).partDens.get? 0 :=
    partDens_peel 3 0
  rw [h1, CFBestApprox.partDens_get?_zero (dtail_fract_ne_3),
      show (Int.fract (dtail 3))⁻¹ = dtail 4 from rfl, of_h_eq_floor,
      dtail_floor_4]
theorem delta_pd_4 : (of (Real.log 3 / Real.log 2)).partDens.get? 4 = some ((3 : ℤ) : ℝ) := by
  have h1 : (of (Real.log 3 / Real.log 2)).partDens.get? 4 = (of (dtail 4)).partDens.get? 0 :=
    partDens_peel 4 0
  rw [h1, CFBestApprox.partDens_get?_zero (dtail_fract_ne_4),
      show (Int.fract (dtail 4))⁻¹ = dtail 5 from rfl, of_h_eq_floor,
      dtail_floor_5]
theorem delta_pd_5 : (of (Real.log 3 / Real.log 2)).partDens.get? 5 = some ((1 : ℤ) : ℝ) := by
  have h1 : (of (Real.log 3 / Real.log 2)).partDens.get? 5 = (of (dtail 5)).partDens.get? 0 :=
    partDens_peel 5 0
  rw [h1, CFBestApprox.partDens_get?_zero (dtail_fract_ne_5),
      show (Int.fract (dtail 5))⁻¹ = dtail 6 from rfl, of_h_eq_floor,
      dtail_floor_6]
theorem delta_pd_6 : (of (Real.log 3 / Real.log 2)).partDens.get? 6 = some ((5 : ℤ) : ℝ) := by
  have h1 : (of (Real.log 3 / Real.log 2)).partDens.get? 6 = (of (dtail 6)).partDens.get? 0 :=
    partDens_peel 6 0
  rw [h1, CFBestApprox.partDens_get?_zero (dtail_fract_ne_6),
      show (Int.fract (dtail 6))⁻¹ = dtail 7 from rfl, of_h_eq_floor,
      dtail_floor_7]
theorem delta_pd_7 : (of (Real.log 3 / Real.log 2)).partDens.get? 7 = some ((2 : ℤ) : ℝ) := by
  have h1 : (of (Real.log 3 / Real.log 2)).partDens.get? 7 = (of (dtail 7)).partDens.get? 0 :=
    partDens_peel 7 0
  rw [h1, CFBestApprox.partDens_get?_zero (dtail_fract_ne_7),
      show (Int.fract (dtail 7))⁻¹ = dtail 8 from rfl, of_h_eq_floor,
      dtail_floor_8]
theorem delta_pd_8 : (of (Real.log 3 / Real.log 2)).partDens.get? 8 = some ((23 : ℤ) : ℝ) := by
  have h1 : (of (Real.log 3 / Real.log 2)).partDens.get? 8 = (of (dtail 8)).partDens.get? 0 :=
    partDens_peel 8 0
  rw [h1, CFBestApprox.partDens_get?_zero (dtail_fract_ne_8),
      show (Int.fract (dtail 8))⁻¹ = dtail 9 from rfl, of_h_eq_floor,
      dtail_floor_9]
theorem delta_pd_9 : (of (Real.log 3 / Real.log 2)).partDens.get? 9 = some ((2 : ℤ) : ℝ) := by
  have h1 : (of (Real.log 3 / Real.log 2)).partDens.get? 9 = (of (dtail 9)).partDens.get? 0 :=
    partDens_peel 9 0
  rw [h1, CFBestApprox.partDens_get?_zero (dtail_fract_ne_9),
      show (Int.fract (dtail 9))⁻¹ = dtail 10 from rfl, of_h_eq_floor,
      dtail_floor_10]
theorem delta_pd_10 : (of (Real.log 3 / Real.log 2)).partDens.get? 10 = some ((2 : ℤ) : ℝ) := by
  have h1 : (of (Real.log 3 / Real.log 2)).partDens.get? 10 = (of (dtail 10)).partDens.get? 0 :=
    partDens_peel 10 0
  rw [h1, CFBestApprox.partDens_get?_zero (dtail_fract_ne_10),
      show (Int.fract (dtail 10))⁻¹ = dtail 11 from rfl, of_h_eq_floor,
      dtail_floor_11]
theorem delta_pd_11 : (of (Real.log 3 / Real.log 2)).partDens.get? 11 = some ((1 : ℤ) : ℝ) := by
  have h1 : (of (Real.log 3 / Real.log 2)).partDens.get? 11 = (of (dtail 11)).partDens.get? 0 :=
    partDens_peel 11 0
  rw [h1, CFBestApprox.partDens_get?_zero (dtail_fract_ne_11),
      show (Int.fract (dtail 11))⁻¹ = dtail 12 from rfl, of_h_eq_floor,
      dtail_floor_12]
theorem delta_pd_12 : (of (Real.log 3 / Real.log 2)).partDens.get? 12 = some ((1 : ℤ) : ℝ) := by
  have h1 : (of (Real.log 3 / Real.log 2)).partDens.get? 12 = (of (dtail 12)).partDens.get? 0 :=
    partDens_peel 12 0
  rw [h1, CFBestApprox.partDens_get?_zero (dtail_fract_ne_12),
      show (Int.fract (dtail 12))⁻¹ = dtail 13 from rfl, of_h_eq_floor,
      dtail_floor_13]
theorem delta_pd_13 : (of (Real.log 3 / Real.log 2)).partDens.get? 13 = some ((55 : ℤ) : ℝ) := by
  have h1 : (of (Real.log 3 / Real.log 2)).partDens.get? 13 = (of (dtail 13)).partDens.get? 0 :=
    partDens_peel 13 0
  rw [h1, CFBestApprox.partDens_get?_zero (dtail_fract_ne_13),
      show (Int.fract (dtail 13))⁻¹ = dtail 14 from rfl, of_h_eq_floor,
      dtail_floor_14]
theorem delta_pd_14 : (of (Real.log 3 / Real.log 2)).partDens.get? 14 = some ((1 : ℤ) : ℝ) := by
  have h1 : (of (Real.log 3 / Real.log 2)).partDens.get? 14 = (of (dtail 14)).partDens.get? 0 :=
    partDens_peel 14 0
  rw [h1, CFBestApprox.partDens_get?_zero (dtail_fract_ne_14),
      show (Int.fract (dtail 14))⁻¹ = dtail 15 from rfl, of_h_eq_floor,
      dtail_floor_15]
theorem delta_pd_15 : (of (Real.log 3 / Real.log 2)).partDens.get? 15 = some ((4 : ℤ) : ℝ) := by
  have h1 : (of (Real.log 3 / Real.log 2)).partDens.get? 15 = (of (dtail 15)).partDens.get? 0 :=
    partDens_peel 15 0
  rw [h1, CFBestApprox.partDens_get?_zero (dtail_fract_ne_15),
      show (Int.fract (dtail 15))⁻¹ = dtail 16 from rfl, of_h_eq_floor,
      dtail_floor_16]
theorem delta_pd_16 : (of (Real.log 3 / Real.log 2)).partDens.get? 16 = some ((3 : ℤ) : ℝ) := by
  have h1 : (of (Real.log 3 / Real.log 2)).partDens.get? 16 = (of (dtail 16)).partDens.get? 0 :=
    partDens_peel 16 0
  rw [h1, CFBestApprox.partDens_get?_zero (dtail_fract_ne_16),
      show (Int.fract (dtail 16))⁻¹ = dtail 17 from rfl, of_h_eq_floor,
      dtail_floor_17]
theorem delta_pd_17 : (of (Real.log 3 / Real.log 2)).partDens.get? 17 = some ((1 : ℤ) : ℝ) := by
  have h1 : (of (Real.log 3 / Real.log 2)).partDens.get? 17 = (of (dtail 17)).partDens.get? 0 :=
    partDens_peel 17 0
  rw [h1, CFBestApprox.partDens_get?_zero (dtail_fract_ne_17),
      show (Int.fract (dtail 17))⁻¹ = dtail 18 from rfl, of_h_eq_floor,
      dtail_floor_18]
theorem delta_pd_18 : (of (Real.log 3 / Real.log 2)).partDens.get? 18 = some ((1 : ℤ) : ℝ) := by
  have h1 : (of (Real.log 3 / Real.log 2)).partDens.get? 18 = (of (dtail 18)).partDens.get? 0 :=
    partDens_peel 18 0
  rw [h1, CFBestApprox.partDens_get?_zero (dtail_fract_ne_18),
      show (Int.fract (dtail 18))⁻¹ = dtail 19 from rfl, of_h_eq_floor,
      dtail_floor_19]
theorem delta_pd_19 : (of (Real.log 3 / Real.log 2)).partDens.get? 19 = some ((15 : ℤ) : ℝ) := by
  have h1 : (of (Real.log 3 / Real.log 2)).partDens.get? 19 = (of (dtail 19)).partDens.get? 0 :=
    partDens_peel 19 0
  rw [h1, CFBestApprox.partDens_get?_zero (dtail_fract_ne_19),
      show (Int.fract (dtail 19))⁻¹ = dtail 20 from rfl, of_h_eq_floor,
      dtail_floor_20]
theorem delta_pd_20 : (of (Real.log 3 / Real.log 2)).partDens.get? 20 = some ((1 : ℤ) : ℝ) := by
  have h1 : (of (Real.log 3 / Real.log 2)).partDens.get? 20 = (of (dtail 20)).partDens.get? 0 :=
    partDens_peel 20 0
  rw [h1, CFBestApprox.partDens_get?_zero (dtail_fract_ne_20),
      show (Int.fract (dtail 20))⁻¹ = dtail 21 from rfl, of_h_eq_floor,
      dtail_floor_21]
theorem delta_pd_21 : (of (Real.log 3 / Real.log 2)).partDens.get? 21 = some ((9 : ℤ) : ℝ) := by
  have h1 : (of (Real.log 3 / Real.log 2)).partDens.get? 21 = (of (dtail 21)).partDens.get? 0 :=
    partDens_peel 21 0
  rw [h1, CFBestApprox.partDens_get?_zero (dtail_fract_ne_21),
      show (Int.fract (dtail 21))⁻¹ = dtail 22 from rfl, of_h_eq_floor,
      dtail_floor_22]
theorem delta_pd_22 : (of (Real.log 3 / Real.log 2)).partDens.get? 22 = some ((2 : ℤ) : ℝ) := by
  have h1 : (of (Real.log 3 / Real.log 2)).partDens.get? 22 = (of (dtail 22)).partDens.get? 0 :=
    partDens_peel 22 0
  rw [h1, CFBestApprox.partDens_get?_zero (dtail_fract_ne_22),
      show (Int.fract (dtail 22))⁻¹ = dtail 23 from rfl, of_h_eq_floor,
      dtail_floor_23]
theorem delta_pd_23 : (of (Real.log 3 / Real.log 2)).partDens.get? 23 = some ((5 : ℤ) : ℝ) := by
  have h1 : (of (Real.log 3 / Real.log 2)).partDens.get? 23 = (of (dtail 23)).partDens.get? 0 :=
    partDens_peel 23 0
  rw [h1, CFBestApprox.partDens_get?_zero (dtail_fract_ne_23),
      show (Int.fract (dtail 23))⁻¹ = dtail 24 from rfl, of_h_eq_floor,
      dtail_floor_24]
theorem delta_pd_24 : (of (Real.log 3 / Real.log 2)).partDens.get? 24 = some ((7 : ℤ) : ℝ) := by
  have h1 : (of (Real.log 3 / Real.log 2)).partDens.get? 24 = (of (dtail 24)).partDens.get? 0 :=
    partDens_peel 24 0
  rw [h1, CFBestApprox.partDens_get?_zero (dtail_fract_ne_24),
      show (Int.fract (dtail 24))⁻¹ = dtail 25 from rfl, of_h_eq_floor,
      dtail_floor_25]
theorem delta_pd_25 : (of (Real.log 3 / Real.log 2)).partDens.get? 25 = some ((1 : ℤ) : ℝ) := by
  have h1 : (of (Real.log 3 / Real.log 2)).partDens.get? 25 = (of (dtail 25)).partDens.get? 0 :=
    partDens_peel 25 0
  rw [h1, CFBestApprox.partDens_get?_zero (dtail_fract_ne_25),
      show (Int.fract (dtail 25))⁻¹ = dtail 26 from rfl, of_h_eq_floor,
      dtail_floor_26]
theorem delta_pd_26 : (of (Real.log 3 / Real.log 2)).partDens.get? 26 = some ((1 : ℤ) : ℝ) := by
  have h1 : (of (Real.log 3 / Real.log 2)).partDens.get? 26 = (of (dtail 26)).partDens.get? 0 :=
    partDens_peel 26 0
  rw [h1, CFBestApprox.partDens_get?_zero (dtail_fract_ne_26),
      show (Int.fract (dtail 26))⁻¹ = dtail 27 from rfl, of_h_eq_floor,
      dtail_floor_27]
theorem delta_pd_27 : (of (Real.log 3 / Real.log 2)).partDens.get? 27 = some ((4 : ℤ) : ℝ) := by
  have h1 : (of (Real.log 3 / Real.log 2)).partDens.get? 27 = (of (dtail 27)).partDens.get? 0 :=
    partDens_peel 27 0
  rw [h1, CFBestApprox.partDens_get?_zero (dtail_fract_ne_27),
      show (Int.fract (dtail 27))⁻¹ = dtail 28 from rfl, of_h_eq_floor,
      dtail_floor_28]
theorem delta_pd_28 : (of (Real.log 3 / Real.log 2)).partDens.get? 28 = some ((8 : ℤ) : ℝ) := by
  have h1 : (of (Real.log 3 / Real.log 2)).partDens.get? 28 = (of (dtail 28)).partDens.get? 0 :=
    partDens_peel 28 0
  rw [h1, CFBestApprox.partDens_get?_zero (dtail_fract_ne_28),
      show (Int.fract (dtail 28))⁻¹ = dtail 29 from rfl, of_h_eq_floor,
      dtail_floor_29]
theorem delta_pd_29 : (of (Real.log 3 / Real.log 2)).partDens.get? 29 = some ((1 : ℤ) : ℝ) := by
  have h1 : (of (Real.log 3 / Real.log 2)).partDens.get? 29 = (of (dtail 29)).partDens.get? 0 :=
    partDens_peel 29 0
  rw [h1, CFBestApprox.partDens_get?_zero (dtail_fract_ne_29),
      show (Int.fract (dtail 29))⁻¹ = dtail 30 from rfl, of_h_eq_floor,
      dtail_floor_30]
theorem delta_pd_30 : (of (Real.log 3 / Real.log 2)).partDens.get? 30 = some ((11 : ℤ) : ℝ) := by
  have h1 : (of (Real.log 3 / Real.log 2)).partDens.get? 30 = (of (dtail 30)).partDens.get? 0 :=
    partDens_peel 30 0
  rw [h1, CFBestApprox.partDens_get?_zero (dtail_fract_ne_30),
      show (Int.fract (dtail 30))⁻¹ = dtail 31 from rfl, of_h_eq_floor,
      dtail_floor_31]
theorem delta_pd_31 : (of (Real.log 3 / Real.log 2)).partDens.get? 31 = some ((1 : ℤ) : ℝ) := by
  have h1 : (of (Real.log 3 / Real.log 2)).partDens.get? 31 = (of (dtail 31)).partDens.get? 0 :=
    partDens_peel 31 0
  rw [h1, CFBestApprox.partDens_get?_zero (dtail_fract_ne_31),
      show (Int.fract (dtail 31))⁻¹ = dtail 32 from rfl, of_h_eq_floor,
      dtail_floor_32]
theorem delta_pd_32 : (of (Real.log 3 / Real.log 2)).partDens.get? 32 = some ((20 : ℤ) : ℝ) := by
  have h1 : (of (Real.log 3 / Real.log 2)).partDens.get? 32 = (of (dtail 32)).partDens.get? 0 :=
    partDens_peel 32 0
  rw [h1, CFBestApprox.partDens_get?_zero (dtail_fract_ne_32),
      show (Int.fract (dtail 32))⁻¹ = dtail 33 from rfl, of_h_eq_floor,
      dtail_floor_33]
theorem delta_pd_33 : (of (Real.log 3 / Real.log 2)).partDens.get? 33 = some ((2 : ℤ) : ℝ) := by
  have h1 : (of (Real.log 3 / Real.log 2)).partDens.get? 33 = (of (dtail 33)).partDens.get? 0 :=
    partDens_peel 33 0
  rw [h1, CFBestApprox.partDens_get?_zero (dtail_fract_ne_33),
      show (Int.fract (dtail 33))⁻¹ = dtail 34 from rfl, of_h_eq_floor,
      dtail_floor_34]
theorem delta_pd_34 : (of (Real.log 3 / Real.log 2)).partDens.get? 34 = some ((1 : ℤ) : ℝ) := by
  have h1 : (of (Real.log 3 / Real.log 2)).partDens.get? 34 = (of (dtail 34)).partDens.get? 0 :=
    partDens_peel 34 0
  rw [h1, CFBestApprox.partDens_get?_zero (dtail_fract_ne_34),
      show (Int.fract (dtail 34))⁻¹ = dtail 35 from rfl, of_h_eq_floor,
      dtail_floor_35]
theorem delta_pd_35 : (of (Real.log 3 / Real.log 2)).partDens.get? 35 = some ((10 : ℤ) : ℝ) := by
  have h1 : (of (Real.log 3 / Real.log 2)).partDens.get? 35 = (of (dtail 35)).partDens.get? 0 :=
    partDens_peel 35 0
  rw [h1, CFBestApprox.partDens_get?_zero (dtail_fract_ne_35),
      show (Int.fract (dtail 35))⁻¹ = dtail 36 from rfl, of_h_eq_floor,
      dtail_floor_36]

theorem delta_dens_0 : (of (Real.log 3 / Real.log 2)).dens 0 = (1 : ℝ) := by rw [zeroth_den_eq_one]
theorem delta_dens_1 : (of (Real.log 3 / Real.log 2)).dens 1 = (1 : ℝ) := by
  obtain ⟨gp, hs, hb⟩ := exists_s_b_of_partDen (delta_pd_0)
  rw [first_den_eq hs, hb]; norm_num
theorem delta_dens_2 : (of (Real.log 3 / Real.log 2)).dens 2 = (2 : ℝ) := by
  rw [CFBestApprox.dens_succ_succ_eq (Real.log 3 / Real.log 2) (delta_pd_1), delta_dens_1, delta_dens_0]
  norm_num
theorem delta_dens_3 : (of (Real.log 3 / Real.log 2)).dens 3 = (5 : ℝ) := by
  rw [CFBestApprox.dens_succ_succ_eq (Real.log 3 / Real.log 2) (delta_pd_2), delta_dens_2, delta_dens_1]
  norm_num
theorem delta_dens_4 : (of (Real.log 3 / Real.log 2)).dens 4 = (12 : ℝ) := by
  rw [CFBestApprox.dens_succ_succ_eq (Real.log 3 / Real.log 2) (delta_pd_3), delta_dens_3, delta_dens_2]
  norm_num
theorem delta_dens_5 : (of (Real.log 3 / Real.log 2)).dens 5 = (41 : ℝ) := by
  rw [CFBestApprox.dens_succ_succ_eq (Real.log 3 / Real.log 2) (delta_pd_4), delta_dens_4, delta_dens_3]
  norm_num
theorem delta_dens_6 : (of (Real.log 3 / Real.log 2)).dens 6 = (53 : ℝ) := by
  rw [CFBestApprox.dens_succ_succ_eq (Real.log 3 / Real.log 2) (delta_pd_5), delta_dens_5, delta_dens_4]
  norm_num
theorem delta_dens_7 : (of (Real.log 3 / Real.log 2)).dens 7 = (306 : ℝ) := by
  rw [CFBestApprox.dens_succ_succ_eq (Real.log 3 / Real.log 2) (delta_pd_6), delta_dens_6, delta_dens_5]
  norm_num
theorem delta_dens_8 : (of (Real.log 3 / Real.log 2)).dens 8 = (665 : ℝ) := by
  rw [CFBestApprox.dens_succ_succ_eq (Real.log 3 / Real.log 2) (delta_pd_7), delta_dens_7, delta_dens_6]
  norm_num
theorem delta_dens_9 : (of (Real.log 3 / Real.log 2)).dens 9 = (15601 : ℝ) := by
  rw [CFBestApprox.dens_succ_succ_eq (Real.log 3 / Real.log 2) (delta_pd_8), delta_dens_8, delta_dens_7]
  norm_num
theorem delta_dens_10 : (of (Real.log 3 / Real.log 2)).dens 10 = (31867 : ℝ) := by
  rw [CFBestApprox.dens_succ_succ_eq (Real.log 3 / Real.log 2) (delta_pd_9), delta_dens_9, delta_dens_8]
  norm_num
theorem delta_dens_11 : (of (Real.log 3 / Real.log 2)).dens 11 = (79335 : ℝ) := by
  rw [CFBestApprox.dens_succ_succ_eq (Real.log 3 / Real.log 2) (delta_pd_10), delta_dens_10, delta_dens_9]
  norm_num
theorem delta_dens_12 : (of (Real.log 3 / Real.log 2)).dens 12 = (111202 : ℝ) := by
  rw [CFBestApprox.dens_succ_succ_eq (Real.log 3 / Real.log 2) (delta_pd_11), delta_dens_11, delta_dens_10]
  norm_num
theorem delta_dens_13 : (of (Real.log 3 / Real.log 2)).dens 13 = (190537 : ℝ) := by
  rw [CFBestApprox.dens_succ_succ_eq (Real.log 3 / Real.log 2) (delta_pd_12), delta_dens_12, delta_dens_11]
  norm_num
theorem delta_dens_14 : (of (Real.log 3 / Real.log 2)).dens 14 = (10590737 : ℝ) := by
  rw [CFBestApprox.dens_succ_succ_eq (Real.log 3 / Real.log 2) (delta_pd_13), delta_dens_13, delta_dens_12]
  norm_num
theorem delta_dens_15 : (of (Real.log 3 / Real.log 2)).dens 15 = (10781274 : ℝ) := by
  rw [CFBestApprox.dens_succ_succ_eq (Real.log 3 / Real.log 2) (delta_pd_14), delta_dens_14, delta_dens_13]
  norm_num
theorem delta_dens_16 : (of (Real.log 3 / Real.log 2)).dens 16 = (53715833 : ℝ) := by
  rw [CFBestApprox.dens_succ_succ_eq (Real.log 3 / Real.log 2) (delta_pd_15), delta_dens_15, delta_dens_14]
  norm_num
theorem delta_dens_17 : (of (Real.log 3 / Real.log 2)).dens 17 = (171928773 : ℝ) := by
  rw [CFBestApprox.dens_succ_succ_eq (Real.log 3 / Real.log 2) (delta_pd_16), delta_dens_16, delta_dens_15]
  norm_num
theorem delta_dens_18 : (of (Real.log 3 / Real.log 2)).dens 18 = (225644606 : ℝ) := by
  rw [CFBestApprox.dens_succ_succ_eq (Real.log 3 / Real.log 2) (delta_pd_17), delta_dens_17, delta_dens_16]
  norm_num
theorem delta_dens_19 : (of (Real.log 3 / Real.log 2)).dens 19 = (397573379 : ℝ) := by
  rw [CFBestApprox.dens_succ_succ_eq (Real.log 3 / Real.log 2) (delta_pd_18), delta_dens_18, delta_dens_17]
  norm_num
theorem delta_dens_20 : (of (Real.log 3 / Real.log 2)).dens 20 = (6189245291 : ℝ) := by
  rw [CFBestApprox.dens_succ_succ_eq (Real.log 3 / Real.log 2) (delta_pd_19), delta_dens_19, delta_dens_18]
  norm_num
theorem delta_dens_21 : (of (Real.log 3 / Real.log 2)).dens 21 = (6586818670 : ℝ) := by
  rw [CFBestApprox.dens_succ_succ_eq (Real.log 3 / Real.log 2) (delta_pd_20), delta_dens_20, delta_dens_19]
  norm_num
theorem delta_dens_22 : (of (Real.log 3 / Real.log 2)).dens 22 = (65470613321 : ℝ) := by
  rw [CFBestApprox.dens_succ_succ_eq (Real.log 3 / Real.log 2) (delta_pd_21), delta_dens_21, delta_dens_20]
  norm_num
theorem delta_dens_23 : (of (Real.log 3 / Real.log 2)).dens 23 = (137528045312 : ℝ) := by
  rw [CFBestApprox.dens_succ_succ_eq (Real.log 3 / Real.log 2) (delta_pd_22), delta_dens_22, delta_dens_21]
  norm_num
theorem delta_dens_24 : (of (Real.log 3 / Real.log 2)).dens 24 = (753110839881 : ℝ) := by
  rw [CFBestApprox.dens_succ_succ_eq (Real.log 3 / Real.log 2) (delta_pd_23), delta_dens_23, delta_dens_22]
  norm_num
theorem delta_dens_25 : (of (Real.log 3 / Real.log 2)).dens 25 = (5409303924479 : ℝ) := by
  rw [CFBestApprox.dens_succ_succ_eq (Real.log 3 / Real.log 2) (delta_pd_24), delta_dens_24, delta_dens_23]
  norm_num
theorem delta_dens_26 : (of (Real.log 3 / Real.log 2)).dens 26 = (6162414764360 : ℝ) := by
  rw [CFBestApprox.dens_succ_succ_eq (Real.log 3 / Real.log 2) (delta_pd_25), delta_dens_25, delta_dens_24]
  norm_num
theorem delta_dens_27 : (of (Real.log 3 / Real.log 2)).dens 27 = (11571718688839 : ℝ) := by
  rw [CFBestApprox.dens_succ_succ_eq (Real.log 3 / Real.log 2) (delta_pd_26), delta_dens_26, delta_dens_25]
  norm_num
theorem delta_dens_28 : (of (Real.log 3 / Real.log 2)).dens 28 = (52449289519716 : ℝ) := by
  rw [CFBestApprox.dens_succ_succ_eq (Real.log 3 / Real.log 2) (delta_pd_27), delta_dens_27, delta_dens_26]
  norm_num
theorem delta_dens_29 : (of (Real.log 3 / Real.log 2)).dens 29 = (431166034846567 : ℝ) := by
  rw [CFBestApprox.dens_succ_succ_eq (Real.log 3 / Real.log 2) (delta_pd_28), delta_dens_28, delta_dens_27]
  norm_num
theorem delta_dens_30 : (of (Real.log 3 / Real.log 2)).dens 30 = (483615324366283 : ℝ) := by
  rw [CFBestApprox.dens_succ_succ_eq (Real.log 3 / Real.log 2) (delta_pd_29), delta_dens_29, delta_dens_28]
  norm_num
theorem delta_dens_31 : (of (Real.log 3 / Real.log 2)).dens 31 = (5750934602875680 : ℝ) := by
  rw [CFBestApprox.dens_succ_succ_eq (Real.log 3 / Real.log 2) (delta_pd_30), delta_dens_30, delta_dens_29]
  norm_num
theorem delta_dens_32 : (of (Real.log 3 / Real.log 2)).dens 32 = (6234549927241963 : ℝ) := by
  rw [CFBestApprox.dens_succ_succ_eq (Real.log 3 / Real.log 2) (delta_pd_31), delta_dens_31, delta_dens_30]
  norm_num
theorem delta_dens_33 : (of (Real.log 3 / Real.log 2)).dens 33 = (130441933147714940 : ℝ) := by
  rw [CFBestApprox.dens_succ_succ_eq (Real.log 3 / Real.log 2) (delta_pd_32), delta_dens_32, delta_dens_31]
  norm_num
theorem delta_dens_34 : (of (Real.log 3 / Real.log 2)).dens 34 = (267118416222671843 : ℝ) := by
  rw [CFBestApprox.dens_succ_succ_eq (Real.log 3 / Real.log 2) (delta_pd_33), delta_dens_33, delta_dens_32]
  norm_num
theorem delta_dens_35 : (of (Real.log 3 / Real.log 2)).dens 35 = (397560349370386783 : ℝ) := by
  rw [CFBestApprox.dens_succ_succ_eq (Real.log 3 / Real.log 2) (delta_pd_34), delta_dens_34, delta_dens_33]
  norm_num
theorem delta_dens_36 : (of (Real.log 3 / Real.log 2)).dens 36 = (4242721909926539673 : ℝ) := by
  rw [CFBestApprox.dens_succ_succ_eq (Real.log 3 / Real.log 2) (delta_pd_35), delta_dens_35, delta_dens_34]
  norm_num

/-- q₃₅ -/
theorem dens35 : (of (Real.log 3 / Real.log 2)).dens 35 = 397560349370386783 := delta_dens_35
/-- q₃₆ -/
theorem dens36 : (of (Real.log 3 / Real.log 2)).dens 36 = 4242721909926539673 := delta_dens_36

end Collatz.CFDepth36

#print axioms Collatz.CFDepth36.dens35
#print axioms Collatz.CFDepth36.dens36

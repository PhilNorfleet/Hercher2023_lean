import Mathlib
import Collatz.DeltaBoundsTight

/-!
# Continued-fraction convergents of `δ = log₂ 3` and the Legendre-forcing bootstrap

This file builds the certified continued-fraction foundation for a rigorous
"no `m`-cycle" Collatz result, on top of the tight bracket
`Collatz.delta_lb`/`Collatz.delta_ub` for `δ := Real.log 3 / Real.log 2`
(width `< 10⁻⁴³`).

## Contents

* `den_ge_of_between` — the **K-lower-bound mechanism**.  From the determinant
  relation `p'·q − p·q' = 1` of two consecutive convergents, *any* rational
  `N/K` lying strictly between them satisfies `q + q' ≤ K`.  Pure integer
  arithmetic; this is what turns "the cycle's ratio lands next to `δ`" into a
  denominator lower bound.

* `legendre_forcing` — the **single-round Legendre-forcing lemma** (bootstrap
  template).  If `|δ − N/K| < 1/(2K²)` then `N/K` is a convergent of `δ`
  (`Real.exists_rat_eq_convergent`).

* `delta_convergents_0_5` — the CF expansion `δ = [1;1,1,2,2,3,…]` identified
  with `Real.convergent` for the first six indices, i.e. the base case
  `convergent = [1, 2, 3/2, 8/5, 19/12, 65/41]`.  Each partial quotient
  `aₖ = ⌊Gᵏδ⌋` (`G` the Gauss map) is computed from the certified bracket.

* `det_conv_j` (`j = 0..36`) — the determinant ledger
  `p_{j+1}·q_j − p_j·q_{j+1} = (−1)^j`, verified `norm_num`.

* `conv_lt_delta_j` / `delta_lt_conv_j` (`j = 0..37`) — the bracketing ledger:
  even-index convergents lie below `δ` (through `D_LO`), odd-index above
  (through `D_HI`).  Denominators reach `q₃₇ ≈ 4.6·10¹⁸`.

* `K_lower_top_bracket` — a concrete instantiation: any `N/K` strictly between
  `convergent 36` and `convergent 37` has `K ≥ q₃₆ + q₃₇ = 8 883 004 169 223 466 129`.

All convergents were verified numerically (exact `Fraction` arithmetic) before
being asserted.  The regular continued fraction of `δ` used here is
`[1;1,1,2,2,3,1,5,2,23,2,2,1,1,55,1,4,3,1,1,15,1,9,2,5,7,1,1,4,8,1,11,1,20,2,1,10,…]`.
-/

namespace Collatz

/-! ### The denominator lower bound from the determinant relation. -/

/-- **K-lower-bound mechanism.**  If two consecutive convergents `p/q`, `p'/q'`
satisfy the determinant relation `p'·q − p·q' = 1` (`q, q' > 0`), then any
rational `N/K` (`K > 0`) lying strictly between them — `p·K < N·q` and
`N·q' < p'·K` — has denominator at least `q + q'`.

Proof: `N·q − p·K ≥ 1` and `p'·K − N·q' ≥ 1` are positive integers, and
`K = q'·(N·q − p·K) + q·(p'·K − N·q')` by the determinant identity, whence
`K ≥ q' + q`.  This is the Stern–Brocot / best-approximation denominator bound. -/
theorem den_ge_of_between {p q p' q' N K : ℤ} (hq : 0 < q) (hq' : 0 < q')
    (hdet : p' * q - p * q' = 1)
    (hlow : p * K < N * q) (hhigh : N * q' < p' * K) : q + q' ≤ K := by
  have h1 : 1 ≤ N * q - p * K := by omega
  have h2 : 1 ≤ p' * K - N * q' := by omega
  have hexp : K = q' * (N * q - p * K) + q * (p' * K - N * q') := by
    linear_combination (-K) * hdet
  nlinarith [mul_le_mul_of_nonneg_left h1 hq'.le, mul_le_mul_of_nonneg_left h2 hq.le]

/-! ### The single-round Legendre-forcing lemma. -/

/-- **Legendre forcing (bootstrap template).**  If a natural ratio `N/K`
(`K > 0`) approximates `δ = log₂ 3` to within `1/(2K²)`, then `N/K` (as a
rational) is one of the convergents `δ.convergent n`.

This is `Real.exists_rat_eq_convergent` adapted to a not-necessarily-reduced
`N/K`: its reduced denominator `q.den` divides `K`, so `q.den ≤ K` and the
hypothesis `|δ − N/K| < 1/(2K²) ≤ 1/(2·q.den²)` is exactly Legendre's. -/
theorem legendre_forcing {N K : ℕ} (hK : 0 < K)
    (hclose : |Real.log 3 / Real.log 2 - (N : ℝ) / K| < 1 / (2 * (K : ℝ) ^ 2)) :
    ∃ n, ((N : ℚ) / K) = (Real.log 3 / Real.log 2).convergent n := by
  set q : ℚ := (N : ℚ) / K with hq
  have hqden : (q.den : ℝ) ≤ K := by
    have hdvd : q.den ∣ K := by
      have hd := Rat.den_dvd (N : ℤ) (K : ℤ)
      rw [Rat.divInt_eq_div] at hd; push_cast at hd
      rwa [Int.natCast_dvd_natCast] at hd
    exact_mod_cast Nat.le_of_dvd hK hdvd
  apply Real.exists_rat_eq_convergent
  have hcast : ((q : ℝ)) = (N : ℝ) / K := by push_cast [hq]; ring
  rw [hcast]
  refine hclose.trans_le ?_
  apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
  have hden_pos : (0 : ℝ) < q.den := by exact_mod_cast q.pos
  have hKpos : (0 : ℝ) < K := by exact_mod_cast hK
  nlinarith [hqden, hden_pos, hKpos]

/-! ### CF expansion of δ: the first six convergents identified with `Real.convergent`.
Establishes `δ = [1;1,1,2,2,3,…]` at the base-case level by computing the Gauss orbit
floors `⌊Gᵏδ⌋ = aₖ` from the certified bracket `delta_lb`/`delta_ub`. -/

/-- The first six convergents of `δ` as values of `Real.convergent`:
    `[1, 2, 3/2, 8/5, 19/12, 65/41]`. -/
theorem delta_convergents_0_5 :
    (Real.log 3/Real.log 2).convergent 0 = 1 ∧
    (Real.log 3/Real.log 2).convergent 1 = 2 ∧
    (Real.log 3/Real.log 2).convergent 2 = 3/2 ∧
    (Real.log 3/Real.log 2).convergent 3 = 8/5 ∧
    (Real.log 3/Real.log 2).convergent 4 = 19/12 ∧
    (Real.log 3/Real.log 2).convergent 5 = 65/41 := by
  have hlo := Collatz.delta_lb
  have hhi := Collatz.delta_ub
  set δ := Real.log 3 / Real.log 2 with hδ
  have hd1 : (0:ℝ) < δ - 1 := by nlinarith [hlo]
  have hd2 : (0:ℝ) < 2 - δ := by nlinarith [hhi]
  have hd3 : (0:ℝ) < 2*δ - 3 := by nlinarith [hlo]
  have hd4 : (0:ℝ) < 8 - 5*δ := by nlinarith [hhi]
  have hd5 : (0:ℝ) < 12*δ - 19 := by nlinarith [hlo]
  have hn1 : (δ - 1 : ℝ) ≠ 0 := hd1.ne'
  have hn2 : (2 - δ : ℝ) ≠ 0 := hd2.ne'
  have hn3 : (2*δ - 3 : ℝ) ≠ 0 := hd3.ne'
  have hn4 : (8 - 5*δ : ℝ) ≠ 0 := hd4.ne'
  have hf0 : ⌊δ⌋ = 1 := by
    rw [Int.floor_eq_iff]; exact ⟨by push_cast; nlinarith [hlo], by push_cast; nlinarith [hhi]⟩
  set T1 := (Int.fract δ)⁻¹ with hT1def
  have hT1 : T1 = (δ - 1)⁻¹ := by rw [hT1def, Int.fract, hf0]; push_cast; ring
  have hf1 : ⌊T1⌋ = 1 := by
    rw [hT1, Int.floor_eq_iff]
    exact ⟨by push_cast; rw [le_inv_comm₀ (by norm_num) hd1]; nlinarith [hhi],
           by push_cast; rw [inv_lt_iff_one_lt_mul₀ hd1]; nlinarith [hlo]⟩
  set T2 := (Int.fract T1)⁻¹ with hT2def
  have hT2 : T2 = (δ - 1)/(2 - δ) := by
    rw [hT2def, Int.fract, hf1, hT1]; push_cast
    rw [show ((δ-1)⁻¹ - 1 : ℝ) = (2-δ)/(δ-1) by rw [inv_eq_one_div, div_sub' (hc:=hn1)]; ring, inv_div]
  have hf2 : ⌊T2⌋ = 1 := by
    rw [hT2, Int.floor_eq_iff]
    exact ⟨by push_cast; rw [le_div_iff₀ hd2]; nlinarith [hlo],
           by push_cast; rw [div_lt_iff₀ hd2]; nlinarith [hhi]⟩
  set T3 := (Int.fract T2)⁻¹ with hT3def
  have hT3 : T3 = (2 - δ)/(2*δ - 3) := by
    rw [hT3def, Int.fract, hf2, hT2]; push_cast
    rw [show ((δ-1)/(2-δ) - 1 : ℝ) = (2*δ-3)/(2-δ) by rw [div_sub' (hc:=hn2)]; ring, inv_div]
  have hf3 : ⌊T3⌋ = 2 := by
    rw [hT3, Int.floor_eq_iff]
    exact ⟨by push_cast; rw [le_div_iff₀ hd3]; nlinarith [hhi],
           by push_cast; rw [div_lt_iff₀ hd3]; nlinarith [hlo]⟩
  set T4 := (Int.fract T3)⁻¹ with hT4def
  have hT4 : T4 = (2*δ - 3)/(8 - 5*δ) := by
    rw [hT4def, Int.fract, hf3, hT3]; push_cast
    rw [show ((2-δ)/(2*δ-3) - 2 : ℝ) = (8-5*δ)/(2*δ-3) by rw [div_sub' (hc:=hn3)]; ring, inv_div]
  have hf4 : ⌊T4⌋ = 2 := by
    rw [hT4, Int.floor_eq_iff]
    exact ⟨by push_cast; rw [le_div_iff₀ hd4]; nlinarith [hlo],
           by push_cast; rw [div_lt_iff₀ hd4]; nlinarith [hhi]⟩
  set T5 := (Int.fract T4)⁻¹ with hT5def
  have hT5 : T5 = (8 - 5*δ)/(12*δ - 19) := by
    rw [hT5def, Int.fract, hf4, hT4]; push_cast
    rw [show ((2*δ-3)/(8-5*δ) - 2 : ℝ) = (12*δ-19)/(8-5*δ) by rw [div_sub' (hc:=hn4)]; ring, inv_div]
  have hf5 : ⌊T5⌋ = 3 := by
    rw [hT5, Int.floor_eq_iff]
    exact ⟨by push_cast; rw [le_div_iff₀ hd5]; nlinarith [hhi],
           by push_cast; rw [div_lt_iff₀ hd5]; nlinarith [hlo]⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Real.convergent_zero, hf0]; norm_num
  · rw [Real.convergent_succ, Real.convergent_zero, ← hT1def, hf0, hf1]; norm_num
  · rw [Real.convergent_succ, Real.convergent_succ, Real.convergent_zero,
        ← hT1def, ← hT2def, hf0, hf1, hf2]; norm_num
  · rw [Real.convergent_succ, Real.convergent_succ, Real.convergent_succ, Real.convergent_zero,
        ← hT1def, ← hT2def, ← hT3def, hf0, hf1, hf2, hf3]; norm_num
  · rw [Real.convergent_succ, Real.convergent_succ, Real.convergent_succ, Real.convergent_succ,
        Real.convergent_zero, ← hT1def, ← hT2def, ← hT3def, ← hT4def, hf0, hf1, hf2, hf3, hf4]
    norm_num
  · rw [Real.convergent_succ, Real.convergent_succ, Real.convergent_succ, Real.convergent_succ,
        Real.convergent_succ, Real.convergent_zero,
        ← hT1def, ← hT2def, ← hT3def, ← hT4def, ← hT5def, hf0, hf1, hf2, hf3, hf4, hf5]
    norm_num
/-! ### Determinant ledger: `p_{j+1}·q_j − p_j·q_{j+1} = (−1)^j` (integer identities). -/

/-- Determinant relation between convergents 0 and 1. -/
theorem det_conv_0 : (2:ℤ) * 1 - 1 * 1 = 1 := by norm_num

/-- Determinant relation between convergents 1 and 2. -/
theorem det_conv_1 : (3:ℤ) * 1 - 2 * 2 = -1 := by norm_num

/-- Determinant relation between convergents 2 and 3. -/
theorem det_conv_2 : (8:ℤ) * 2 - 3 * 5 = 1 := by norm_num

/-- Determinant relation between convergents 3 and 4. -/
theorem det_conv_3 : (19:ℤ) * 5 - 8 * 12 = -1 := by norm_num

/-- Determinant relation between convergents 4 and 5. -/
theorem det_conv_4 : (65:ℤ) * 12 - 19 * 41 = 1 := by norm_num

/-- Determinant relation between convergents 5 and 6. -/
theorem det_conv_5 : (84:ℤ) * 41 - 65 * 53 = -1 := by norm_num

/-- Determinant relation between convergents 6 and 7. -/
theorem det_conv_6 : (485:ℤ) * 53 - 84 * 306 = 1 := by norm_num

/-- Determinant relation between convergents 7 and 8. -/
theorem det_conv_7 : (1054:ℤ) * 306 - 485 * 665 = -1 := by norm_num

/-- Determinant relation between convergents 8 and 9. -/
theorem det_conv_8 : (24727:ℤ) * 665 - 1054 * 15601 = 1 := by norm_num

/-- Determinant relation between convergents 9 and 10. -/
theorem det_conv_9 : (50508:ℤ) * 15601 - 24727 * 31867 = -1 := by norm_num

/-- Determinant relation between convergents 10 and 11. -/
theorem det_conv_10 : (125743:ℤ) * 31867 - 50508 * 79335 = 1 := by norm_num

/-- Determinant relation between convergents 11 and 12. -/
theorem det_conv_11 : (176251:ℤ) * 79335 - 125743 * 111202 = -1 := by norm_num

/-- Determinant relation between convergents 12 and 13. -/
theorem det_conv_12 : (301994:ℤ) * 111202 - 176251 * 190537 = 1 := by norm_num

/-- Determinant relation between convergents 13 and 14. -/
theorem det_conv_13 : (16785921:ℤ) * 190537 - 301994 * 10590737 = -1 := by norm_num

/-- Determinant relation between convergents 14 and 15. -/
theorem det_conv_14 : (17087915:ℤ) * 10590737 - 16785921 * 10781274 = 1 := by norm_num

/-- Determinant relation between convergents 15 and 16. -/
theorem det_conv_15 : (85137581:ℤ) * 10781274 - 17087915 * 53715833 = -1 := by norm_num

/-- Determinant relation between convergents 16 and 17. -/
theorem det_conv_16 : (272500658:ℤ) * 53715833 - 85137581 * 171928773 = 1 := by norm_num

/-- Determinant relation between convergents 17 and 18. -/
theorem det_conv_17 : (357638239:ℤ) * 171928773 - 272500658 * 225644606 = -1 := by norm_num

/-- Determinant relation between convergents 18 and 19. -/
theorem det_conv_18 : (630138897:ℤ) * 225644606 - 357638239 * 397573379 = 1 := by norm_num

/-- Determinant relation between convergents 19 and 20. -/
theorem det_conv_19 : (9809721694:ℤ) * 397573379 - 630138897 * 6189245291 = -1 := by norm_num

/-- Determinant relation between convergents 20 and 21. -/
theorem det_conv_20 : (10439860591:ℤ) * 6189245291 - 9809721694 * 6586818670 = 1 := by norm_num

/-- Determinant relation between convergents 21 and 22. -/
theorem det_conv_21 : (103768467013:ℤ) * 6586818670 - 10439860591 * 65470613321 = -1 := by norm_num

/-- Determinant relation between convergents 22 and 23. -/
theorem det_conv_22 : (217976794617:ℤ) * 65470613321 - 103768467013 * 137528045312 = 1 := by norm_num

/-- Determinant relation between convergents 23 and 24. -/
theorem det_conv_23 : (1193652440098:ℤ) * 137528045312 - 217976794617 * 753110839881 = -1 := by norm_num

/-- Determinant relation between convergents 24 and 25. -/
theorem det_conv_24 : (8573543875303:ℤ) * 753110839881 - 1193652440098 * 5409303924479 = 1 := by norm_num

/-- Determinant relation between convergents 25 and 26. -/
theorem det_conv_25 : (9767196315401:ℤ) * 5409303924479 - 8573543875303 * 6162414764360 = -1 := by norm_num

/-- Determinant relation between convergents 26 and 27. -/
theorem det_conv_26 : (18340740190704:ℤ) * 6162414764360 - 9767196315401 * 11571718688839 = 1 := by norm_num

/-- Determinant relation between convergents 27 and 28. -/
theorem det_conv_27 : (83130157078217:ℤ) * 11571718688839 - 18340740190704 * 52449289519716 = -1 := by norm_num

/-- Determinant relation between convergents 28 and 29. -/
theorem det_conv_28 : (683381996816440:ℤ) * 52449289519716 - 83130157078217 * 431166034846567 = 1 := by norm_num

/-- Determinant relation between convergents 29 and 30. -/
theorem det_conv_29 : (766512153894657:ℤ) * 431166034846567 - 683381996816440 * 483615324366283 = -1 := by norm_num

/-- Determinant relation between convergents 30 and 31. -/
theorem det_conv_30 : (9115015689657667:ℤ) * 483615324366283 - 766512153894657 * 5750934602875680 = 1 := by norm_num

/-- Determinant relation between convergents 31 and 32. -/
theorem det_conv_31 : (9881527843552324:ℤ) * 5750934602875680 - 9115015689657667 * 6234549927241963 = -1 := by norm_num

/-- Determinant relation between convergents 32 and 33. -/
theorem det_conv_32 : (206745572560704147:ℤ) * 6234549927241963 - 9881527843552324 * 130441933147714940 = 1 := by norm_num

/-- Determinant relation between convergents 33 and 34. -/
theorem det_conv_33 : (423372672964960618:ℤ) * 130441933147714940 - 206745572560704147 * 267118416222671843 = -1 := by norm_num

/-- Determinant relation between convergents 34 and 35. -/
theorem det_conv_34 : (630118245525664765:ℤ) * 267118416222671843 - 423372672964960618 * 397560349370386783 = 1 := by norm_num

/-- Determinant relation between convergents 35 and 36. -/
theorem det_conv_35 : (6724555128221608268:ℤ) * 397560349370386783 - 630118245525664765 * 4242721909926539673 = -1 := by norm_num

/-- Determinant relation between convergents 36 and 37. -/
theorem det_conv_36 : (7354673373747273033:ℤ) * 4242721909926539673 - 6724555128221608268 * 4640282259296926456 = 1 := by norm_num

/-! ### Bracketing ledger: even-index convergents `< δ`, odd-index `> δ`. -/

/-- Convergent 0 = 1/1 lies below δ (via `D_LO`). -/
theorem conv_lt_delta_0 : (1:ℝ)/1 < Real.log 3/Real.log 2 := by
  have h := Collatz.delta_lb
  have hb : (1:ℝ)/1 < (158496250072115618145373894394781650875981440473979:ℝ)/100000000000000000000000000000000000000000000000000 := by
    rw [div_lt_div_iff₀ (by norm_num) (by norm_num)]; norm_num
  linarith

/-- Convergent 1 = 2/1 lies above δ (via `D_HI`). -/
theorem delta_lt_conv_1 : Real.log 3/Real.log 2 < (2:ℝ)/1 := by
  have h := Collatz.delta_ub
  have hb : (158496250072115618145373894394781650875981441064591:ℝ)/100000000000000000000000000000000000000000000000000 < (2:ℝ)/1 := by
    rw [div_lt_div_iff₀ (by norm_num) (by norm_num)]; norm_num
  linarith

/-- Convergent 2 = 3/2 lies below δ (via `D_LO`). -/
theorem conv_lt_delta_2 : (3:ℝ)/2 < Real.log 3/Real.log 2 := by
  have h := Collatz.delta_lb
  have hb : (3:ℝ)/2 < (158496250072115618145373894394781650875981440473979:ℝ)/100000000000000000000000000000000000000000000000000 := by
    rw [div_lt_div_iff₀ (by norm_num) (by norm_num)]; norm_num
  linarith

/-- Convergent 3 = 8/5 lies above δ (via `D_HI`). -/
theorem delta_lt_conv_3 : Real.log 3/Real.log 2 < (8:ℝ)/5 := by
  have h := Collatz.delta_ub
  have hb : (158496250072115618145373894394781650875981441064591:ℝ)/100000000000000000000000000000000000000000000000000 < (8:ℝ)/5 := by
    rw [div_lt_div_iff₀ (by norm_num) (by norm_num)]; norm_num
  linarith

/-- Convergent 4 = 19/12 lies below δ (via `D_LO`). -/
theorem conv_lt_delta_4 : (19:ℝ)/12 < Real.log 3/Real.log 2 := by
  have h := Collatz.delta_lb
  have hb : (19:ℝ)/12 < (158496250072115618145373894394781650875981440473979:ℝ)/100000000000000000000000000000000000000000000000000 := by
    rw [div_lt_div_iff₀ (by norm_num) (by norm_num)]; norm_num
  linarith

/-- Convergent 5 = 65/41 lies above δ (via `D_HI`). -/
theorem delta_lt_conv_5 : Real.log 3/Real.log 2 < (65:ℝ)/41 := by
  have h := Collatz.delta_ub
  have hb : (158496250072115618145373894394781650875981441064591:ℝ)/100000000000000000000000000000000000000000000000000 < (65:ℝ)/41 := by
    rw [div_lt_div_iff₀ (by norm_num) (by norm_num)]; norm_num
  linarith

/-- Convergent 6 = 84/53 lies below δ (via `D_LO`). -/
theorem conv_lt_delta_6 : (84:ℝ)/53 < Real.log 3/Real.log 2 := by
  have h := Collatz.delta_lb
  have hb : (84:ℝ)/53 < (158496250072115618145373894394781650875981440473979:ℝ)/100000000000000000000000000000000000000000000000000 := by
    rw [div_lt_div_iff₀ (by norm_num) (by norm_num)]; norm_num
  linarith

/-- Convergent 7 = 485/306 lies above δ (via `D_HI`). -/
theorem delta_lt_conv_7 : Real.log 3/Real.log 2 < (485:ℝ)/306 := by
  have h := Collatz.delta_ub
  have hb : (158496250072115618145373894394781650875981441064591:ℝ)/100000000000000000000000000000000000000000000000000 < (485:ℝ)/306 := by
    rw [div_lt_div_iff₀ (by norm_num) (by norm_num)]; norm_num
  linarith

/-- Convergent 8 = 1054/665 lies below δ (via `D_LO`). -/
theorem conv_lt_delta_8 : (1054:ℝ)/665 < Real.log 3/Real.log 2 := by
  have h := Collatz.delta_lb
  have hb : (1054:ℝ)/665 < (158496250072115618145373894394781650875981440473979:ℝ)/100000000000000000000000000000000000000000000000000 := by
    rw [div_lt_div_iff₀ (by norm_num) (by norm_num)]; norm_num
  linarith

/-- Convergent 9 = 24727/15601 lies above δ (via `D_HI`). -/
theorem delta_lt_conv_9 : Real.log 3/Real.log 2 < (24727:ℝ)/15601 := by
  have h := Collatz.delta_ub
  have hb : (158496250072115618145373894394781650875981441064591:ℝ)/100000000000000000000000000000000000000000000000000 < (24727:ℝ)/15601 := by
    rw [div_lt_div_iff₀ (by norm_num) (by norm_num)]; norm_num
  linarith

/-- Convergent 10 = 50508/31867 lies below δ (via `D_LO`). -/
theorem conv_lt_delta_10 : (50508:ℝ)/31867 < Real.log 3/Real.log 2 := by
  have h := Collatz.delta_lb
  have hb : (50508:ℝ)/31867 < (158496250072115618145373894394781650875981440473979:ℝ)/100000000000000000000000000000000000000000000000000 := by
    rw [div_lt_div_iff₀ (by norm_num) (by norm_num)]; norm_num
  linarith

/-- Convergent 11 = 125743/79335 lies above δ (via `D_HI`). -/
theorem delta_lt_conv_11 : Real.log 3/Real.log 2 < (125743:ℝ)/79335 := by
  have h := Collatz.delta_ub
  have hb : (158496250072115618145373894394781650875981441064591:ℝ)/100000000000000000000000000000000000000000000000000 < (125743:ℝ)/79335 := by
    rw [div_lt_div_iff₀ (by norm_num) (by norm_num)]; norm_num
  linarith

/-- Convergent 12 = 176251/111202 lies below δ (via `D_LO`). -/
theorem conv_lt_delta_12 : (176251:ℝ)/111202 < Real.log 3/Real.log 2 := by
  have h := Collatz.delta_lb
  have hb : (176251:ℝ)/111202 < (158496250072115618145373894394781650875981440473979:ℝ)/100000000000000000000000000000000000000000000000000 := by
    rw [div_lt_div_iff₀ (by norm_num) (by norm_num)]; norm_num
  linarith

/-- Convergent 13 = 301994/190537 lies above δ (via `D_HI`). -/
theorem delta_lt_conv_13 : Real.log 3/Real.log 2 < (301994:ℝ)/190537 := by
  have h := Collatz.delta_ub
  have hb : (158496250072115618145373894394781650875981441064591:ℝ)/100000000000000000000000000000000000000000000000000 < (301994:ℝ)/190537 := by
    rw [div_lt_div_iff₀ (by norm_num) (by norm_num)]; norm_num
  linarith

/-- Convergent 14 = 16785921/10590737 lies below δ (via `D_LO`). -/
theorem conv_lt_delta_14 : (16785921:ℝ)/10590737 < Real.log 3/Real.log 2 := by
  have h := Collatz.delta_lb
  have hb : (16785921:ℝ)/10590737 < (158496250072115618145373894394781650875981440473979:ℝ)/100000000000000000000000000000000000000000000000000 := by
    rw [div_lt_div_iff₀ (by norm_num) (by norm_num)]; norm_num
  linarith

/-- Convergent 15 = 17087915/10781274 lies above δ (via `D_HI`). -/
theorem delta_lt_conv_15 : Real.log 3/Real.log 2 < (17087915:ℝ)/10781274 := by
  have h := Collatz.delta_ub
  have hb : (158496250072115618145373894394781650875981441064591:ℝ)/100000000000000000000000000000000000000000000000000 < (17087915:ℝ)/10781274 := by
    rw [div_lt_div_iff₀ (by norm_num) (by norm_num)]; norm_num
  linarith

/-- Convergent 16 = 85137581/53715833 lies below δ (via `D_LO`). -/
theorem conv_lt_delta_16 : (85137581:ℝ)/53715833 < Real.log 3/Real.log 2 := by
  have h := Collatz.delta_lb
  have hb : (85137581:ℝ)/53715833 < (158496250072115618145373894394781650875981440473979:ℝ)/100000000000000000000000000000000000000000000000000 := by
    rw [div_lt_div_iff₀ (by norm_num) (by norm_num)]; norm_num
  linarith

/-- Convergent 17 = 272500658/171928773 lies above δ (via `D_HI`). -/
theorem delta_lt_conv_17 : Real.log 3/Real.log 2 < (272500658:ℝ)/171928773 := by
  have h := Collatz.delta_ub
  have hb : (158496250072115618145373894394781650875981441064591:ℝ)/100000000000000000000000000000000000000000000000000 < (272500658:ℝ)/171928773 := by
    rw [div_lt_div_iff₀ (by norm_num) (by norm_num)]; norm_num
  linarith

/-- Convergent 18 = 357638239/225644606 lies below δ (via `D_LO`). -/
theorem conv_lt_delta_18 : (357638239:ℝ)/225644606 < Real.log 3/Real.log 2 := by
  have h := Collatz.delta_lb
  have hb : (357638239:ℝ)/225644606 < (158496250072115618145373894394781650875981440473979:ℝ)/100000000000000000000000000000000000000000000000000 := by
    rw [div_lt_div_iff₀ (by norm_num) (by norm_num)]; norm_num
  linarith

/-- Convergent 19 = 630138897/397573379 lies above δ (via `D_HI`). -/
theorem delta_lt_conv_19 : Real.log 3/Real.log 2 < (630138897:ℝ)/397573379 := by
  have h := Collatz.delta_ub
  have hb : (158496250072115618145373894394781650875981441064591:ℝ)/100000000000000000000000000000000000000000000000000 < (630138897:ℝ)/397573379 := by
    rw [div_lt_div_iff₀ (by norm_num) (by norm_num)]; norm_num
  linarith

/-- Convergent 20 = 9809721694/6189245291 lies below δ (via `D_LO`). -/
theorem conv_lt_delta_20 : (9809721694:ℝ)/6189245291 < Real.log 3/Real.log 2 := by
  have h := Collatz.delta_lb
  have hb : (9809721694:ℝ)/6189245291 < (158496250072115618145373894394781650875981440473979:ℝ)/100000000000000000000000000000000000000000000000000 := by
    rw [div_lt_div_iff₀ (by norm_num) (by norm_num)]; norm_num
  linarith

/-- Convergent 21 = 10439860591/6586818670 lies above δ (via `D_HI`). -/
theorem delta_lt_conv_21 : Real.log 3/Real.log 2 < (10439860591:ℝ)/6586818670 := by
  have h := Collatz.delta_ub
  have hb : (158496250072115618145373894394781650875981441064591:ℝ)/100000000000000000000000000000000000000000000000000 < (10439860591:ℝ)/6586818670 := by
    rw [div_lt_div_iff₀ (by norm_num) (by norm_num)]; norm_num
  linarith

/-- Convergent 22 = 103768467013/65470613321 lies below δ (via `D_LO`). -/
theorem conv_lt_delta_22 : (103768467013:ℝ)/65470613321 < Real.log 3/Real.log 2 := by
  have h := Collatz.delta_lb
  have hb : (103768467013:ℝ)/65470613321 < (158496250072115618145373894394781650875981440473979:ℝ)/100000000000000000000000000000000000000000000000000 := by
    rw [div_lt_div_iff₀ (by norm_num) (by norm_num)]; norm_num
  linarith

/-- Convergent 23 = 217976794617/137528045312 lies above δ (via `D_HI`). -/
theorem delta_lt_conv_23 : Real.log 3/Real.log 2 < (217976794617:ℝ)/137528045312 := by
  have h := Collatz.delta_ub
  have hb : (158496250072115618145373894394781650875981441064591:ℝ)/100000000000000000000000000000000000000000000000000 < (217976794617:ℝ)/137528045312 := by
    rw [div_lt_div_iff₀ (by norm_num) (by norm_num)]; norm_num
  linarith

/-- Convergent 24 = 1193652440098/753110839881 lies below δ (via `D_LO`). -/
theorem conv_lt_delta_24 : (1193652440098:ℝ)/753110839881 < Real.log 3/Real.log 2 := by
  have h := Collatz.delta_lb
  have hb : (1193652440098:ℝ)/753110839881 < (158496250072115618145373894394781650875981440473979:ℝ)/100000000000000000000000000000000000000000000000000 := by
    rw [div_lt_div_iff₀ (by norm_num) (by norm_num)]; norm_num
  linarith

/-- Convergent 25 = 8573543875303/5409303924479 lies above δ (via `D_HI`). -/
theorem delta_lt_conv_25 : Real.log 3/Real.log 2 < (8573543875303:ℝ)/5409303924479 := by
  have h := Collatz.delta_ub
  have hb : (158496250072115618145373894394781650875981441064591:ℝ)/100000000000000000000000000000000000000000000000000 < (8573543875303:ℝ)/5409303924479 := by
    rw [div_lt_div_iff₀ (by norm_num) (by norm_num)]; norm_num
  linarith

/-- Convergent 26 = 9767196315401/6162414764360 lies below δ (via `D_LO`). -/
theorem conv_lt_delta_26 : (9767196315401:ℝ)/6162414764360 < Real.log 3/Real.log 2 := by
  have h := Collatz.delta_lb
  have hb : (9767196315401:ℝ)/6162414764360 < (158496250072115618145373894394781650875981440473979:ℝ)/100000000000000000000000000000000000000000000000000 := by
    rw [div_lt_div_iff₀ (by norm_num) (by norm_num)]; norm_num
  linarith

/-- Convergent 27 = 18340740190704/11571718688839 lies above δ (via `D_HI`). -/
theorem delta_lt_conv_27 : Real.log 3/Real.log 2 < (18340740190704:ℝ)/11571718688839 := by
  have h := Collatz.delta_ub
  have hb : (158496250072115618145373894394781650875981441064591:ℝ)/100000000000000000000000000000000000000000000000000 < (18340740190704:ℝ)/11571718688839 := by
    rw [div_lt_div_iff₀ (by norm_num) (by norm_num)]; norm_num
  linarith

/-- Convergent 28 = 83130157078217/52449289519716 lies below δ (via `D_LO`). -/
theorem conv_lt_delta_28 : (83130157078217:ℝ)/52449289519716 < Real.log 3/Real.log 2 := by
  have h := Collatz.delta_lb
  have hb : (83130157078217:ℝ)/52449289519716 < (158496250072115618145373894394781650875981440473979:ℝ)/100000000000000000000000000000000000000000000000000 := by
    rw [div_lt_div_iff₀ (by norm_num) (by norm_num)]; norm_num
  linarith

/-- Convergent 29 = 683381996816440/431166034846567 lies above δ (via `D_HI`). -/
theorem delta_lt_conv_29 : Real.log 3/Real.log 2 < (683381996816440:ℝ)/431166034846567 := by
  have h := Collatz.delta_ub
  have hb : (158496250072115618145373894394781650875981441064591:ℝ)/100000000000000000000000000000000000000000000000000 < (683381996816440:ℝ)/431166034846567 := by
    rw [div_lt_div_iff₀ (by norm_num) (by norm_num)]; norm_num
  linarith

/-- Convergent 30 = 766512153894657/483615324366283 lies below δ (via `D_LO`). -/
theorem conv_lt_delta_30 : (766512153894657:ℝ)/483615324366283 < Real.log 3/Real.log 2 := by
  have h := Collatz.delta_lb
  have hb : (766512153894657:ℝ)/483615324366283 < (158496250072115618145373894394781650875981440473979:ℝ)/100000000000000000000000000000000000000000000000000 := by
    rw [div_lt_div_iff₀ (by norm_num) (by norm_num)]; norm_num
  linarith

/-- Convergent 31 = 9115015689657667/5750934602875680 lies above δ (via `D_HI`). -/
theorem delta_lt_conv_31 : Real.log 3/Real.log 2 < (9115015689657667:ℝ)/5750934602875680 := by
  have h := Collatz.delta_ub
  have hb : (158496250072115618145373894394781650875981441064591:ℝ)/100000000000000000000000000000000000000000000000000 < (9115015689657667:ℝ)/5750934602875680 := by
    rw [div_lt_div_iff₀ (by norm_num) (by norm_num)]; norm_num
  linarith

/-- Convergent 32 = 9881527843552324/6234549927241963 lies below δ (via `D_LO`). -/
theorem conv_lt_delta_32 : (9881527843552324:ℝ)/6234549927241963 < Real.log 3/Real.log 2 := by
  have h := Collatz.delta_lb
  have hb : (9881527843552324:ℝ)/6234549927241963 < (158496250072115618145373894394781650875981440473979:ℝ)/100000000000000000000000000000000000000000000000000 := by
    rw [div_lt_div_iff₀ (by norm_num) (by norm_num)]; norm_num
  linarith

/-- Convergent 33 = 206745572560704147/130441933147714940 lies above δ (via `D_HI`). -/
theorem delta_lt_conv_33 : Real.log 3/Real.log 2 < (206745572560704147:ℝ)/130441933147714940 := by
  have h := Collatz.delta_ub
  have hb : (158496250072115618145373894394781650875981441064591:ℝ)/100000000000000000000000000000000000000000000000000 < (206745572560704147:ℝ)/130441933147714940 := by
    rw [div_lt_div_iff₀ (by norm_num) (by norm_num)]; norm_num
  linarith

/-- Convergent 34 = 423372672964960618/267118416222671843 lies below δ (via `D_LO`). -/
theorem conv_lt_delta_34 : (423372672964960618:ℝ)/267118416222671843 < Real.log 3/Real.log 2 := by
  have h := Collatz.delta_lb
  have hb : (423372672964960618:ℝ)/267118416222671843 < (158496250072115618145373894394781650875981440473979:ℝ)/100000000000000000000000000000000000000000000000000 := by
    rw [div_lt_div_iff₀ (by norm_num) (by norm_num)]; norm_num
  linarith

/-- Convergent 35 = 630118245525664765/397560349370386783 lies above δ (via `D_HI`). -/
theorem delta_lt_conv_35 : Real.log 3/Real.log 2 < (630118245525664765:ℝ)/397560349370386783 := by
  have h := Collatz.delta_ub
  have hb : (158496250072115618145373894394781650875981441064591:ℝ)/100000000000000000000000000000000000000000000000000 < (630118245525664765:ℝ)/397560349370386783 := by
    rw [div_lt_div_iff₀ (by norm_num) (by norm_num)]; norm_num
  linarith

/-- Convergent 36 = 6724555128221608268/4242721909926539673 lies below δ (via `D_LO`). -/
theorem conv_lt_delta_36 : (6724555128221608268:ℝ)/4242721909926539673 < Real.log 3/Real.log 2 := by
  have h := Collatz.delta_lb
  have hb : (6724555128221608268:ℝ)/4242721909926539673 < (158496250072115618145373894394781650875981440473979:ℝ)/100000000000000000000000000000000000000000000000000 := by
    rw [div_lt_div_iff₀ (by norm_num) (by norm_num)]; norm_num
  linarith

/-- Convergent 37 = 7354673373747273033/4640282259296926456 lies above δ (via `D_HI`). -/
theorem delta_lt_conv_37 : Real.log 3/Real.log 2 < (7354673373747273033:ℝ)/4640282259296926456 := by
  have h := Collatz.delta_ub
  have hb : (158496250072115618145373894394781650875981441064591:ℝ)/100000000000000000000000000000000000000000000000000 < (7354673373747273033:ℝ)/4640282259296926456 := by
    rw [div_lt_div_iff₀ (by norm_num) (by norm_num)]; norm_num
  linarith


/-! ### Concrete top-bracket instantiation of the K-lower-bound. -/

/-- **Top-bracket denominator bound.**  Any rational `N/K` (`K > 0`) lying
strictly between `convergent 36 = 6724555128221608268/4242721909926539673`
and `convergent 37 = 7354673373747273033/4640282259296926456` (which bracket
`δ`) has `K ≥ q₃₆ + q₃₇ = 8 883 004 169 223 466 129 ≈ 8.88·10¹⁸`.

Instantiates `den_ge_of_between` at the determinant `det_conv_36`. -/
theorem K_lower_top_bracket {N K : ℤ}
    (hlow : (6724555128221608268 : ℤ) * K < N * 4242721909926539673)
    (hhigh : N * 4640282259296926456 < 7354673373747273033 * K) :
    (8883004169223466129 : ℤ) ≤ K := by
  have h := den_ge_of_between (p := 6724555128221608268) (q := 4242721909926539673)
    (p' := 7354673373747273033) (q' := 4640282259296926456) (N := N) (K := K)
    (by norm_num) (by norm_num) det_conv_36 hlow hhigh
  omega

end Collatz

#print axioms Collatz.den_ge_of_between
#print axioms Collatz.legendre_forcing
#print axioms Collatz.delta_convergents_0_5
#print axioms Collatz.det_conv_36
#print axioms Collatz.conv_lt_delta_36
#print axioms Collatz.delta_lt_conv_37
#print axioms Collatz.K_lower_top_bracket

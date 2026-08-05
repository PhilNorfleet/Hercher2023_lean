import Mathlib
import Collatz.CFBestApprox
import Collatz.DeltaConvergents

/-!
# Convergent-quality LOWER bound and CF-depth data for `δ = log₂ 3`

This file supplies the two enablers for a finite "Legendre contradiction":

* `CFBestApprox.abs_sub_convs_gt` — the **convergent-quality LOWER bound**.  For any real
  (more generally any element of a suitable field) whose regular continued fraction has not
  terminated by index `n`, the `n`-th convergent satisfies
  `|v − pₙ/qₙ| > 1/(qₙ·(qₙ + qₙ₊₁))`.
  This is the companion of Mathlib's `GenContFract.abs_sub_convs_le` (the UPPER bound).
  Derived from the exact residual `v − convs n = t·(−1)ⁿ/(Bₙ·(t·Bₙ₊₁ + Bₙ))` with complete
  quotient `t = ζₙ₊₁ > 1` (`val_eq_linFrac_compQuot` + `conts_det_succ`).

The bound is stated in terms of the continuant denominators `(of v).dens`, which are the
reduced denominators `qₙ` of the convergents (the continuants are coprime, by the determinant
identity).
-/

namespace CFBestApprox

open GenContFract
open GenContFract (of)

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [FloorRing K]

/-- **Convergent-quality LOWER bound (general).**  If the regular continued fraction of `v`
has not terminated by index `n` — i.e. `IntFractPair.stream v (n+1) = some ifp` with
`ifp.fr ≠ 0` — then

`1/(Bₙ·(Bₙ + Bₙ₊₁)) < |v − Aₙ/Bₙ|`,

where `Aⱼ = (of v).nums j`, `Bⱼ = (of v).dens j` are the continuants.  This is the LOWER
companion of `GenContFract.abs_sub_convs_le`; combined they pin the convergent error to the
window `(1/(Bₙ(Bₙ+Bₙ₊₁)), 1/(Bₙ Bₙ₊₁))`.

Proof: with `t = ifp.fr⁻¹` the `(n+2)`-nd complete quotient (`t > 1`, since `ifp.fr ∈ (0,1)`),
`val_eq_linFrac_compQuot` gives `v = (t·Aₙ₊₁ + Aₙ)/(t·Bₙ₊₁ + Bₙ)`, and `conts_det_succ` gives
`Aₙ₊₁·Bₙ − Aₙ·Bₙ₊₁ = (−1)ⁿ`.  Hence `v − Aₙ/Bₙ = t·(−1)ⁿ/((t·Bₙ₊₁ + Bₙ)·Bₙ)`, so
`|v − Aₙ/Bₙ| = t/((t·Bₙ₊₁ + Bₙ)·Bₙ)`; since `t > 1` this exceeds `1/(Bₙ(Bₙ+Bₙ₊₁))`. -/
theorem abs_sub_convs_gt (v : K) {n : ℕ} {ifp : IntFractPair K}
    (hs : IntFractPair.stream v (n + 1) = some ifp) (hfr : ifp.fr ≠ 0) :
    1 / ((of v).dens n * ((of v).dens n + (of v).dens (n + 1)))
      < |v - (of v).convs n| := by
  set t := ifp.fr⁻¹ with ht
  have hB0 : 0 < (of v).dens n := dens_pos v n
  have hB1 : 0 < (of v).dens (n + 1) := dens_pos v (n + 1)
  have ht1 : 1 < t := by
    obtain ⟨h0, h1⟩ := IntFractPair.nth_stream_fr_nonneg_lt_one hs
    have hpos : 0 < ifp.fr := lt_of_le_of_ne h0 (Ne.symm hfr)
    rw [ht]; exact (one_lt_inv₀ hpos).mpr h1
  have ht0 : 0 < t := lt_trans one_pos ht1
  have hval := val_eq_linFrac_compQuot v hs hfr
  have hdet := conts_det_succ v hs
  rw [← ht] at hval
  set A1 := (of v).nums (n + 1) with hA1
  set A0 := (of v).nums n with hA0
  set B1 := (of v).dens (n + 1) with hB1def
  set B0 := (of v).dens n with hB0def
  have hD : 0 < t * B1 + B0 := by positivity
  -- exact residual identity `v − convs n = t·(−1)ⁿ/((t·B1 + B0)·B0)`
  have hnum : (t * A1 + A0) * B0 - (t * B1 + B0) * A0 = t * (-1) ^ n := by
    linear_combination t * hdet
  have hres : v - (of v).convs n = t * (-1) ^ n / ((t * B1 + B0) * B0) := by
    rw [conv_eq_num_div_den, ← hA0, ← hB0def, hval,
      div_sub_div _ _ (ne_of_gt hD) (ne_of_gt hB0), hnum]
  -- take absolute values
  have hsgn : |((-1 : K)) ^ n| = 1 := by rw [abs_pow, abs_neg, abs_one, one_pow]
  have habs : |v - (of v).convs n| = t / ((t * B1 + B0) * B0) := by
    rw [hres, abs_div, abs_mul, abs_of_pos ht0, hsgn, mul_one,
      abs_of_pos (show (0 : K) < (t * B1 + B0) * B0 by positivity)]
  rw [habs, div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith [sub_pos.mpr ht1, mul_pos hB0 hB0, mul_pos hB0 hB1, ht0]

end CFBestApprox

/-! ## δ-specialisation: `δ = log₂ 3` is irrational, so the bound holds for every `n`. -/

namespace Collatz

open GenContFract
open GenContFract (of)

/-- **`δ = log 3 / log 2` is irrational.**  If `δ = q` (rational) then `q.num·log 2 =
q.den·log 3`, so `log(2^a) = log(3^b)` with `a = q.num`, `b = q.den ≥ 1`; injectivity of
`log` on the positives gives `2^a = 3^b`, impossible by parity (`2^a` even, `3^b` odd). -/
theorem irrational_delta : Irrational (Real.log 3 / Real.log 2) := by
  have hlog2 : (0:ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hlog3 : (0:ℝ) < Real.log 3 := Real.log_pos (by norm_num)
  rintro ⟨q, hq⟩
  -- hq : (↑q : ℝ) = log 3 / log 2
  have hpos : 0 < q := by
    have : (0:ℝ) < (q:ℝ) := by rw [hq]; positivity
    exact_mod_cast this
  have hnum_pos : 0 < q.num := Rat.num_pos.mpr hpos
  have hden_pos : 0 < q.den := q.pos
  -- key real equation `q.num · log 2 = q.den · log 3`
  have hkey : (q.num : ℝ) * Real.log 2 = (q.den : ℝ) * Real.log 3 := by
    have h1 : (q : ℝ) * Real.log 2 = Real.log 3 := by
      rw [hq]; field_simp
    rw [Rat.cast_def] at h1
    field_simp at h1
    linarith [h1]
  set a := q.num.toNat with ha
  have hacast : (a : ℝ) = (q.num : ℝ) := by
    rw [ha]; exact_mod_cast Int.toNat_of_nonneg hnum_pos.le
  have hlogeq : Real.log ((2:ℝ) ^ a) = Real.log ((3:ℝ) ^ q.den) := by
    rw [Real.log_pow, Real.log_pow, hacast]; linarith [hkey]
  have hpoweq : (2:ℝ) ^ a = (3:ℝ) ^ q.den :=
    Real.log_injOn_pos (Set.mem_Ioi.mpr (by positivity)) (Set.mem_Ioi.mpr (by positivity)) hlogeq
  have hnat : (2:ℕ) ^ a = 3 ^ q.den := by exact_mod_cast hpoweq
  have ha1 : a ≠ 0 := by rw [ha]; omega
  have heven : Even ((2:ℕ) ^ a) := (Nat.even_pow).mpr ⟨even_two, ha1⟩
  rw [hnat] at heven
  have hodd : ¬ Even ((3:ℕ) ^ q.den) := by
    rw [Nat.even_pow]; rintro ⟨h, -⟩; norm_num at h
  exact hodd heven

/-- The regular continued fraction of `δ` never terminates (as `δ` is irrational). -/
theorem delta_not_terminates : ¬ (of (Real.log 3 / Real.log 2)).Terminates := by
  rw [GenContFract.terminates_iff_rat]
  rintro ⟨q, hq⟩
  exact irrational_delta ⟨q, hq.symm⟩

/-- The `IntFractPair` stream of `δ` reaches every index with a non-zero fractional part —
the hypothesis of `abs_sub_convs_gt`, discharged unconditionally by irrationality. -/
theorem delta_stream_some (n : ℕ) :
    ∃ ifp, IntFractPair.stream (Real.log 3 / Real.log 2) (n + 1) = some ifp ∧ ifp.fr ≠ 0 := by
  set δ := Real.log 3 / Real.log 2 with hδ
  have hnt : ∀ m, ¬ (of δ).TerminatedAt m := fun m hm => delta_not_terminates ⟨m, hm⟩
  have h1 : IntFractPair.stream δ (n + 1) ≠ none := fun h =>
    hnt n (of_terminatedAt_n_iff_succ_nth_intFractPair_stream_eq_none.mpr h)
  obtain ⟨ifp, hifp⟩ := Option.ne_none_iff_exists'.mp h1
  refine ⟨ifp, hifp, fun hfr => ?_⟩
  have h2 : IntFractPair.stream δ (n + 2) = none :=
    IntFractPair.stream_eq_none_of_fr_eq_zero hifp hfr
  exact hnt (n + 1) (of_terminatedAt_n_iff_succ_nth_intFractPair_stream_eq_none.mpr h2)

/-- **Convergent-quality LOWER bound for `δ = log₂ 3` (unconditional).**  For every `n`,
`1/(qₙ·(qₙ + qₙ₊₁)) < |δ − pₙ/qₙ|`, where `pₙ/qₙ = (of δ).convs n` is the `n`-th convergent and
`qₙ = (of δ).dens n`.  This is `CFBestApprox.abs_sub_convs_gt` with its stream hypothesis
discharged by `delta_stream_some` (irrationality of `δ`). -/
theorem delta_quality_lower (n : ℕ) :
    1 / ((of (Real.log 3 / Real.log 2)).dens n *
        ((of (Real.log 3 / Real.log 2)).dens n + (of (Real.log 3 / Real.log 2)).dens (n + 1)))
      < |Real.log 3 / Real.log 2 - (of (Real.log 3 / Real.log 2)).convs n| := by
  obtain ⟨ifp, hs, hfr⟩ := delta_stream_some n
  exact CFBestApprox.abs_sub_convs_gt _ hs hfr

/-- Same bound phrased with `Real.convergent` (the rational-valued convergent) in place of
`(of δ).convs n`, via `Real.convs_eq_convergent`.  This is the form Legendre-forcing produces. -/
theorem delta_quality_lower_convergent (n : ℕ) :
    1 / ((of (Real.log 3 / Real.log 2)).dens n *
        ((of (Real.log 3 / Real.log 2)).dens n + (of (Real.log 3 / Real.log 2)).dens (n + 1)))
      < |Real.log 3 / Real.log 2 - ((Real.log 3 / Real.log 2).convergent n : ℝ)| := by
  rw [← Real.convs_eq_convergent]
  exact delta_quality_lower n

/-! ## TASK 1 — CF-depth data: ledger extension past `5·10¹⁸` and denominator monotonicity. -/

/-- **Denominator monotonicity for `δ`.**  The continuant denominators `qₙ = (of δ).dens n`
are non-decreasing.  Repackaging of `CFBestApprox.dens_monotone`; this is the monotonicity the
Legendre closing argument uses to pin the convergent index from the size of `K`. -/
theorem delta_dens_monotone : Monotone (of (Real.log 3 / Real.log 2)).dens :=
  CFBestApprox.dens_monotone _

/-- Determinant relation between convergents 37 and 38 (`(−1)³⁷ = −1`). -/
theorem det_conv_37 :
    (36143248623210700400 : ℤ) * 4640282259296926456
      - 7354673373747273033 * 22803850947114245497 = -1 := by norm_num

/-- Convergent 38 = 36143248623210700400/22803850947114245497 lies below δ (via `D_LO`). -/
theorem conv_lt_delta_38 :
    (36143248623210700400 : ℝ) / 22803850947114245497 < Real.log 3 / Real.log 2 := by
  have h := Collatz.delta_lb
  have hb : (36143248623210700400 : ℝ) / 22803850947114245497 <
      (158496250072115618145373894394781650875981440473979 : ℝ) /
        100000000000000000000000000000000000000000000000000 := by
    rw [div_lt_div_iff₀ (by norm_num) (by norm_num)]; norm_num
  linarith

/-- Convergent 39 = 43497921996957973433/27444133206411171953 lies above δ (via `D_HI`). -/
theorem delta_lt_conv_39 :
    Real.log 3 / Real.log 2 < (43497921996957973433 : ℝ) / 27444133206411171953 := by
  have h := Collatz.delta_ub
  have hb : (158496250072115618145373894394781650875981441064591 : ℝ) /
        100000000000000000000000000000000000000000000000000 <
      (43497921996957973433 : ℝ) / 27444133206411171953 := by
    rw [div_lt_div_iff₀ (by norm_num) (by norm_num)]; norm_num
  linarith

/-- **Next top-bracket denominator bound.**  Any rational `N/K` (`K > 0`) lying strictly between
`convergent 38 = 36143248623210700400/22803850947114245497` (below `δ`) and
`convergent 37 = 7354673373747273033/4640282259296926456` (above `δ`) has
`K ≥ q₃₈ + q₃₇ = 27 444 133 206 411 171 953 ≈ 2.74·10¹⁹ > 5·10¹⁸`.

Instantiates `den_ge_of_between` at the determinant `p₃₇·q₃₈ − p₃₈·q₃₇ = 1` (i.e. `−det_conv_37`).
This is the denominator lower bound at the first index whose convergent denominator exceeds
`5·10¹⁸`. -/
theorem K_lower_bracket_38_37 {N K : ℤ}
    (hlow : (36143248623210700400 : ℤ) * K < N * 22803850947114245497)
    (hhigh : N * 4640282259296926456 < 7354673373747273033 * K) :
    (27444133206411171953 : ℤ) ≤ K := by
  have h := den_ge_of_between (p := 36143248623210700400) (q := 22803850947114245497)
    (p' := 7354673373747273033) (q' := 4640282259296926456) (N := N) (K := K)
    (by norm_num) (by norm_num) (by norm_num) hlow hhigh
  omega

end Collatz

#print axioms CFBestApprox.abs_sub_convs_gt
#print axioms Collatz.irrational_delta
#print axioms Collatz.delta_quality_lower
#print axioms Collatz.delta_quality_lower_convergent
#print axioms Collatz.delta_dens_monotone
#print axioms Collatz.det_conv_37
#print axioms Collatz.conv_lt_delta_38
#print axioms Collatz.delta_lt_conv_39
#print axioms Collatz.K_lower_bracket_38_37

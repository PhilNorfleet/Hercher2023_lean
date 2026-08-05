import Mathlib
import Collatz.CFBestApprox
import Collatz.DeltaConvergents
import Collatz.DeltaCFDepth
import Collatz.CFDepth36

/-!
# The abstract Legendre-contradiction closing lemma (TASK 2)

This file assembles the final "Legendre contradiction" that closes the rigorous
no-`m`-cycle argument for `δ = log₂ 3 = Real.log 3 / Real.log 2`.

The engine is Legendre forcing (`Collatz.legendre_forcing`): a rational `N/K` that
approximates `δ` to within `1/(2K²)` must equal a convergent `δ.convergent n`.
Combined with the convergent-quality LOWER bound
(`Collatz.delta_quality_lower_convergent`) and denominator monotonicity
(`Collatz.delta_dens_monotone`), a `K` small enough that `q₃₆ > K` traps the
convergent index at `n ≤ 35`, and then `q_n + q_{n+1} ≤ q₃₅ + q₃₆ < 1/Ccap`
contradicts the lower bound `q_n + q_{n+1} > 1/Ccap`.

The one nontrivial bridge is `delta_dens_le_of_convergent`:
`δ.convergent n = N/K ⇒ (of δ).dens n ≤ K`, i.e. the continuant denominator `qₙ`
(the reduced denominator of the convergent) divides `K`.  We prove it from
integrality + coprimality of the continuants of `of δ`.
-/

namespace Collatz

open GenContFract
open GenContFract (of)

/-! ### Integrality and coprimality of the continuants of `of δ`. -/

/-- Every partial denominator of `of δ` is a (cast of an) integer.  `of δ` never
terminates (irrationality), so `partDens.get? n` is always `some` of an integer
partial quotient. -/
theorem delta_partDen_int (n : ℕ) :
    ∃ z : ℤ, (of (Real.log 3 / Real.log 2)).partDens.get? n = some (z : ℝ) := by
  set δ := Real.log 3 / Real.log 2 with hδ
  have hnt : ¬ (of δ).TerminatedAt n := fun hm => delta_not_terminates ⟨n, hm⟩
  have hne : (of δ).partDens.get? n ≠ none :=
    fun h => hnt (terminatedAt_iff_partDen_none.mpr h)
  obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.mp hne
  obtain ⟨gp, hs, hb⟩ := exists_s_b_of_partDen hc
  obtain ⟨_, z, hz⟩ := of_partNum_eq_one_and_exists_int_partDen_eq hs
  exact ⟨z, by rw [hc, ← hb, hz]⟩

/-- The continuant numerator and denominator of `of δ` at each index are casts of
integers, with positive denominator.  Proved by two-step strong induction using the
continuant recurrences `nums_succ_succ_eq`/`dens_succ_succ_eq` (all partial
denominators are integers by `delta_partDen_int`; positivity from `dens_pos`). -/
theorem delta_conts_int (n : ℕ) :
    ∃ a b : ℤ, (of (Real.log 3 / Real.log 2)).nums n = (a : ℝ) ∧
      (of (Real.log 3 / Real.log 2)).dens n = (b : ℝ) ∧ 0 < b := by
  set δ := Real.log 3 / Real.log 2 with hδ
  induction n using Nat.strong_induction_on with
  | _ n IH =>
    match n with
    | 0 =>
      refine ⟨⌊δ⌋, 1, ?_, ?_, one_pos⟩
      · rw [zeroth_num_eq_h, of_h_eq_floor]
      · rw [zeroth_den_eq_one]; norm_num
    | 1 =>
      obtain ⟨z, hz⟩ := delta_partDen_int 0
      obtain ⟨gp, hs, hb⟩ := exists_s_b_of_partDen hz
      obtain ⟨ha, _⟩ := of_partNum_eq_one_and_exists_int_partDen_eq hs
      have hden1 : (of δ).dens 1 = (z : ℝ) := by rw [first_den_eq hs, hb]
      refine ⟨z * ⌊δ⌋ + 1, z, ?_, hden1, ?_⟩
      · rw [first_num_eq hs, ha, hb, of_h_eq_floor]; push_cast; ring
      · have hp := CFBestApprox.dens_pos δ 1
        rw [hden1] at hp; exact_mod_cast hp
    | (m + 2) =>
      obtain ⟨z, hz⟩ := delta_partDen_int (m + 1)
      obtain ⟨a0, b0, hna0, hda0, _⟩ := IH m (by omega)
      obtain ⟨a1, b1, hna1, hda1, _⟩ := IH (m + 1) (by omega)
      have hden2 : (of δ).dens (m + 2) = ((z * b1 + b0 : ℤ) : ℝ) := by
        rw [CFBestApprox.dens_succ_succ_eq δ hz, hda1, hda0]; push_cast; ring
      refine ⟨z * a1 + a0, z * b1 + b0, ?_, hden2, ?_⟩
      · rw [CFBestApprox.nums_succ_succ_eq δ hz, hna1, hna0]; push_cast; ring
      · have hp := CFBestApprox.dens_pos δ (m + 2)
        rw [hden2] at hp; exact_mod_cast hp

/-- **The denominator bridge.**  If the `n`-th convergent of `δ` equals `N/K`
(`K > 0`), then the continuant denominator `(of δ).dens n = qₙ` is `≤ K`.  Since `qₙ`
is the *reduced* denominator of the convergent, it divides `K`.

Proof: write the continuants as integers `nums n = a`, `dens n = b` (`delta_conts_int`),
coprime by the determinant identity; the value equation `a/b = N/K` gives `a·K = N·b`,
so `b ∣ a·K`, hence `b ∣ K`, hence `b ≤ K`. -/
theorem delta_dens_le_of_convergent {n N K : ℕ} (hK : 0 < K)
    (hconv : (Real.log 3 / Real.log 2).convergent n = (N : ℚ) / (K : ℚ)) :
    (of (Real.log 3 / Real.log 2)).dens n ≤ (K : ℝ) := by
  set δ := Real.log 3 / Real.log 2 with hδ
  obtain ⟨a, b, hna, hdb, hbpos⟩ := delta_conts_int n
  obtain ⟨a1, b1, hna1, hdb1, _⟩ := delta_conts_int (n + 1)
  -- determinant identity → integer determinant `a·b1 - b·a1 = ±1`
  have hnt : ¬ (of δ).TerminatedAt n := fun hm => delta_not_terminates ⟨n, hm⟩
  have hdet : (of δ).nums n * (of δ).dens (n + 1) - (of δ).dens n * (of δ).nums (n + 1)
      = (-1) ^ (n + 1) := (SimpContFract.of δ).determinant hnt
  have hdetZ : a * b1 - b * a1 = (-1 : ℤ) ^ (n + 1) := by
    have hcast : ((a * b1 - b * a1 : ℤ) : ℝ) = ((-1 : ℤ) ^ (n + 1) : ℝ) := by
      push_cast
      rw [hna, hdb, hna1, hdb1] at hdet
      linarith [hdet]
    exact_mod_cast hcast
  -- coprimality of `b` and `a`
  have hcop : IsCoprime b a := by
    set ε : ℤ := (-1) ^ (n + 1) with hε
    have hεsq : ε * ε = 1 := by
      rw [hε, ← pow_add]; exact Even.neg_one_pow ⟨n + 1, by ring⟩
    exact ⟨ε * (-a1), ε * b1, by
      have : ε * (a * b1 - b * a1) = ε * ε := by rw [hdetZ]
      nlinarith [this, hεsq]⟩
  -- value equation `a/b = N/K`
  have hconvs : (of δ).convs n = (N : ℝ) / (K : ℝ) := by
    rw [Real.convs_eq_convergent, hconv]; push_cast; ring
  have hab : (a : ℝ) / (b : ℝ) = (N : ℝ) / (K : ℝ) := by
    rw [← hconvs, conv_eq_num_div_den, hna, hdb]
  have hbR : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hbpos
  have hKR : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  have hcross : (a : ℝ) * (K : ℝ) = (N : ℝ) * (b : ℝ) :=
    (div_eq_div_iff hbR.ne' hKR.ne').1 hab
  have hcrossZ : a * (K : ℤ) = (N : ℤ) * b := by exact_mod_cast hcross
  -- `b ∣ a·K` hence (coprime) `b ∣ K`
  have hdvd1 : b ∣ a * (K : ℤ) := ⟨N, by rw [hcrossZ]; ring⟩
  have hdvd2 : b ∣ (K : ℤ) := hcop.dvd_of_dvd_mul_left hdvd1
  have hble : b ≤ (K : ℤ) := Int.le_of_dvd (by exact_mod_cast hK) hdvd2
  rw [hdb]; exact_mod_cast hble

/-! ### The closing lemma. -/

/-- **The Legendre contradiction (TASK 2).**  With `δ = log₂ 3`, suppose a natural
ratio `N/K` (`K > 0`) satisfies the Corollary-17 sandwich `δ < N/K` and
`|δ − N/K| < Ccap/K` with `K ≤ Ubound`, where the concrete rational constants obey
`2·Ccap·Ubound < 1` (so `K < 1/(2Ccap)`, enabling Legendre), `Ubound < q₃₆`, and
`q₃₅ + q₃₆ < 1/Ccap`.  Then `False`.

Argument: Legendre forcing makes `N/K = δ.convergent n`; the quality lower bound plus
`(of δ).dens n ≤ K` gives `qₙ + qₙ₊₁ > 1/Ccap`; monotonicity + `qₙ ≤ K ≤ Ubound < q₃₆`
forces `n ≤ 35`, whence `qₙ + qₙ₊₁ ≤ q₃₅ + q₃₆ < 1/Ccap` — a contradiction.

The two extra hypotheses beyond the task template (`0 < Ccap`, `2·Ccap·Ubound < 1`)
make explicit the Legendre-premise requirement `K < 1/(2Ccap)`; both hold for the
concrete constants (`Ccap ≈ 8.73·10⁻²⁰`, `Ubound ≈ 3.06·10¹⁸`, `1/(2Ccap) ≈ 5.73·10¹⁸`). -/
theorem legendre_contradiction {N K : ℕ} (Ccap Ubound : ℝ) (hK : 0 < K)
    (hCcap : 0 < Ccap)
    (hgt : Real.log 3 / Real.log 2 < (N : ℝ) / K)
    (hclose : |Real.log 3 / Real.log 2 - (N : ℝ) / K| < Ccap / K)
    (hupper : (K : ℝ) ≤ Ubound)
    (hUcap : 2 * Ccap * Ubound < 1)
    (hUb_lt_q36 : Ubound < 4242721909926539673)
    (hsum_lt : (397560349370386783 + 4242721909926539673 : ℝ) < 1 / Ccap)
    (hd35 : (of (Real.log 3 / Real.log 2)).dens 35 = 397560349370386783)
    (hd36 : (of (Real.log 3 / Real.log 2)).dens 36 = 4242721909926539673) :
    False := by
  set δ := Real.log 3 / Real.log 2 with hδ
  have hKR : (0 : ℝ) < K := by exact_mod_cast hK
  -- Step A: the Legendre premise `|δ − N/K| < 1/(2K²)`
  have hlegprem : |δ - (N : ℝ) / K| < 1 / (2 * (K : ℝ) ^ 2) := by
    have hCK : 2 * Ccap * (K : ℝ) < 1 := by nlinarith [hupper, hUcap, hCcap, hKR]
    have h1 : Ccap / K < 1 / (2 * (K : ℝ) ^ 2) := by
      rw [div_lt_div_iff₀ hKR (by positivity)]
      nlinarith [hCK, hKR]
    exact lt_trans hclose h1
  -- Step B: Legendre forcing
  obtain ⟨n, hn⟩ := Collatz.legendre_forcing hK (by rw [hδ] at hlegprem; exact hlegprem)
  -- hn : (N:ℚ)/K = δ.convergent n
  -- Step C: quality lower bound rewritten with N/K
  have hq := delta_quality_lower_convergent n
  rw [← hδ] at hq
  have hcast : ((δ.convergent n : ℚ) : ℝ) = (N : ℝ) / K := by rw [← hn]; push_cast; ring
  rw [hcast] at hq
  -- combine with `hclose`
  set d0 := (of δ).dens n with hd0def
  set d1 := (of δ).dens (n + 1) with hd1def
  have hd0 : (0 : ℝ) < d0 := CFBestApprox.dens_pos δ n
  have hd1 : (0 : ℝ) < d1 := CFBestApprox.dens_pos δ (n + 1)
  have hI : 1 / (d0 * (d0 + d1)) < Ccap / K := lt_trans hq hclose
  -- Step D: `dens n ≤ K`
  have hdensK : d0 ≤ (K : ℝ) := by
    rw [hd0def]; exact delta_dens_le_of_convergent hK hn.symm
  -- Step E: `1/Ccap < d0 + d1`
  have hI' : (K : ℝ) < Ccap * (d0 * (d0 + d1)) := by
    rw [div_lt_div_iff₀ (by positivity) hKR] at hI; linarith [hI]
  have hfinal : 1 / Ccap < d0 + d1 := by
    rw [div_lt_iff₀ hCcap]
    nlinarith [hI', hdensK, hd0, hd1, hCcap, mul_pos hd0 (add_pos hd0 hd1)]
  -- Step F: `n ≤ 35` from `d0 = dens n ≤ K ≤ Ubound < q₃₆`
  have hmono := delta_dens_monotone
  rw [← hδ] at hmono
  have hn35 : n ≤ 35 := by
    by_contra hcon
    push_neg at hcon
    have h36 : (of δ).dens 36 ≤ (of δ).dens n := hmono (by omega)
    rw [hd36, ← hd0def] at h36
    linarith [hdensK, hupper, hUb_lt_q36, h36]
  -- Step G: `d0 ≤ q₃₅`, `d1 ≤ q₃₆`, contradiction
  have hd0le : d0 ≤ (397560349370386783 : ℝ) := by
    have := hmono (show n ≤ 35 by omega); rw [hd35, ← hd0def] at this; exact this
  have hd1le : d1 ≤ (4242721909926539673 : ℝ) := by
    have := hmono (show n + 1 ≤ 36 by omega); rw [hd36, ← hd1def] at this; exact this
  have : 1 / Ccap < (397560349370386783 + 4242721909926539673 : ℝ) := by
    linarith [hfinal, hd0le, hd1le]
  linarith [this, hsum_lt]

/-- **The Legendre contradiction with the CF-depth data discharged.**  Identical to
`legendre_contradiction` but with the two continuant-denominator facts `q₃₅`, `q₃₆`
supplied from the certified depth-36 tower (`Collatz.CFDepth36.dens35`/`dens36`), so the
only remaining hypotheses are the Corollary-17 sandwich and the concrete constant bounds. -/
theorem legendre_contradiction' {N K : ℕ} (Ccap Ubound : ℝ) (hK : 0 < K)
    (hCcap : 0 < Ccap)
    (hgt : Real.log 3 / Real.log 2 < (N : ℝ) / K)
    (hclose : |Real.log 3 / Real.log 2 - (N : ℝ) / K| < Ccap / K)
    (hupper : (K : ℝ) ≤ Ubound)
    (hUcap : 2 * Ccap * Ubound < 1)
    (hUb_lt_q36 : Ubound < 4242721909926539673)
    (hsum_lt : (397560349370386783 + 4242721909926539673 : ℝ) < 1 / Ccap) :
    False :=
  legendre_contradiction Ccap Ubound hK hCcap hgt hclose hupper hUcap hUb_lt_q36 hsum_lt
    Collatz.CFDepth36.dens35 Collatz.CFDepth36.dens36

end Collatz

#print axioms Collatz.delta_conts_int
#print axioms Collatz.delta_dens_le_of_convergent
#print axioms Collatz.legendre_contradiction
#print axioms Collatz.legendre_contradiction'

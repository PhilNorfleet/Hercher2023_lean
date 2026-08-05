import Collatz.CFBestApprox

/-!
# The round-step best-approximation lemma (Collatz numerical bootstrap, layer G5)

This file instantiates `CFBestApprox.lemma22` at `K = ℚ` and packages it into the exact
shape the Collatz numerical bootstrap consumes per round.

## What the bootstrap needs

Each round exhibits a rational `x = (Kn + Ln)/Kn` lying strictly between two rational
endpoints `α < β` that share a continued-fraction prefix and branch at index `n+1`.
`lemma22` lower-bounds `(of x).dens (n+3)` by the denominator of the *simplest* fraction in
`(α,β)`; here we upper-bound `(of x).dens (n+3)` by `Kn` (the working denominator of the
round), turning the two into a clean numeric inequality
`(min a b + 1)·B_{k-1} + B_{k-2} ≤ Kn`
that the orchestrator can check with ordinary rational arithmetic.

## The supporting denominator bound

The convergent denominators of a rational never exceed its reduced denominator
(`dens_le_den`): the regular continued fraction of `q : ℚ` terminates
(`GenContFract.terminates_of_rat`), its final convergent equals `q` in lowest terms (the
determinant identity forces the terminal continuants to be coprime), so the final
denominator is exactly `q.den`; denominator monotonicity (`dens_monotone`) and stability
(`dens_stable_of_terminated`) then bound every earlier/later denominator by `q.den`.  Since
`x = (Kn+Ln)/Kn` has `x.den ∣ Kn`, we get `(of x).dens j ≤ x.den ≤ Kn`.

All results are over `ℚ` and use only the whitelisted axioms.
-/

open GenContFract
open GenContFract (of)

set_option autoImplicit false

namespace CFBestApprox

/-- **Continuant integrality over `ℚ`.**  For a rational `q`, every convergent numerator
`Aₙ = (of q).nums n` and denominator `Bₙ = (of q).dens n` is an integer.  Proved by strong
induction along the classical two-term recurrence `nums_succ_succ_eq`/`dens_succ_succ_eq`,
whose coefficients (the partial denominators `aₙ = ⌊·⌋`) are integers
(`of_partNum_eq_one_and_exists_int_partDen_eq`), with the terminating case handled by
`nums_stable_of_terminated`/`dens_stable_of_terminated`. -/
theorem conts_int (q : ℚ) :
    ∀ n, (∃ z : ℤ, (of q).nums n = (z : ℚ)) ∧ (∃ z : ℤ, (of q).dens n = (z : ℚ)) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n IH =>
    match n with
    | 0 =>
      refine ⟨⟨⌊q⌋, ?_⟩, ⟨1, ?_⟩⟩
      · rw [zeroth_num_eq_h, of_h_eq_floor]
      · rw [zeroth_den_eq_one]; norm_num
    | 1 =>
      by_cases h0 : (of q).partDens.get? 0 = none
      · have hα : (of q).TerminatedAt 0 := terminatedAt_iff_partDen_none.mpr h0
        obtain ⟨⟨za, ea⟩, ⟨zb, eb⟩⟩ := IH 0 (by omega)
        exact ⟨⟨za, by rw [nums_stable_of_terminated (by omega) hα]; exact ea⟩,
               ⟨zb, by rw [dens_stable_of_terminated (by omega) hα]; exact eb⟩⟩
      · obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.mp h0
        obtain ⟨gp, hs, hbb⟩ := exists_s_b_of_partDen hb
        obtain ⟨ha1, ⟨z, hz⟩⟩ := of_partNum_eq_one_and_exists_int_partDen_eq hs
        refine ⟨⟨⌊q⌋ * z + 1, ?_⟩, ⟨z, ?_⟩⟩
        · rw [first_num_eq hs, ha1, of_h_eq_floor, hz]; push_cast; ring
        · rw [first_den_eq hs, hz]
    | (m + 2) =>
      obtain ⟨⟨za0, ea0⟩, ⟨zb0, eb0⟩⟩ := IH m (by omega)
      obtain ⟨⟨za1, ea1⟩, ⟨zb1, eb1⟩⟩ := IH (m + 1) (by omega)
      by_cases h0 : (of q).partDens.get? (m + 1) = none
      · have hα : (of q).TerminatedAt (m + 1) := terminatedAt_iff_partDen_none.mpr h0
        exact ⟨⟨za1, by rw [nums_stable_of_terminated (by omega) hα]; exact ea1⟩,
               ⟨zb1, by rw [dens_stable_of_terminated (by omega) hα]; exact eb1⟩⟩
      · obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.mp h0
        obtain ⟨gp, hs, hbb⟩ := exists_s_b_of_partDen hb
        obtain ⟨ha1, ⟨z, hz⟩⟩ := of_partNum_eq_one_and_exists_int_partDen_eq hs
        have hbz : b = (z : ℚ) := hbb.symm.trans hz
        refine ⟨⟨z * za1 + za0, ?_⟩, ⟨z * zb1 + zb0, ?_⟩⟩
        · rw [nums_succ_succ_eq q hb, hbz, ea1, ea0]; push_cast; ring
        · rw [dens_succ_succ_eq q hb, hbz, eb1, eb0]; push_cast; ring

/-- **Convergent denominators are bounded by the reduced denominator.**  For every `n`,
`(of q).dens n ≤ q.den`.  The regular continued fraction of `q : ℚ` terminates at some least
index `Nmin`; there the value equals `q` and the terminal continuants `A_{Nmin}, B_{Nmin}`
are coprime (from the determinant identity one step earlier, or trivially at `Nmin = 0`), so
`B_{Nmin} = q.den`.  Monotonicity of the denominators (below `Nmin`) and their stability
(at/after `Nmin`) push every `(of q).dens n` under `q.den`. -/
theorem dens_le_den (q : ℚ) (n : ℕ) : (of q).dens n ≤ (q.den : ℚ) := by
  classical
  have hex : ∃ k, (of q).TerminatedAt k := terminates_of_rat q
  obtain ⟨Nmin, hNt, hmin⟩ :
      ∃ N, (of q).TerminatedAt N ∧ ∀ k, k < N → ¬(of q).TerminatedAt k :=
    ⟨Nat.find hex, Nat.find_spec hex, fun k hk => Nat.find_min hex hk⟩
  have hkey : (of q).dens Nmin = (q.den : ℚ) := by
    have hqval : q = (of q).convs Nmin := of_correctness_of_terminatedAt hNt
    obtain ⟨A, hA⟩ := (conts_int q Nmin).1
    obtain ⟨B, hB⟩ := (conts_int q Nmin).2
    have hBpos : (0 : ℚ) < (B : ℚ) := hB ▸ dens_pos q Nmin
    have hBpos' : (0 : ℤ) < B := by exact_mod_cast hBpos
    have hqAB : q = (A : ℚ) / (B : ℚ) := by rw [hqval, conv_eq_num_div_den, hA, hB]
    have hcop : A.natAbs.Coprime B.natAbs := by
      rcases Nmin with _ | M
      · -- integer value: `B₀ = 1`
        have : (B : ℚ) = 1 := by rw [← hB, zeroth_den_eq_one]
        have hB1 : B = 1 := by exact_mod_cast this
        simp [hB1]
      · -- branch step: coprimality from the determinant identity at index `M`
        have hMnt : ¬ (of q).TerminatedAt M := hmin M (by omega)
        have hdet : (of q).nums M * (of q).dens (M + 1) - (of q).dens M * (of q).nums (M + 1)
            = (-1) ^ (M + 1) := (SimpContFract.of q).determinant hMnt
        obtain ⟨A', hA'⟩ := (conts_int q M).1
        obtain ⟨B', hB'⟩ := (conts_int q M).2
        rw [hA', hB, hB', hA] at hdet
        have hint : A' * B - B' * A = (-1) ^ (M + 1) := by exact_mod_cast hdet
        set s : ℤ := (-1) ^ (M + 1) with hs
        have hs2 : s * s = 1 := by rw [hs, ← pow_add]; exact Even.neg_one_pow ⟨M + 1, by ring⟩
        have hcopr : IsCoprime A B :=
          ⟨-(s * B'), s * A', by linear_combination s * hint + hs2⟩
        rw [Int.isCoprime_iff_gcd_eq_one] at hcopr
        exact hcopr
    have hden := Rat.den_div_eq_of_coprime hBpos' hcop
    rw [← hqAB] at hden
    rw [hB]; exact_mod_cast hden.symm
  rcases le_total n Nmin with hle | hge
  · calc (of q).dens n ≤ (of q).dens Nmin := dens_monotone q hle
      _ = (q.den : ℚ) := hkey
  · rw [dens_stable_of_terminated hge hNt, hkey]

/-- **Denominator of the round point.**  The rational `x = (Kn + Ln)/Kn` (with `Kn > 0`) has
reduced denominator `x.den ∣ Kn`, hence `x.den ≤ Kn`. -/
theorem round_point_den_le {Kn Ln : ℕ} (hK : 0 < Kn) :
    (((Kn : ℚ) + Ln) / Kn).den ≤ Kn := by
  have hxeq : ((Kn : ℚ) + Ln) / Kn = Rat.divInt ((Kn : ℤ) + (Ln : ℤ)) (Kn : ℤ) := by
    rw [Rat.divInt_eq_div]; push_cast; ring
  have hdvd : (↑(((Kn : ℚ) + Ln) / Kn).den : ℤ) ∣ (Kn : ℤ) := by
    rw [hxeq]; exact Rat.den_dvd _ _
  have hdvdn : (((Kn : ℚ) + Ln) / Kn).den ∣ Kn := by exact_mod_cast hdvd
  exact Nat.le_of_dvd hK hdvdn

/-- **Round-step best-approximation lemma (the bootstrap core).**  Let `α < β` be rationals
sharing the continued-fraction prefix through partial-denominator index `n` (`hh`, `hpref`)
and branching at index `n+1` with partial quotients `a`, `b` (`ha`, `hb`).  Let
`x = (Kn + Ln)/Kn` with `Kn > 0` be a rational strictly inside `(α,β)` (`hlt`, `hgt`).  Then
the denominator of the simplest fraction in `(α,β)` is at most `Kn`:
`(min a b + 1)·B_{k-1} + B_{k-2} ≤ Kn`,
where `B_{k-1} = (of α).dens (n+1)`, `B_{k-2} = (of α).dens n`.

Proof: `lemma22` gives `(min a b + 1)·B_{k-1} + B_{k-2} ≤ (of x).dens (n+3)`; `dens_le_den`
gives `(of x).dens (n+3) ≤ x.den`; `round_point_den_le` gives `x.den ≤ Kn`. -/
theorem round_step {n : ℕ} {α β : ℚ} {a b : ℚ}
    (hh : (of α).h = (of β).h)
    (hpref : ∀ i < n + 1, (of α).partDens.get? i = (of β).partDens.get? i)
    (ha : (of α).partDens.get? (n + 1) = some a)
    (hb : (of β).partDens.get? (n + 1) = some b)
    {Kn Ln : ℕ} (hK : 0 < Kn)
    (hlt : α < ((Kn : ℚ) + Ln) / Kn) (hgt : ((Kn : ℚ) + Ln) / Kn < β) :
    (min a b + 1) * (of α).dens (n + 1) + (of α).dens n ≤ (Kn : ℚ) := by
  set x : ℚ := ((Kn : ℚ) + Ln) / Kn with hxdef
  have hx : x ∈ Set.Ioo α β := ⟨hlt, hgt⟩
  -- lemma22: lower bound by the convergent denominator of x at index n+3
  have h22 : (min a b + 1) * (of α).dens (n + 1) + (of α).dens n ≤ (of x).dens (n + 3) :=
    lemma22 hh hpref ha hb hx
  -- upper bound: dens (n+3) ≤ x.den ≤ Kn
  have hxden : (of x).dens (n + 3) ≤ (x.den : ℚ) := dens_le_den x (n + 3)
  have hdenKn : (x.den : ℚ) ≤ (Kn : ℚ) := by
    have : x.den ≤ Kn := by rw [hxdef]; exact round_point_den_le hK
    exact_mod_cast this
  calc (min a b + 1) * (of α).dens (n + 1) + (of α).dens n
      ≤ (of x).dens (n + 3) := h22
    _ ≤ (x.den : ℚ) := hxden
    _ ≤ (Kn : ℚ) := hdenKn

end CFBestApprox

#print axioms CFBestApprox.round_step

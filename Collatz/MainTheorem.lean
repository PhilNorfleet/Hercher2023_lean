import Collatz.Bridge
import Collatz.LegendreContradiction

/-!
# Final main theorem: no Collatz `m`-cycle for `m ≤ 82`

This file wires together the two already-proven ingredients of the rigorous
no-`m`-cycle argument for `δ = log₂ 3 = Real.log 3 / Real.log 2`:

* `CollatzHercher.cor17` — the Corollary-17 holonomy sandwich
  `δ < (K+L)/K < δ + …`, valid for any putative cycle minimum `n₁`, with the
  reciprocal-sum tail controlled by a global lower bound `X0`.

* `Collatz.legendre_contradiction'` — the abstract Legendre contradiction:
  a natural ratio `N/K` approximating `δ` too well, with `K` small, is impossible.

The two *external* facts (allowed as hypotheses) are:

* **Barina** (`hbound`): no Collatz cycle element is `≤ X0 = 704·2⁶⁰`.
* **Simons–de Weger** (`hSdW`): the odd-count `K` of a cycle of period `m`
  satisfies `K < 1.4784·m·δ^m`.

Everything else is derived.  We instantiate the abstract contradiction with the
clean constants `Ccap = 1/10¹⁹` and `Ubound = 4·10¹⁸`.
-/

open CollatzHercher

/-- **No Collatz `m`-cycle for `m ≤ 82`.**

Given the Barina lower bound `hbound` (no cycle element `≤ 704·2⁶⁰`) and the
Simons–de Weger upper bound `hSdW` on the odd-count `K`, there is no odd
`n₁ > 0` whose minimal `nextMin`-period is some `m ≤ 82` and which never reaches `1`.
Combined with the (external, allowed) hypotheses, the existence of such an
`m`-cycle is contradictory. -/
theorem no_m_cycle_le_82
    (hbound : ∀ k : ℕ, 0 < k → ¬ ReachesOne k → (704 * 2 ^ 60 : ℝ) < k)
    {n1 : ℕ} (hn1 : Odd n1) (hn1pos : 0 < n1) (hncyc : ¬ ReachesOne n1)
    (m : ℕ) (hm : 0 < m) (hmle : m ≤ 82) (hmin : Function.minimalPeriod nextMin n1 = m)
    (hKpos : 0 < ((cycleOrbit n1 (blockStart n1 m)).filter (fun x => Odd x)).card)
    (hSdW : (((cycleOrbit n1 (blockStart n1 m)).filter (fun x => Odd x)).card : ℝ)
            < 1.4784 * m * (Real.log 3 / Real.log 2) ^ m) :
    False := by
  -- Corollary 17: the holonomy sandwich for `n₁` with `X0 = 704·2⁶⁰`.
  obtain ⟨hlow, hupp⟩ :=
    CollatzHercher.cor17 (by norm_num : (0:ℝ) < 704 * 2 ^ 60) hbound hn1 hn1pos hncyc m hm hmin
  -- `CollatzHercher.δ` is definitionally `Real.log 3 / Real.log 2`; unfold it.
  rw [show CollatzHercher.δ = Real.log 3 / Real.log 2 from rfl] at hlow hupp
  -- Abbreviate the odd / even counts `K = Kn`, `L = Ln`.
  set Kn := ((cycleOrbit n1 (blockStart n1 m)).filter (fun x => Odd x)).card with hKn
  set Ln := ((cycleOrbit n1 (blockStart n1 m)).filter (fun x => ¬ Odd x)).card with hLn
  -- Positivity of `K`.
  have hKR : (0:ℝ) < (Kn : ℝ) := by exact_mod_cast hKpos
  -- (a) `hgt`: `δ < N/K` with `N = Kn + Ln : ℕ`.
  have hgt : Real.log 3 / Real.log 2 < ((Kn + Ln : ℕ) : ℝ) / (Kn : ℝ) := by
    rw [Nat.cast_add]; exact hlow
  -- (b) `hclose`: `|δ - N/K| < Ccap/K` with `Ccap = 1/10¹⁹`.
  --     The Corollary-17 tail `(97·m/54·(1/X0)) / (3·K·log2)` is `≤ Ccap/K`.
  have hRHSle :
      (97 * (m : ℝ) / 54 * (1 / (704 * 2 ^ 60))) / (3 * (Kn : ℝ) * Real.log 2)
        ≤ (1 / 10 ^ 19) / (Kn : ℝ) := by
    have hL2pos : (0:ℝ) < Real.log 2 := Real.log_pos (by norm_num)
    have hden : (0:ℝ) < 3 * (Kn : ℝ) * Real.log 2 :=
      mul_pos (mul_pos (by norm_num) hKR) hL2pos
    rw [div_le_div_iff₀ hden hKR]
    -- key (K-independent) numeric bound: `97·m/54·(1/X0) ≤ (1/10¹⁹)·3·log2`.
    have key : 97 * (m : ℝ) / 54 * (1 / (704 * 2 ^ 60))
        ≤ (1 / 10 ^ 19) * 3 * Real.log 2 := by
      have hmR : (m : ℝ) ≤ 82 := by exact_mod_cast hmle
      have h1 : 97 * (m : ℝ) / 54 * (1 / (704 * 2 ^ 60))
          ≤ 97 * 82 / 54 * (1 / (704 * 2 ^ 60)) := by nlinarith [hmR]
      have h2 : (97 * 82 / 54 * (1 / (704 * 2 ^ 60)) : ℝ)
          ≤ (1 / 10 ^ 19) * 3 * (0.6931471803 : ℝ) := by norm_num
      have h3 : ((1 / 10 ^ 19) * 3 * (0.6931471803 : ℝ))
          ≤ (1 / 10 ^ 19) * 3 * Real.log 2 := by
        have := Real.log_two_gt_d9; nlinarith [this]
      linarith [h1, h2, h3]
    nlinarith [mul_le_mul_of_nonneg_right key hKR.le]
  have hclose : |Real.log 3 / Real.log 2 - ((Kn + Ln : ℕ) : ℝ) / (Kn : ℝ)|
      < (1 / 10 ^ 19) / (Kn : ℝ) := by
    rw [Nat.cast_add]
    rw [abs_of_neg (by linarith [hlow] :
      Real.log 3 / Real.log 2 - ((Kn : ℝ) + (Ln : ℝ)) / (Kn : ℝ) < 0)]
    linarith [hupp, hRHSle]
  -- (c) `hupper`: `K < 1.4784·m·δ^m ≤ 1.4784·82·(317/200)^82 ≤ 4·10¹⁸ = Ubound`.
  have hupper : (Kn : ℝ) ≤ 4 * 10 ^ 18 := by
    have hδge1 : (1:ℝ) ≤ Real.log 3 / Real.log 2 :=
      le_of_lt (lt_of_le_of_lt (by norm_num) Collatz.delta_lb)
    have hδpos : (0:ℝ) ≤ Real.log 3 / Real.log 2 := le_trans zero_le_one hδge1
    have hδle : Real.log 3 / Real.log 2 ≤ 317 / 200 :=
      le_of_lt (lt_trans Collatz.delta_ub (by norm_num))
    have hpe : (Real.log 3 / Real.log 2) ^ m ≤ (Real.log 3 / Real.log 2) ^ 82 :=
      pow_le_pow_right₀ hδge1 hmle
    have hpb : (Real.log 3 / Real.log 2) ^ 82 ≤ ((317 / 200 : ℝ)) ^ 82 :=
      pow_le_pow_left₀ hδpos hδle 82
    have hp82 : ((317 / 200 : ℝ)) ^ 82 ≤ 3 * 10 ^ 16 := by norm_num
    have hmR : (m : ℝ) ≤ 82 := by exact_mod_cast hmle
    have hdmpos : (0:ℝ) ≤ (Real.log 3 / Real.log 2) ^ m := pow_nonneg hδpos m
    refine le_of_lt ?_
    calc (Kn : ℝ)
        < 1.4784 * (m : ℝ) * (Real.log 3 / Real.log 2) ^ m := hSdW
      _ ≤ 1.4784 * 82 * ((317 / 200 : ℝ)) ^ 82 := by
            have step1 : (m : ℝ) * (Real.log 3 / Real.log 2) ^ m
                ≤ 82 * ((317 / 200 : ℝ)) ^ 82 := by
              have a : (m : ℝ) * (Real.log 3 / Real.log 2) ^ m
                  ≤ 82 * (Real.log 3 / Real.log 2) ^ m :=
                mul_le_mul_of_nonneg_right hmR hdmpos
              have hle : (Real.log 3 / Real.log 2) ^ m ≤ ((317 / 200 : ℝ)) ^ 82 :=
                le_trans hpe hpb
              nlinarith [a, hle]
            nlinarith [mul_le_mul_of_nonneg_left step1 (by norm_num : (0:ℝ) ≤ 1.4784)]
      _ ≤ 4 * 10 ^ 18 := by nlinarith [hp82]
  -- Close with the abstract Legendre contradiction.
  exact Collatz.legendre_contradiction' (1 / 10 ^ 19) (4 * 10 ^ 18) hKpos
    (by norm_num) hgt hclose hupper (by norm_num) (by norm_num) (by norm_num)

#print axioms no_m_cycle_le_82

import Collatz.Thm21Growth
import Collatz.Thm21Pigeonhole

/-!
# Theorem 21 core estimate (Hercher 2023): the `v`-bound

This file assembles the analytic core of Hercher (2023), Theorem 21, on top of the
already-proven machinery:
* `bridge_odd_card`  (odd-cardinality bridge),
* `cyclic_window_max` (cyclic-window pigeonhole),
* `geometric_orun_window` (geometric o-run growth bound),
* `geom_sum_eq` (finite geometric series).

**Milestone proven here (`thm21_v_bound`).**  For the pigeonhole-selected window start
`j`, the starting local minimum `n_j = nextMin^[j] n1` satisfies `2^v - 1 ≤ n_j`, where
`v = (m2/m)·K·((δ-1)/(δ^m2-1))`.  This is steps 1–4 of the paper's Theorem 21 proof
(bridge → pigeonhole → geometric window → log/rpow inversion).
-/

namespace CollatzHercher

open CollatzHercher Thm21

/-- **Hercher 2023, Theorem 21 (core `v`-bound; steps 1–4).**
For a nontrivial cycle of local minima `n1, nextMin n1, …` (all odd and `> 3`), of
minimal period `m`, and any window length `1 ≤ m2 ≤ m`, the cyclic-window pigeonhole
selects a window whose **starting minimum** `n_j = nextMin^[j] n1` is large:
`2^v - 1 ≤ n_j`, where `v = (m2/m)·K·((δ-1)/(δ^m2-1))` and `K` is the number of odd
orbit elements.

Proof: `bridge_odd_card` gives `∑_{i<m} orun(nextMin^[i] n1) = K`; the pigeonhole
`cyclic_window_max` gives a window with `(m2/m)·K ≤ ∑_{ℓ<m2} orun(nextMin^[j+ℓ] n1)`;
`geometric_orun_window` bounds that window sum by `log(n_j+1)/log 2 · (δ^{m2}-1)/(δ-1)`;
solving for `v` gives `v ≤ log(n_j+1)/log 2`, i.e. `2^v ≤ n_j + 1`. -/
theorem thm21_v_bound
    {n1 : ℕ} (hn1 : Odd n1) (hn1pos : 0 < n1) (hncyc : ¬ ReachesOne n1)
    (h3 : ∀ i, 3 < nextMin^[i] n1)
    (m : ℕ) (hm : 0 < m) (hmin : Function.minimalPeriod nextMin n1 = m)
    (m2 : ℕ) (hm2pos : 0 < m2) (hm2 : m2 ≤ m)
    (K : ℝ) (hK : K = (((cycleOrbit n1 (blockStart n1 m)).filter (fun x => Odd x)).card : ℝ))
    (v : ℝ) (hv : v = (m2 : ℝ) / m * K * ((δ - 1) / (δ ^ m2 - 1))) :
    ∃ j, (2 : ℝ) ^ v - 1 ≤ (nextMin^[j] n1 : ℝ) := by
  -- Periodicity of the minima sequence.
  have hper : nextMin^[m] n1 = n1 := by
    have := Function.iterate_minimalPeriod (f := nextMin) (x := n1)
    rwa [hmin] at this
  -- Oddness and largeness of every minimum.
  have hodd : ∀ i, Odd (nextMin^[i] n1) := by
    intro i
    cases i with
    | zero => simpa using hn1
    | succ j =>
      rw [Function.iterate_succ_apply']
      exact nextMin_odd (by have := h3 j; omega)
  have hlarge : ∀ i, Odd (nextMin^[i] n1) ∧ 3 < nextMin^[i] n1 := fun i => ⟨hodd i, h3 i⟩
  -- Real facts about `δ`.
  have hl2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hδgt1 : (1 : ℝ) < δ := by
    rw [show δ = Real.log 3 / Real.log 2 from rfl, lt_div_iff₀ hl2, one_mul]
    exact Real.log_lt_log (by norm_num) (by norm_num)
  have hδpos : (0 : ℝ) < δ - 1 := by linarith
  have hδm2pos : (0 : ℝ) < δ ^ m2 - 1 := by
    have h2 : (1 : ℝ) < δ ^ m2 := one_lt_pow₀ hδgt1 hm2pos.ne'
    linarith
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hmne : (m : ℝ) ≠ 0 := hmR.ne'
  have hAne : (δ ^ m2 - 1) ≠ 0 := hδm2pos.ne'
  have hd1ne : (δ - 1) ≠ 0 := hδpos.ne'
  -- `K` is positive (the seed `n1` is an odd orbit element).
  have hp : 0 < blockStart n1 m := blockStart_period_pos hn1 hm
  have hKcard_pos : 0 < ((cycleOrbit n1 (blockStart n1 m)).filter (fun x => Odd x)).card := by
    apply Finset.card_pos.mpr
    exact ⟨n1, Finset.mem_filter.mpr ⟨mem_cycleOrbit.mpr ⟨0, hp, rfl⟩, hn1⟩⟩
  have hKpos : (0 : ℝ) < K := by rw [hK]; exact_mod_cast hKcard_pos
  -- Step 1: bridge — the odd count equals the sum of o-run lengths.
  have hcard : ((cycleOrbit n1 (blockStart n1 m)).filter (fun x => Odd x)).card
      = ∑ i ∈ Finset.range m, orun (nextMin^[i] n1) :=
    bridge_odd_card hn1 hn1pos hncyc hper hmin hm
  have hKsum : K = ∑ i ∈ Finset.range m, (orun (nextMin^[i] n1) : ℝ) := by
    rw [hK, hcard]; push_cast; rfl
  -- Step 2: pigeonhole — pick the maximal cyclic window.
  obtain ⟨j, hpigeon⟩ :=
    cyclic_window_max hm (fun i => orun (nextMin^[i] n1)) hm2
  -- Periodicity: drop the `% m` inside the window.
  have hmod : ∀ ℓ, nextMin^[(j + ℓ) % m] n1 = nextMin^[j + ℓ] n1 := by
    intro ℓ
    have := Function.iterate_mod_minimalPeriod_eq (f := nextMin) (x := n1) (n := j + ℓ)
    rwa [hmin] at this
  have hRHS : (∑ ℓ ∈ Finset.range m2, (orun (nextMin^[(j + ℓ) % m] n1) : ℝ))
      = ∑ ℓ ∈ Finset.range m2, (orun (nextMin^[j + ℓ] n1) : ℝ) := by
    apply Finset.sum_congr rfl
    intro ℓ _; rw [hmod ℓ]
  -- The geometric sum in closed form.
  have hgeomsum : (∑ ℓ ∈ Finset.range m2, δ ^ ℓ) = (δ ^ m2 - 1) / (δ - 1) :=
    geom_sum_eq hδgt1.ne' m2
  -- Abbreviate the log-cap of the window start.
  set L : ℝ := Real.log ((nextMin^[j] n1 : ℝ) + 1) / Real.log 2 with hL_def
  -- Step 3: geometric window bound.
  have hgeo : (∑ ℓ ∈ Finset.range m2, (orun (nextMin^[j + ℓ] n1) : ℝ))
      ≤ L * ((δ ^ m2 - 1) / (δ - 1)) := by
    have hg := geometric_orun_window hlarge j m2
    rw [hgeomsum] at hg
    rw [← hL_def] at hg
    exact hg
  -- Step 4a: chain pigeonhole + geometric window.
  have hkey : (m2 : ℝ) * K ≤ (m : ℝ) * (L * ((δ ^ m2 - 1) / (δ - 1))) := by
    calc (m2 : ℝ) * K
        = (m2 : ℝ) * (∑ i ∈ Finset.range m, (orun (nextMin^[i] n1) : ℝ)) := by rw [hKsum]
      _ ≤ (m : ℝ) * (∑ ℓ ∈ Finset.range m2, (orun (nextMin^[(j + ℓ) % m] n1) : ℝ)) := hpigeon
      _ = (m : ℝ) * (∑ ℓ ∈ Finset.range m2, (orun (nextMin^[j + ℓ] n1) : ℝ)) := by rw [hRHS]
      _ ≤ (m : ℝ) * (L * ((δ ^ m2 - 1) / (δ - 1))) := mul_le_mul_of_nonneg_left hgeo hmR.le
  -- Step 4b: solve `v ≤ L`.
  have hvexpr : v * ((m : ℝ) * (δ ^ m2 - 1)) = (m2 : ℝ) * K * (δ - 1) := by
    rw [hv]; field_simp
  have hkeyD : (m2 : ℝ) * K * (δ - 1) ≤ L * ((m : ℝ) * (δ ^ m2 - 1)) := by
    have h1 := mul_le_mul_of_nonneg_right hkey hδpos.le
    have e : (m : ℝ) * (L * ((δ ^ m2 - 1) / (δ - 1))) * (δ - 1)
        = L * ((m : ℝ) * (δ ^ m2 - 1)) := by field_simp
    linarith [h1, e.le, e.ge]
  have hvL : v ≤ L := by
    have hposd : (0 : ℝ) < (m : ℝ) * (δ ^ m2 - 1) := mul_pos hmR hδm2pos
    have hstep : v * ((m : ℝ) * (δ ^ m2 - 1)) ≤ L * ((m : ℝ) * (δ ^ m2 - 1)) := by
      rw [hvexpr]; exact hkeyD
    exact le_of_mul_le_mul_right hstep hposd
  -- Step 4c: exponentiate `v ≤ L` to `2^v ≤ n_j + 1`.
  have hnjpos : (0 : ℝ) < (nextMin^[j] n1 : ℝ) + 1 := by positivity
  have hvlog : v * Real.log 2 ≤ Real.log ((nextMin^[j] n1 : ℝ) + 1) := by
    have h := mul_le_mul_of_nonneg_right hvL hl2.le
    rw [hL_def] at h
    have e : Real.log ((nextMin^[j] n1 : ℝ) + 1) / Real.log 2 * Real.log 2
        = Real.log ((nextMin^[j] n1 : ℝ) + 1) := by field_simp
    linarith [h, e.le, e.ge]
  have hlog2v : Real.log ((2 : ℝ) ^ v) = v * Real.log 2 := Real.log_rpow (by norm_num) v
  have hle_log : Real.log ((2 : ℝ) ^ v) ≤ Real.log ((nextMin^[j] n1 : ℝ) + 1) := by
    rw [hlog2v]; exact hvlog
  have h2vpos : (0 : ℝ) < (2 : ℝ) ^ v := Real.rpow_pos_of_pos (by norm_num) v
  have h2v_le : (2 : ℝ) ^ v ≤ (nextMin^[j] n1 : ℝ) + 1 := by
    have h := Real.exp_le_exp.mpr hle_log
    rwa [Real.exp_log h2vpos, Real.exp_log hnjpos] at h
  exact ⟨j, by linarith [h2v_le]⟩

/-- **Hercher 2023, Theorem 21 (window-start term bound).**
Under the hypotheses of `thm21_v_bound`, `v > 0` (so `2^v - 1 > 0`), and the
pigeonhole window start contributes at most `3 / (2^v - 1)` to the reciprocal sum:
some `j` has `0 < 2^v - 1 ≤ nextMin^[j] n1` and `T (nextMin^[j] n1) < 3 / (2^v - 1)`.
This is the first of the three RHS terms of the full Theorem 21 estimate. -/
theorem thm21_window_start_bound
    {n1 : ℕ} (hn1 : Odd n1) (hn1pos : 0 < n1) (hncyc : ¬ ReachesOne n1)
    (h3 : ∀ i, 3 < nextMin^[i] n1)
    (m : ℕ) (hm : 0 < m) (hmin : Function.minimalPeriod nextMin n1 = m)
    (m2 : ℕ) (hm2pos : 0 < m2) (hm2 : m2 ≤ m)
    (K : ℝ) (hK : K = (((cycleOrbit n1 (blockStart n1 m)).filter (fun x => Odd x)).card : ℝ))
    (v : ℝ) (hv : v = (m2 : ℝ) / m * K * ((δ - 1) / (δ ^ m2 - 1))) :
    ∃ j, (0 : ℝ) < (2 : ℝ) ^ v - 1 ∧ (2 : ℝ) ^ v - 1 ≤ (nextMin^[j] n1 : ℝ)
        ∧ T (nextMin^[j] n1) < 3 / ((2 : ℝ) ^ v - 1) := by
  -- `δ`-facts and `K > 0`, needed for `v > 0`.
  have hl2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hδgt1 : (1 : ℝ) < δ := by
    rw [show δ = Real.log 3 / Real.log 2 from rfl, lt_div_iff₀ hl2, one_mul]
    exact Real.log_lt_log (by norm_num) (by norm_num)
  have hδpos : (0 : ℝ) < δ - 1 := by linarith
  have hδm2pos : (0 : ℝ) < δ ^ m2 - 1 := by
    have h2 : (1 : ℝ) < δ ^ m2 := one_lt_pow₀ hδgt1 hm2pos.ne'
    linarith
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hm2R : (0 : ℝ) < (m2 : ℝ) := by exact_mod_cast hm2pos
  have hp : 0 < blockStart n1 m := blockStart_period_pos hn1 hm
  have hKcard_pos : 0 < ((cycleOrbit n1 (blockStart n1 m)).filter (fun x => Odd x)).card := by
    apply Finset.card_pos.mpr
    exact ⟨n1, Finset.mem_filter.mpr ⟨mem_cycleOrbit.mpr ⟨0, hp, rfl⟩, hn1⟩⟩
  have hKpos : (0 : ℝ) < K := by rw [hK]; exact_mod_cast hKcard_pos
  -- `v > 0`.
  have hvpos : (0 : ℝ) < v := by
    rw [hv]
    have h1 : (0 : ℝ) < (m2 : ℝ) / m := div_pos hm2R hmR
    have h2 : (0 : ℝ) < (δ - 1) / (δ ^ m2 - 1) := div_pos hδpos hδm2pos
    positivity
  -- `2^v > 1`, hence `2^v - 1 > 0`.
  have h2v1 : (1 : ℝ) < (2 : ℝ) ^ v := by
    have h := (Real.rpow_lt_rpow_left_iff (x := 2) (by norm_num)).mpr hvpos
    rwa [Real.rpow_zero] at h
  have hpos21 : (0 : ℝ) < (2 : ℝ) ^ v - 1 := by linarith
  -- The v-bound provides the window start.
  obtain ⟨j, hnj_ge⟩ :=
    thm21_v_bound hn1 hn1pos hncyc h3 m hm hmin m2 hm2pos hm2 K hK v hv
  -- Oddness/positivity of `nextMin^[j] n1`.
  have hodd_j : Odd (nextMin^[j] n1) := by
    cases j with
    | zero => simpa using hn1
    | succ i =>
      rw [Function.iterate_succ_apply']
      exact nextMin_odd (by have := h3 i; omega)
  have hnj_pos : (0 : ℝ) < (nextMin^[j] n1 : ℝ) := by
    have := h3 j; have : 0 < nextMin^[j] n1 := by omega
    exact_mod_cast this
  -- `T (n_j) < 3/n_j ≤ 3/(2^v - 1)`.
  refine ⟨j, hpos21, hnj_ge, ?_⟩
  have hTlt : T (nextMin^[j] n1) < 3 / (nextMin^[j] n1 : ℝ) :=
    T_lt_three_div hodd_j (by have := h3 j; omega)
  have hle : (3 : ℝ) / (nextMin^[j] n1 : ℝ) ≤ 3 / ((2 : ℝ) ^ v - 1) := by
    rw [div_le_div_iff₀ hnj_pos hpos21]
    nlinarith [hnj_ge]
  linarith [hTlt, hle]

/-- **Hercher 2023, Theorem 21 (honest refined sum bound).**
The total reciprocal-`T` sum over one minimal period splits, at the pigeonhole window
start `j`, into: the complement of the window (`m - m2` minima, bounded by `thm14`),
the window-start term (`< 3/(2^v-1)`, from `thm21_window_start_bound`), and the
remaining `m2-1` window terms, each a minimum of a nontrivial cycle hence `> X0`
(so `T < 3/X0`).  The tail uses the honest cycle lower bound `X0 < every minimum`
(via `hbound`), NOT the underivable `(2^v-1)^δ` per-term bound. -/
theorem thm21_sum_bound {X0 : ℝ} (hX0 : 0 < X0)
    (hbound : ∀ k : ℕ, 0 < k → ¬ ReachesOne k → X0 < k)
    {n1 : ℕ} (hn1 : Odd n1) (hn1pos : 0 < n1) (hncyc : ¬ ReachesOne n1)
    (h3 : ∀ i, 3 < nextMin^[i] n1)
    (m : ℕ) (hm : 0 < m) (hmin : Function.minimalPeriod nextMin n1 = m)
    (m2 : ℕ) (hm2pos : 0 < m2) (hm2 : m2 ≤ m)
    (K : ℝ) (hK : K = (((cycleOrbit n1 (blockStart n1 m)).filter (fun x => Odd x)).card : ℝ))
    (v : ℝ) (hv : v = (m2 : ℝ) / m * K * ((δ - 1) / (δ ^ m2 - 1))) :
    (∑ i ∈ Finset.range m, T (nextMin^[i] n1))
      < (97 * ((m : ℝ) - m2) + 73) / (54 * X0) + 3 / ((2 : ℝ) ^ v - 1)
        + 3 * ((m2 : ℝ) - 1) / X0 := by
  -- Periodicity, oddness, non-triviality and positivity of every minimum.
  have hper : nextMin^[m] n1 = n1 := by
    have := Function.iterate_minimalPeriod (f := nextMin) (x := n1)
    rwa [hmin] at this
  have hodd : ∀ i, Odd (nextMin^[i] n1) := by
    intro i
    cases i with
    | zero => simpa using hn1
    | succ p =>
      rw [Function.iterate_succ_apply']
      exact nextMin_odd (by have := h3 p; omega)
  have hforward : ∀ i, ∃ jj, nextMin^[i] n1 = C^[jj] n1 := by
    intro i
    induction i with
    | zero => exact ⟨0, by simp⟩
    | succ p ih =>
      obtain ⟨jj, hjj⟩ := ih
      obtain ⟨j', hj'⟩ := nextMin_eq_iterate (nextMin^[p] n1)
      refine ⟨j' + jj, ?_⟩
      rw [Function.iterate_succ_apply', hj', hjj, ← Function.iterate_add_apply]
  have hcyc_iter : ∀ i, ¬ ReachesOne (nextMin^[i] n1) := by
    intro i hr
    obtain ⟨jj, hjj⟩ := hforward i
    rw [hjj] at hr
    exact hncyc (reachesOne_of_iterate jj hr)
  -- Per-minimum bound `T (nextMin^[p] n1) < 3/X0` from the cycle lower bound.
  have hTX0 : ∀ p, T (nextMin^[p] n1) < 3 / X0 := by
    intro p
    have hpp : 0 < nextMin^[p] n1 := by have := h3 p; omega
    have hlb : X0 < (nextMin^[p] n1 : ℝ) := hbound _ hpp (hcyc_iter p)
    have hT := T_lt_three_div (hodd p) hpp
    have hle : (3 : ℝ) / (nextMin^[p] n1 : ℝ) ≤ 3 / X0 := by
      rw [div_le_div_iff₀ (by exact_mod_cast hpp) hX0]
      nlinarith [hlb]
    linarith [hT, hle]
  -- Window start `j` with `T (nextMin^[j] n1) < 3/(2^v-1)`.
  obtain ⟨j, _hpos21, _hnj_ge, hstart⟩ :=
    thm21_window_start_bound hn1 hn1pos hncyc h3 m hm hmin m2 hm2pos hm2 K hK v hv
  -- Step 1: rotate the periodic sum to start at `j`.
  have hmodT : ∀ i, T (nextMin^[(j + i) % m] n1) = T (nextMin^[j + i] n1) := by
    intro i
    have := Function.iterate_mod_minimalPeriod_eq (f := nextMin) (x := n1) (n := j + i)
    rw [hmin] at this; rw [this]
  have hrot : (∑ i ∈ Finset.range m, T (nextMin^[i] n1))
      = ∑ i ∈ Finset.range m, T (nextMin^[j + i] n1) := by
    rw [← Thm21.sum_shift_mod hm (fun i => T (nextMin^[i] n1)) j]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    show T (nextMin^[(i + j) % m] n1) = T (nextMin^[j + i] n1)
    rw [Nat.add_comm i j]
    exact hmodT i
  -- Step 1b: split `range m = range m2 ∪ Ico m2 m`.
  have hsplit : (∑ i ∈ Finset.range m, T (nextMin^[j + i] n1))
      = (∑ i ∈ Finset.range m2, T (nextMin^[j + i] n1))
        + (∑ i ∈ Finset.Ico m2 m, T (nextMin^[j + i] n1)) := by
    rw [Finset.range_eq_Ico, Finset.range_eq_Ico,
      ← Finset.sum_Ico_consecutive (fun i => T (nextMin^[j + i] n1)) (Nat.zero_le m2) hm2]
  -- Step 2: peel the window start from `range m2`.
  have hm2eq : m2 = (m2 - 1) + 1 := by omega
  have hblock1 : (∑ i ∈ Finset.range m2, T (nextMin^[j + i] n1))
      = (∑ i ∈ Finset.range (m2 - 1), T (nextMin^[j + (i + 1)] n1))
        + T (nextMin^[j] n1) := by
    conv_lhs => rw [hm2eq]
    rw [Finset.sum_range_succ']
    simp only [Nat.add_zero]
  -- Rest of the window: each term `< 3/X0`, so their sum `≤ 3(m2-1)/X0`.
  have hrest : (∑ i ∈ Finset.range (m2 - 1), T (nextMin^[j + (i + 1)] n1))
      ≤ 3 * ((m2 : ℝ) - 1) / X0 := by
    calc (∑ i ∈ Finset.range (m2 - 1), T (nextMin^[j + (i + 1)] n1))
        ≤ ∑ _i ∈ Finset.range (m2 - 1), (3 / X0 : ℝ) :=
          Finset.sum_le_sum (fun i _ => (hTX0 (j + (i + 1))).le)
      _ = ((m2 - 1 : ℕ) : ℝ) * (3 / X0) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ = 3 * ((m2 : ℝ) - 1) / X0 := by
          rw [Nat.cast_sub hm2pos, Nat.cast_one]; ring
  -- Step 3: reindex the complement `Ico m2 m` and bound by `thm14`.
  have hcompl_reindex : (∑ i ∈ Finset.Ico m2 m, T (nextMin^[j + i] n1))
      = ∑ i ∈ Finset.range (m - m2), T (nextMin^[i] (nextMin^[j + m2] n1)) := by
    rw [Finset.sum_Ico_eq_sum_range]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [show j + (m2 + i) = i + (j + m2) from by ring, Function.iterate_add_apply]
  have hcompl : (∑ i ∈ Finset.range (m - m2), T (nextMin^[i] (nextMin^[j + m2] n1)))
      < (97 * ((m - m2 : ℕ) : ℝ) + 73) / 54 * (1 / X0) :=
    thm14 hX0 hbound (m - m2) (hodd (j + m2)) (by have := h3 (j + m2); omega)
      (hcyc_iter (j + m2))
  have hcompl' : (∑ i ∈ Finset.range (m - m2), T (nextMin^[i] (nextMin^[j + m2] n1)))
      < (97 * ((m : ℝ) - m2) + 73) / (54 * X0) := by
    have e : (97 * ((m - m2 : ℕ) : ℝ) + 73) / 54 * (1 / X0)
        = (97 * ((m : ℝ) - m2) + 73) / (54 * X0) := by
      rw [Nat.cast_sub hm2]; ring
    linarith [hcompl, e.le, e.ge]
  -- Assemble the three parts.
  rw [hrot, hsplit, hblock1, hcompl_reindex]
  linarith [hstart, hrest, hcompl']

/-- **Hercher 2023, Theorem 21 (global `(K+L)/K` sandwich; honest form).**
Mirror of `cor17` with `sum_T_period_bound` replaced by the refined `thm21_sum_bound`:
for a putative counterexample cycle, the ratio `(K+L)/K` of orbit lengths is sandwiched
between `δ` and `δ + (refined bound)/(3 K log 2)`. -/
theorem thm21 {X0 : ℝ} (hX0 : 0 < X0)
    (hbound : ∀ k : ℕ, 0 < k → ¬ ReachesOne k → X0 < k)
    {n1 : ℕ} (hn1 : Odd n1) (hn1pos : 0 < n1) (hncyc : ¬ ReachesOne n1)
    (h3 : ∀ i, 3 < nextMin^[i] n1)
    (m : ℕ) (hm : 0 < m) (hmin : Function.minimalPeriod nextMin n1 = m)
    (m2 : ℕ) (hm2pos : 0 < m2) (hm2 : m2 ≤ m)
    (K : ℝ) (hK : K = (((cycleOrbit n1 (blockStart n1 m)).filter (fun x => Odd x)).card : ℝ))
    (L : ℝ) (hL : L = (((cycleOrbit n1 (blockStart n1 m)).filter (fun x => ¬ Odd x)).card : ℝ))
    (v : ℝ) (hv : v = (m2 : ℝ) / m * K * ((δ - 1) / (δ ^ m2 - 1))) :
    δ < (K + L) / K
    ∧ (K + L) / K
        < δ + ((97 * ((m : ℝ) - m2) + 73) / (54 * X0) + 3 / ((2 : ℝ) ^ v - 1)
              + 3 * ((m2 : ℝ) - 1) / X0) / (3 * K * Real.log 2) := by
  have hper : nextMin^[m] n1 = n1 := by
    have := Function.iterate_minimalPeriod (f := nextMin) (x := n1)
    rwa [hmin] at this
  have hcyc : C^[blockStart n1 m] n1 = n1 := C_blockStart_period hn1pos hper
  have hp : 0 < blockStart n1 m := blockStart_period_pos hn1 hm
  obtain ⟨hlow, hupp⟩ := thm16_of_cycle hn1 hn1pos hp hcyc
  -- Turn the reciprocal sum into `∑ T`, then fold the literal cards into `K`, `L`.
  rw [bridge_reciprocal_sum hn1 hn1pos hncyc hper hmin hm] at hupp
  rw [← hK, ← hL] at hlow hupp
  refine ⟨hlow, ?_⟩
  -- Positivity of the denominator.
  have hKcard_pos : 0 < ((cycleOrbit n1 (blockStart n1 m)).filter (fun x => Odd x)).card := by
    apply Finset.card_pos.mpr
    exact ⟨n1, Finset.mem_filter.mpr ⟨mem_cycleOrbit.mpr ⟨0, hp, rfl⟩, hn1⟩⟩
  have hKpos : (0 : ℝ) < K := by rw [hK]; exact_mod_cast hKcard_pos
  have hl2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hden : (0 : ℝ) < 3 * K * Real.log 2 := mul_pos (mul_pos (by norm_num) hKpos) hl2
  -- Refined bound on `∑ T`, then monotonicity of `· / (3 K log 2)`.
  have hTbound := thm21_sum_bound hX0 hbound hn1 hn1pos hncyc h3 m hm hmin m2 hm2pos hm2 K hK v hv
  have hmono : (∑ i ∈ Finset.range m, T (nextMin^[i] n1)) / (3 * K * Real.log 2)
      < ((97 * ((m : ℝ) - m2) + 73) / (54 * X0) + 3 / ((2 : ℝ) ^ v - 1)
          + 3 * ((m2 : ℝ) - 1) / X0) / (3 * K * Real.log 2) := by
    have hsub : (0 : ℝ) < ((97 * ((m : ℝ) - m2) + 73) / (54 * X0) + 3 / ((2 : ℝ) ^ v - 1)
        + 3 * ((m2 : ℝ) - 1) / X0 - (∑ i ∈ Finset.range m, T (nextMin^[i] n1)))
        / (3 * K * Real.log 2) := div_pos (by linarith [hTbound]) hden
    have heq : ((97 * ((m : ℝ) - m2) + 73) / (54 * X0) + 3 / ((2 : ℝ) ^ v - 1)
          + 3 * ((m2 : ℝ) - 1) / X0) / (3 * K * Real.log 2)
        - (∑ i ∈ Finset.range m, T (nextMin^[i] n1)) / (3 * K * Real.log 2)
        = ((97 * ((m : ℝ) - m2) + 73) / (54 * X0) + 3 / ((2 : ℝ) ^ v - 1)
            + 3 * ((m2 : ℝ) - 1) / X0 - (∑ i ∈ Finset.range m, T (nextMin^[i] n1)))
          / (3 * K * Real.log 2) := by ring
    linarith [hsub, heq.le, heq.ge]
  linarith [hupp, hmono]

end CollatzHercher

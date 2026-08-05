import Collatz.Bridge

/-!
# Theorem 21 geometric o-run growth bound

This file proves the geometric growth bound on cumulative o-run lengths that
underlies Hercher (2023), Theorem 21, built on top of the already-proven
`lemma8` and `lemma20` in this project.
-/

namespace CollatzHercher

open CollatzHercher

/-- `logCap m = log(m+1) / log 2`, the logarithmic cap on `orun m`. -/
noncomputable def logCap (m : ℕ) : ℝ := Real.log ((m : ℝ) + 1) / Real.log 2

/-- Superadditivity of `t ↦ t^δ`: for `x ≥ 1` and `δ ≥ 1`,
`x^δ + 1 ≤ (x+1)^δ`. -/
theorem add_one_rpow_le {x δ : ℝ} (hx : 1 ≤ x) (hδ : 1 ≤ δ) :
    x ^ δ + 1 ≤ (x + 1) ^ δ := by
  have hxpos : (0:ℝ) < x := lt_of_lt_of_le one_pos hx
  have hx1pos : (0:ℝ) < x + 1 := by linarith
  have hd0 : (0:ℝ) ≤ δ - 1 := by linarith
  have hxd : x ^ δ = x ^ (δ - 1) * x := by
    rw [← Real.rpow_add_one hxpos.ne']; congr 1; ring
  have h1d : (x + 1) ^ δ = (x + 1) ^ (δ - 1) * (x + 1) := by
    rw [← Real.rpow_add_one hx1pos.ne']; congr 1; ring
  have hAle : x ^ (δ - 1) ≤ (x + 1) ^ (δ - 1) :=
    Real.rpow_le_rpow hxpos.le (by linarith) hd0
  have hA1 : (1:ℝ) ≤ x ^ (δ - 1) := by
    calc (1:ℝ) = 1 ^ (δ - 1) := (Real.one_rpow _).symm
      _ ≤ x ^ (δ - 1) := Real.rpow_le_rpow (by norm_num) hx hd0
  calc x ^ δ + 1
      = x ^ (δ - 1) * x + 1 := by rw [hxd]
    _ ≤ x ^ (δ - 1) * x + x ^ (δ - 1) := by linarith
    _ = x ^ (δ - 1) * (x + 1) := by ring
    _ ≤ (x + 1) ^ (δ - 1) * (x + 1) := by
        apply mul_le_mul_of_nonneg_right hAle (by linarith)
    _ = (x + 1) ^ δ := by rw [h1d]

/-- **Per-step base bound.** For an odd `n > 3`, the o-run length is bounded by
`log(n+1) / log 2`. -/
theorem orun_le_log (n : ℕ) (hodd : Odd n) (h3 : 3 < n) :
    (orun n : ℝ) ≤ Real.log ((n : ℝ) + 1) / Real.log 2 := by
  have hn : 0 < n := by omega
  have hk : 0 < orun n := orun_pos hodd
  have hlem := (lemma8 n (orun n) hn hk (fun j hj => odd_of_lt_orun n hj)).2
  -- `2 ^ orun n - 1 ≤ n`, hence `2 ^ orun n ≤ n + 1`.
  have h2pos : 1 ≤ 2 ^ orun n := Nat.one_le_two_pow
  have hnat : 2 ^ orun n ≤ n + 1 := by omega
  have hlog2 : (0:ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hcast : ((2:ℝ) ^ orun n) ≤ (n : ℝ) + 1 := by
    have : ((2 ^ orun n : ℕ) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast hnat
    push_cast at this; linarith
  have hlogle : Real.log ((2:ℝ) ^ orun n) ≤ Real.log ((n : ℝ) + 1) :=
    Real.log_le_log (by positivity) hcast
  rw [Real.log_pow] at hlogle
  -- `orun n * log 2 ≤ log(n+1)`, divide by `log 2 > 0`.
  rw [le_div_iff₀ hlog2]
  linarith [hlogle]

/-- **Target.** Geometric window bound: over a window of `w` consecutive minima
starting at index `i0`, the total o-run length is bounded by `logCap` of the
starting minimum times the geometric sum `∑ δ^ℓ`. -/
theorem geometric_orun_window {n1 : ℕ}
    (hlarge : ∀ i, Odd (nextMin^[i] n1) ∧ 3 < nextMin^[i] n1)
    (i0 w : ℕ) :
    (∑ ℓ ∈ Finset.range w, (orun (nextMin^[i0 + ℓ] n1) : ℝ))
      ≤ Real.log ((nextMin^[i0] n1 : ℝ) + 1) / Real.log 2 * (∑ ℓ ∈ Finset.range w, δ ^ ℓ) := by
  have hlog2 : (0:ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  -- `δ ≥ 1` (hence `≥ 0`).
  have hδ1 : (1:ℝ) ≤ δ := by
    rw [show δ = Real.log 3 / Real.log 2 from rfl,
        le_div_iff₀ (Real.log_pos (by norm_num)), one_mul]
    exact Real.log_le_log (by norm_num) (by norm_num)
  have hδ0 : (0:ℝ) ≤ δ := le_trans zero_le_one hδ1
  -- (a) per-index base bound.
  have hcap : ∀ i, (orun (nextMin^[i] n1) : ℝ) ≤ logCap (nextMin^[i] n1) := by
    intro i
    exact orun_le_log (nextMin^[i] n1) (hlarge i).1 (hlarge i).2
  -- (b) one-step contraction `logCap(next) ≤ δ · logCap(current)`.
  have hb : ∀ i, logCap (nextMin^[i + 1] n1) ≤ δ * logCap (nextMin^[i] n1) := by
    intro i
    have hodd := (hlarge i).1
    have h3 := (hlarge i).2
    have hx1 : (1:ℝ) ≤ (nextMin^[i] n1 : ℝ) := by
      have : (4:ℝ) ≤ (nextMin^[i] n1 : ℝ) := by exact_mod_cast (by omega : 4 ≤ nextMin^[i] n1)
      linarith
    have h20 := lemma20 hodd h3
    have hsucc : nextMin^[i + 1] n1 = nextMin (nextMin^[i] n1) :=
      Function.iterate_succ_apply' nextMin i n1
    have harg : ((nextMin^[i + 1] n1 : ℝ) + 1) ≤ ((nextMin^[i] n1 : ℝ) + 1) ^ δ := by
      rw [hsucc]
      have hpow := add_one_rpow_le hx1 hδ1
      linarith [h20, hpow]
    have hposArg : (0:ℝ) < (nextMin^[i + 1] n1 : ℝ) + 1 := by positivity
    have hlog := Real.log_le_log hposArg harg
    rw [Real.log_rpow (by linarith : (0:ℝ) < (nextMin^[i] n1 : ℝ) + 1)] at hlog
    -- `hlog : log(next+1) ≤ δ * log(cur+1)`; divide by `log 2 > 0`.
    unfold logCap
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right hlog hlog2.le
  -- geometric iteration of (b).
  have hgeom : ∀ ℓ, logCap (nextMin^[i0 + ℓ] n1) ≤ δ ^ ℓ * logCap (nextMin^[i0] n1) := by
    intro ℓ
    induction ℓ with
    | zero => simp
    | succ m ih =>
      have hidx : i0 + (m + 1) = (i0 + m) + 1 := by ring
      rw [hidx]
      calc logCap (nextMin^[(i0 + m) + 1] n1)
          ≤ δ * logCap (nextMin^[i0 + m] n1) := hb (i0 + m)
        _ ≤ δ * (δ ^ m * logCap (nextMin^[i0] n1)) := mul_le_mul_of_nonneg_left ih hδ0
        _ = δ ^ (m + 1) * logCap (nextMin^[i0] n1) := by ring
  -- assemble.
  calc (∑ ℓ ∈ Finset.range w, (orun (nextMin^[i0 + ℓ] n1) : ℝ))
      ≤ ∑ ℓ ∈ Finset.range w, logCap (nextMin^[i0 + ℓ] n1) :=
        Finset.sum_le_sum (fun ℓ _ => hcap (i0 + ℓ))
    _ ≤ ∑ ℓ ∈ Finset.range w, δ ^ ℓ * logCap (nextMin^[i0] n1) :=
        Finset.sum_le_sum (fun ℓ _ => hgeom ℓ)
    _ = logCap (nextMin^[i0] n1) * (∑ ℓ ∈ Finset.range w, δ ^ ℓ) := by
        rw [← Finset.sum_mul]; ring

end CollatzHercher

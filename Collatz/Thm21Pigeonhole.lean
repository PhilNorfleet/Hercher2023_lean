import Mathlib

namespace Thm21

/-- Reindexing bijection: for a fixed shift `ℓ`, the map `j ↦ (j + ℓ) % m` permutes
`Finset.range m`, so summing `F ((j + ℓ) % m)` over `j < m` equals `∑ i < m, F i`.
The inverse of "add `ℓ` mod `m`" is "add `ℓ * (m - 1)` mod `m`", chosen to avoid
`ℕ`-subtraction of `ℓ` (since `ℓ + ℓ * (m - 1) = ℓ * m ≡ 0 [MOD m]`). -/
theorem sum_shift_mod {m : ℕ} (hm : 0 < m) (F : ℕ → ℝ) (ℓ : ℕ) :
    ∑ j ∈ Finset.range m, F ((j + ℓ) % m) = ∑ i ∈ Finset.range m, F i := by
  -- `ℓ + ℓ * (m - 1) = ℓ * m`, valid because `m ≥ 1`.
  have hmul : ℓ + ℓ * (m - 1) = ℓ * m := by
    obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
    simp only [Nat.succ_sub_one, Nat.mul_succ]; omega
  refine Finset.sum_bij'
    (fun j _ => (j + ℓ) % m)                -- forward: add ℓ mod m
    (fun i _ => (i + ℓ * (m - 1)) % m)       -- backward: add ℓ*(m-1) mod m
    ?hi ?hj ?left_inv ?right_inv ?h
  · -- forward maps range m → range m
    intro a _; exact Finset.mem_range.mpr (Nat.mod_lt _ hm)
  · -- backward maps range m → range m
    intro a _; exact Finset.mem_range.mpr (Nat.mod_lt _ hm)
  · -- backward ∘ forward = id on range m
    intro a ha
    have ha' : a < m := Finset.mem_range.mp ha
    calc ((a + ℓ) % m + ℓ * (m - 1)) % m
        = (a + ℓ + ℓ * (m - 1)) % m := by rw [Nat.mod_add_mod]
      _ = (a + ℓ * m) % m := by ring_nf; rw [add_assoc, hmul]
      _ = a % m := Nat.add_mul_mod_self_right a ℓ m
      _ = a := Nat.mod_eq_of_lt ha'
  · -- forward ∘ backward = id on range m
    intro a ha
    have ha' : a < m := Finset.mem_range.mp ha
    calc ((a + ℓ * (m - 1)) % m + ℓ) % m
        = (a + ℓ * (m - 1) + ℓ) % m := by rw [Nat.mod_add_mod]
      _ = (a + ℓ * m) % m := by rw [add_assoc, add_comm (ℓ * (m-1)) ℓ, hmul]
      _ = a % m := Nat.add_mul_mod_self_right a ℓ m
      _ = a := Nat.mod_eq_of_lt ha'
  · -- integrand matches
    intro a _; rfl

/-- **Cyclic-window pigeonhole (Hercher 2023, underlying Theorem 21).**
Given weights `k : ℕ → ℕ` and `m2 ≤ m`, some length-`m2` cyclic window
`W_j = ∑_{ℓ<m2} k((j+ℓ) mod m)` has value at least the average `m2·S/m`,
i.e. `m2 · S ≤ m · W_j` where `S = ∑_{i<m} k i`.

Proof: the `m` cyclic windows sum to `m2 · S` (each fixed offset `ℓ` contributes
`S` by `sum_shift_mod`), so their average is `m2·S/m`; some window meets it. -/
theorem cyclic_window_max {m : ℕ} (hm : 0 < m) (k : ℕ → ℕ) {m2 : ℕ} (hm2 : m2 ≤ m) :
    ∃ j, (m2 : ℝ) * (∑ i ∈ Finset.range m, (k i : ℝ))
         ≤ (m : ℝ) * (∑ ℓ ∈ Finset.range m2, (k ((j + ℓ) % m) : ℝ)) := by
  set F : ℕ → ℝ := fun i => (k i : ℝ) with hF
  set S : ℝ := ∑ i ∈ Finset.range m, F i with hS
  -- window value at shift j
  set W : ℕ → ℝ := fun j => ∑ ℓ ∈ Finset.range m2, F ((j + ℓ) % m) with hW
  -- Key: the m windows sum to m2 · S.
  have key : ∑ j ∈ Finset.range m, W j = (m2 : ℝ) * S := by
    simp only [hW]
    rw [Finset.sum_comm]
    -- ∑_{ℓ<m2} ∑_{j<m} F((j+ℓ)%m) = ∑_{ℓ<m2} S
    rw [Finset.sum_congr rfl (fun ℓ _ => sum_shift_mod hm F ℓ)]
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  -- Averaging: ∑_{j<m} (m2·S) = m·(m2·S) = ∑_{j<m} (m·W j).
  have hsum_le : ∑ _j ∈ Finset.range m, ((m2 : ℝ) * S)
               ≤ ∑ j ∈ Finset.range m, ((m : ℝ) * W j) := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [← Finset.mul_sum, key]
  obtain ⟨j, _hj, hle⟩ :=
    Finset.exists_le_of_sum_le (Finset.nonempty_range_iff.mpr hm.ne') hsum_le
  exact ⟨j, hle⟩

end Thm21

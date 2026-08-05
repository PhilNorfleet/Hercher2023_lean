import Mathlib

namespace CollatzHercher

/-- **Hercher, Definition 1.** The Collatz operator `C : ℤ_{>0} → ℤ_{>0}`,
`C(n) = n/2` if `n` is even, `(3n+1)/2` if `n` is odd. (On `ℕ`; the division is
exact in both branches.) -/
def C (n : ℕ) : ℕ := if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

/-- On an odd input the Collatz operator is the exact half of `3n+1`. -/
theorem C_odd (m : ℕ) (h : Odd m) : C m = (3 * m + 1) / 2 := by
  unfold C
  rw [if_neg]
  have := Nat.odd_iff.mp h; omega

/-- Strengthened induction claim (Hercher). If the first `k` iterates of `n` are
odd, then there is a positive `a` with `n + 1 = a * 2^k` and
`C^[k] n + 1 = a * 3^k`. -/
theorem aux (k : ℕ) :
    ∀ n : ℕ, (∀ j, j < k → Odd (C^[j] n)) →
      ∃ a, 0 < a ∧ n + 1 = a * 2 ^ k ∧ C^[k] n + 1 = a * 3 ^ k := by
  induction k with
  | zero =>
    intro n _
    refine ⟨n + 1, Nat.succ_pos n, ?_, ?_⟩
    · simp
    · simp
  | succ k ih =>
    intro n hodd
    obtain ⟨b, hb_pos, hb_n, hb_k⟩ := ih n (fun j hj => hodd j (by omega))
    have hmodd : Odd (C^[k] n) := hodd k (by omega)
    -- `b` must be even, because `C^[k] n + 1 = b * 3^k` is even while `3^k` is odd.
    have hbeven : Even b := by
      have h1 : Even (b * 3 ^ k) := by
        rw [← hb_k]
        rcases hmodd with ⟨t, ht⟩
        exact ⟨t + 1, by omega⟩
      rcases Nat.even_mul.mp h1 with h | h
      · exact h
      · rw [Nat.even_pow] at h
        exact absurd h.1 (by decide)
    obtain ⟨a, ha⟩ := hbeven
    have ha2 : b = 2 * a := by omega
    have ha_pos : 0 < a := by omega
    refine ⟨a, ha_pos, ?_, ?_⟩
    · -- `n + 1 = a * 2^(k+1)`
      rw [hb_n, ha2, pow_succ]; ring
    · -- `C^[k+1] n + 1 = a * 3^(k+1)`
      have hCm : C^[k + 1] n = (3 * C^[k] n + 1) / 2 := by
        rw [Function.iterate_succ_apply', C_odd _ hmodd]
      have hdvd : 2 ∣ (3 * C^[k] n + 1) := by
        rcases hmodd with ⟨t, ht⟩
        exact ⟨3 * t + 2, by omega⟩
      have key : 2 * (C^[k + 1] n + 1) = 2 * (a * 3 ^ (k + 1)) := by
        rw [hCm, Nat.mul_add, Nat.mul_one, Nat.mul_div_cancel' hdvd]
        -- goal: `3 * C^[k] n + 1 + 2 = 2 * (a * 3^(k+1))`
        have hm1 : C^[k] n + 1 = 2 * a * 3 ^ k := by rw [hb_k, ha2]
        have hR : 2 * (a * 3 ^ (k + 1)) = 3 * (2 * a * 3 ^ k) := by
          rw [pow_succ]; ring
        rw [hR, ← hm1]; ring
      exact Nat.eq_of_mul_eq_mul_left (by norm_num) key

/-- **Hercher, Lemma 8.** Let `n` and `k` be positive integers such that
`n, C(n), …, C^{k-1}(n)` are all odd. Then `2^k ∣ n + 1`; in particular
`n ≥ 2^k - 1`. -/
theorem lemma8 (n k : ℕ) (hn : 0 < n) (hk : 0 < k)
    (hodd : ∀ j, j < k → Odd (C^[j] n)) :
    2 ^ k ∣ (n + 1) ∧ 2 ^ k - 1 ≤ n := by
  obtain ⟨a, ha_pos, ha_n, _⟩ := aux k n hodd
  refine ⟨⟨a, by rw [ha_n]; ring⟩, ?_⟩
  have h2k : 2 ^ k ≤ n + 1 := by
    rw [ha_n]
    calc 2 ^ k = 1 * 2 ^ k := by ring
      _ ≤ a * 2 ^ k := by exact Nat.mul_le_mul_right _ ha_pos
  omega

/-- **Hercher, Remark 7 (local form).** If the first `k` iterates of a positive
`n` are all odd, then the reciprocal sum along the odd run is strictly bounded by
`3 / n`. During such a run each iterate grows at least geometrically,
`C^[t] n ≥ (3/2)^t · n`, so the reciprocal sum is dominated by the geometric
series `∑ (2/3)^t / n`, whose infinite value is `3 / n`; strictness comes from
the omitted positive tail. -/
theorem remark7 (n k : ℕ) (hpos : 0 < n) (hodd : ∀ t, t < k → Odd (C^[t] n)) :
    (∑ t ∈ Finset.range k, (1 : ℝ) / (C^[t] n)) < 3 / n := by
  have hnpos_real : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hpos
  -- Geometric lower bound on the iterates along the odd run.
  have hbound : ∀ t, t ≤ k → ((3 : ℝ) / 2) ^ t * n ≤ (C^[t] n : ℝ) := by
    intro t
    induction t with
    | zero => intro _; simp
    | succ s ih =>
      intro hs
      have hs' : s < k := hs
      have ihs := ih (le_of_lt hs')
      have hm_odd : Odd (C^[s] n) := hodd s hs'
      have hnat : 2 * C^[s + 1] n = 3 * C^[s] n + 1 := by
        rw [Function.iterate_succ_apply', C_odd _ hm_odd]
        have hdvd : 2 ∣ (3 * C^[s] n + 1) := by
          rcases hm_odd with ⟨w, hw⟩; exact ⟨3 * w + 2, by omega⟩
        exact Nat.mul_div_cancel' hdvd
      have heq : 2 * (C^[s + 1] n : ℝ) = 3 * (C^[s] n : ℝ) + 1 := by
        exact_mod_cast hnat
      have hexp : ((3 : ℝ) / 2) ^ (s + 1) * n = (3 / 2) * (((3 : ℝ) / 2) ^ s * n) := by
        rw [pow_succ]; ring
      have step1 : (3 / 2) * (((3 : ℝ) / 2) ^ s * n) ≤ (3 / 2) * (C^[s] n : ℝ) :=
        mul_le_mul_of_nonneg_left ihs (by norm_num)
      rw [hexp]
      linarith [heq, step1]
  -- Each odd iterate is positive (as a real number).
  have hpos_iter : ∀ t, t < k → (0 : ℝ) < (C^[t] n : ℝ) := by
    intro t ht
    have ho : Odd (C^[t] n) := hodd t ht
    have hne : C^[t] n ≠ 0 := by
      intro h0
      rw [h0] at ho
      exact (by decide : ¬ Odd 0) ho
    exact_mod_cast Nat.pos_of_ne_zero hne
  -- Termwise: 1 / C^[t] n ≤ (2/3)^t / n.
  have perterm : ∀ t ∈ Finset.range k,
      (1 : ℝ) / (C^[t] n) ≤ ((2 : ℝ) / 3) ^ t / n := by
    intro t ht
    rw [Finset.mem_range] at ht
    have hb := hbound t (le_of_lt ht)
    have hp := hpos_iter t ht
    have hcross : (n : ℝ) ≤ ((2 : ℝ) / 3) ^ t * (C^[t] n : ℝ) := by
      have h1 : ((2 : ℝ) / 3) ^ t * (((3 : ℝ) / 2) ^ t * n)
          ≤ ((2 : ℝ) / 3) ^ t * (C^[t] n : ℝ) :=
        mul_le_mul_of_nonneg_left hb (by positivity)
      have h2 : ((2 : ℝ) / 3) ^ t * (((3 : ℝ) / 2) ^ t * n) = n := by
        rw [← mul_assoc, ← mul_pow]; norm_num
      linarith
    rw [div_le_div_iff₀ hp hnpos_real]
    linarith
  -- The finite geometric series is strictly below its infinite value 3.
  have hgeom_val : (∑ t ∈ Finset.range k, ((2 : ℝ) / 3) ^ t) = 3 - 3 * (2 / 3) ^ k := by
    rw [geom_sum_eq (by norm_num : ((2 : ℝ) / 3) ≠ 1)]
    rw [div_eq_iff (by norm_num : ((2 : ℝ) / 3) - 1 ≠ 0)]
    ring
  have hgeom_lt : (∑ t ∈ Finset.range k, ((2 : ℝ) / 3) ^ t) < 3 := by
    rw [hgeom_val]
    have : (0 : ℝ) < 3 * (2 / 3) ^ k := by positivity
    linarith
  calc ∑ t ∈ Finset.range k, (1 : ℝ) / (C^[t] n)
      ≤ ∑ t ∈ Finset.range k, ((2 : ℝ) / 3) ^ t / n := Finset.sum_le_sum perterm
    _ = (∑ t ∈ Finset.range k, ((2 : ℝ) / 3) ^ t) / n := by rw [← Finset.sum_div]
    _ < 3 / n := by
        rw [div_eq_mul_inv, div_eq_mul_inv]
        exact mul_lt_mul_of_pos_right hgeom_lt (inv_pos.mpr hnpos_real)

/-- On an even input the Collatz operator is exact half. -/
private theorem C_even (m : ℕ) (h : Even m) : C m = m / 2 := by
  unfold C; rw [if_pos (Nat.even_iff.mp h)]

/-- Helper: along an odd run forced by `x + 1 = b * 2^K` with `b` odd, the exact
form of every iterate: `C^[j] x + 1 = b * 3^j * 2^(K-j)` for `j ≤ K`. This is a
self-contained induction mirroring `aux`, but keyed to a fixed leading odd part
`b`, which is what we need for the halved point `(n-1)/2`. -/
private theorem step_formula (K x b : ℕ) (hb : Odd b) (hx : x + 1 = b * 2 ^ K) :
    ∀ j, j ≤ K → C^[j] x + 1 = b * 3 ^ j * 2 ^ (K - j) := by
  intro j
  induction j with
  | zero =>
    intro _
    simpa using hx
  | succ i ih =>
    intro hij
    have hi : i ≤ K := by omega
    have hform : C^[i] x + 1 = b * 3 ^ i * 2 ^ (K - i) := ih hi
    obtain ⟨K1, hK1⟩ : ∃ K1, K - i = K1 + 1 := ⟨K - i - 1, by omega⟩
    have hKi1 : K - (i + 1) = K1 := by omega
    have heven : Even (C^[i] x + 1) := by
      rw [hform, hK1, pow_succ]
      exact ⟨b * 3 ^ i * 2 ^ K1, by ring⟩
    have hodd_i : Odd (C^[i] x) := by
      have h2 : (C^[i] x + 1) % 2 = 0 := Nat.even_iff.mp heven
      rw [Nat.odd_iff]; omega
    have hstep : C^[i + 1] x = (3 * C^[i] x + 1) / 2 := by
      rw [Function.iterate_succ_apply', C_odd _ hodd_i]
    have hdvd : 2 ∣ (3 * C^[i] x + 1) := by
      rcases hodd_i with ⟨t, ht⟩; exact ⟨3 * t + 2, by omega⟩
    have hpow : (2 : ℕ) ^ (K - i) = 2 * 2 ^ (K - (i + 1)) := by
      rw [hK1, hKi1, pow_succ]; ring
    have h2c : 2 * C^[i + 1] x = 3 * C^[i] x + 1 := by
      rw [hstep]; exact Nat.mul_div_cancel' hdvd
    have hL : 3 * (C^[i] x + 1) = 3 * (b * 3 ^ i * 2 ^ (K - i)) := by rw [hform]
    have hR : 2 * (b * 3 ^ (i + 1) * 2 ^ (K - (i + 1))) = 3 * (b * 3 ^ i * 2 ^ (K - i)) := by
      rw [hpow, pow_succ]; ring
    have key : 2 * (C^[i + 1] x + 1) = 2 * (b * 3 ^ (i + 1) * 2 ^ (K - (i + 1))) := by
      rw [hR, ← hL]; omega
    exact Nat.eq_of_mul_eq_mul_left (by norm_num) key

/-- **Hercher, Lemma 9 (local form).** Let `n` be odd with the first `k` iterates
odd and `C^k(n)`, `C^{k+1}(n)` both even. Then two more steps from `n` coincide
with one step fewer from the halved point `(n-1)/2`:
`C^{k+2}(n) = C^{k+1}((n-1)/2)`. -/
theorem lemma9 (n k : ℕ) (hn : Odd n)
    (hrun : ∀ t, t < k → Odd (C^[t] n)) (hkeven : Even (C^[k] n))
    (hl2 : Even (C^[k + 1] n)) :
    C^[k + 2] n = C^[k + 1] ((n - 1) / 2) := by
  -- `C^[0] n = n` is odd, so `k = 0` would contradict `hkeven`; hence `k ≥ 1`.
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := by
    rcases Nat.eq_zero_or_pos k with hk0 | hk1
    · exfalso
      subst hk0
      simp only [Function.iterate_zero_apply] at hkeven
      have h1 := Nat.even_iff.mp hkeven
      have h2 := Nat.odd_iff.mp hn
      omega
    · exact ⟨k - 1, by omega⟩
  obtain ⟨p, hp⟩ := hn
  -- `aux` at `(n, k'+1)`: leading odd part `a` with `n+1 = a·2^(k'+1)`, `C^{k'+1}n+1 = a·3^(k'+1)`.
  obtain ⟨a, ha_pos, ha_n, ha_k⟩ := aux (k' + 1) n hrun
  -- `C^{k'+1} n` even forces `a` odd.
  have haodd : Odd a := by
    rcases Nat.even_or_odd a with he | ho
    · exfalso
      obtain ⟨c, hc⟩ := he
      have hev : Even (C^[k' + 1] n + 1) := by
        rw [ha_k]
        exact ⟨c * 3 ^ (k' + 1), by rw [hc]; ring⟩
      have h1 := Nat.even_iff.mp hev
      have h2 := Nat.even_iff.mp hkeven
      omega
    · exact ho
  have h3odd : Odd ((3 : ℕ) ^ k') := Odd.pow ⟨1, by norm_num⟩
  have hdodd : Odd (a * 3 ^ k') := haodd.mul h3odd
  have hdodd_val : (a * 3 ^ k') % 2 = 1 := Nat.odd_iff.mp hdodd
  have hAk : C^[k' + 1] n + 1 = 3 * (a * 3 ^ k') := by
    rw [ha_k, pow_succ]; ring
  -- The halved point `p = (n-1)/2` has leading odd part `a` at level `k'`.
  have hp1 : p + 1 = a * 2 ^ k' := by
    have h1 : n + 1 = 2 * (a * 2 ^ k') := by rw [ha_n, pow_succ]; ring
    omega
  have hp0 : C^[k'] p + 1 = a * 3 ^ k' := by
    have h0 := step_formula k' p a haodd hp1 k' (le_refl k')
    rw [Nat.sub_self, pow_zero, mul_one] at h0
    exact h0
  -- `C^{k'+1} n` even and `C^{k'+2} n` even pin `a·3^{k'} ≡ 3 (mod 4)`.
  have hAkeven : C^[k' + 1] n % 2 = 0 := Nat.even_iff.mp hkeven
  have hC2 : C^[k' + 2] n = C (C^[k' + 1] n) := Function.iterate_succ_apply' C (k' + 1) n
  have hC2v : C^[k' + 2] n = C^[k' + 1] n / 2 := by
    rw [hC2]; exact C_even _ hkeven
  have hl2c : Even (C^[k' + 2] n) := hl2
  have hl2' : (C^[k' + 1] n / 2) % 2 = 0 := by
    rw [hC2v] at hl2c; exact Nat.even_iff.mp hl2c
  have hd4 : (a * 3 ^ k') % 4 = 3 := by omega
  obtain ⟨s, hs⟩ : ∃ s, a * 3 ^ k' = 4 * s + 3 := ⟨(a * 3 ^ k') / 4, by omega⟩
  have hxval : C^[k' + 1] n = 12 * s + 8 := by omega
  have hpval : C^[k'] p = 4 * s + 2 := by omega
  -- Concrete one-step evaluations of `C`.
  have ce1 : C (12 * s + 8) = 6 * s + 4 := by
    unfold C; rw [if_pos (by omega : (12 * s + 8) % 2 = 0)]; omega
  have ce2 : C (6 * s + 4) = 3 * s + 2 := by
    unfold C; rw [if_pos (by omega : (6 * s + 4) % 2 = 0)]; omega
  have ce3 : C (4 * s + 2) = 2 * s + 1 := by
    unfold C; rw [if_pos (by omega : (4 * s + 2) % 2 = 0)]; omega
  have ce4 : C (2 * s + 1) = 3 * s + 2 := by
    unfold C; rw [if_neg (by omega : ¬ (2 * s + 1) % 2 = 0)]; omega
  -- Two more steps from `n`.
  have L1 : C^[k' + 3] n = C (C^[k' + 2] n) := Function.iterate_succ_apply' C (k' + 2) n
  have L2 : C^[k' + 2] n = C (C^[k' + 1] n) := Function.iterate_succ_apply' C (k' + 1) n
  have lhs : C^[k' + 3] n = 3 * s + 2 := by rw [L1, L2, hxval, ce1, ce2]
  -- Two steps from the halved point `p`.
  have R1 : C^[k' + 2] p = C (C^[k' + 1] p) := Function.iterate_succ_apply' C (k' + 1) p
  have R2 : C^[k' + 1] p = C (C^[k'] p) := Function.iterate_succ_apply' C k' p
  have rhs : C^[k' + 2] p = 3 * s + 2 := by rw [R1, R2, hpval, ce3, ce4]
  have hm : (n - 1) / 2 = p := by omega
  show C^[k' + 3] n = C^[k' + 2] ((n - 1) / 2)
  rw [hm, lhs, rhs]

/-- Helper: `C` preserves positivity. -/
private theorem C_pos {n : ℕ} (hn : 0 < n) : 0 < C n := by
  unfold C
  split <;> omega

/-- Helper: every iterate of `C` from a positive point is positive. -/
private theorem C_iterate_pos {n : ℕ} (hn : 0 < n) : ∀ k, 0 < C^[k] n := by
  intro k
  induction k with
  | zero => simpa using hn
  | succ i ih => rw [Function.iterate_succ_apply']; exact C_pos ih

/-- The o-run terminates: some iterate of `C` from `n` is even. (Consecutive odd
iterates are bounded: k of them force n ≥ 2^k-1 by `lemma8`.) -/
theorem exists_even_iterate (n : ℕ) : ∃ k, Even (C^[k] n) := by
  by_contra h
  have hodd : ∀ k, Odd (C^[k] n) := fun k => Nat.not_even_iff_odd.mp (not_exists.mp h k)
  have hn0 : Odd n := by have := hodd 0; simpa using this
  have hnpos : 0 < n := by rcases hn0 with ⟨m, hm⟩; omega
  have hle : 2 ^ (n + 1) - 1 ≤ n :=
    (lemma8 n (n + 1) hnpos (Nat.succ_pos n) (fun j _ => hodd j)).2
  have hlt : n + 1 < 2 ^ (n + 1) := Nat.lt_two_pow_self
  omega

/-- **Definition 6.** o-run length of `n`: least `k` with `C^[k] n` even. -/
noncomputable def orun (n : ℕ) : ℕ := Nat.find (exists_even_iterate n)

/-- **Definition 6.** `T n = Σ_{t<orun n} 1 / C^t(n)`. -/
noncomputable def T (n : ℕ) : ℝ := ∑ t ∈ Finset.range (orun n), (1 : ℝ) / (C^[t] n)

/-- **Definition 6.** Next local minimum after `n`: odd part of the local maximum `C^[orun n] n`. -/
noncomputable def nextMin (n : ℕ) : ℕ := ordCompl[2] (C^[orun n] n)

/-- Every iterate strictly below the o-run is odd. -/
theorem odd_of_lt_orun (n : ℕ) {t : ℕ} (ht : t < orun n) : Odd (C^[t] n) :=
  Nat.not_even_iff_odd.mp (Nat.find_min (exists_even_iterate n) ht)

/-- `C^[orun n] n` is even (the o-run ends). -/
theorem even_C_orun (n : ℕ) : Even (C^[orun n] n) :=
  Nat.find_spec (exists_even_iterate n)

/-- For odd `n`, the o-run has length ≥ 1. -/
theorem orun_pos {n : ℕ} (hn : Odd n) : 0 < orun n := by
  rw [orun, Nat.find_pos]
  simpa using Nat.not_even_iff_odd.mpr hn

/-- Remark 7 in `T`-language: for odd positive `n`, `T n < 3 / n`. -/
theorem T_lt_three_div {n : ℕ} (hn : Odd n) (hpos : 0 < n) : T n < 3 / n := by
  unfold T
  exact remark7 n (orun n) hpos (fun t ht => odd_of_lt_orun n ht)

/-- The next minimum is odd (odd part of a positive number). -/
theorem nextMin_odd {n : ℕ} (hpos : 0 < n) : Odd (nextMin n) := by
  unfold nextMin
  have hne : C^[orun n] n ≠ 0 := (C_iterate_pos hpos (orun n)).ne'
  have h2 : ¬ 2 ∣ C^[orun n] n / 2 ^ (C^[orun n] n).factorization 2 :=
    Nat.not_dvd_ordCompl Nat.prime_two hne
  exact Nat.not_even_iff_odd.mp (fun he => h2 he.two_dvd)

/-- Sharper form of Remark 7: the reciprocal sum over an odd run of length `k`
is bounded by the exact finite geometric value `(3 - 3·(2/3)^k)/n`. -/
private theorem remark7_sharp (n k : ℕ) (hpos : 0 < n)
    (hodd : ∀ t, t < k → Odd (C^[t] n)) :
    (∑ t ∈ Finset.range k, (1 : ℝ) / (C^[t] n)) ≤ (3 - 3 * (2 / 3) ^ k) / n := by
  have hnpos_real : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hpos
  have hbound : ∀ t, t ≤ k → ((3 : ℝ) / 2) ^ t * n ≤ (C^[t] n : ℝ) := by
    intro t
    induction t with
    | zero => intro _; simp
    | succ s ih =>
      intro hs
      have hs' : s < k := hs
      have ihs := ih (le_of_lt hs')
      have hm_odd : Odd (C^[s] n) := hodd s hs'
      have hnat : 2 * C^[s + 1] n = 3 * C^[s] n + 1 := by
        rw [Function.iterate_succ_apply', C_odd _ hm_odd]
        have hdvd : 2 ∣ (3 * C^[s] n + 1) := by
          rcases hm_odd with ⟨w, hw⟩; exact ⟨3 * w + 2, by omega⟩
        exact Nat.mul_div_cancel' hdvd
      have heq : 2 * (C^[s + 1] n : ℝ) = 3 * (C^[s] n : ℝ) + 1 := by exact_mod_cast hnat
      have hexp : ((3 : ℝ) / 2) ^ (s + 1) * n = (3 / 2) * (((3 : ℝ) / 2) ^ s * n) := by
        rw [pow_succ]; ring
      have step1 : (3 / 2) * (((3 : ℝ) / 2) ^ s * n) ≤ (3 / 2) * (C^[s] n : ℝ) :=
        mul_le_mul_of_nonneg_left ihs (by norm_num)
      rw [hexp]; linarith [heq, step1]
  have hpos_iter : ∀ t, t < k → (0 : ℝ) < (C^[t] n : ℝ) := by
    intro t ht
    have ho : Odd (C^[t] n) := hodd t ht
    have hne : C^[t] n ≠ 0 := by
      intro h0; rw [h0] at ho; exact (by decide : ¬ Odd 0) ho
    exact_mod_cast Nat.pos_of_ne_zero hne
  have perterm : ∀ t ∈ Finset.range k,
      (1 : ℝ) / (C^[t] n) ≤ ((2 : ℝ) / 3) ^ t / n := by
    intro t ht
    rw [Finset.mem_range] at ht
    have hb := hbound t (le_of_lt ht)
    have hp := hpos_iter t ht
    have hcross : (n : ℝ) ≤ ((2 : ℝ) / 3) ^ t * (C^[t] n : ℝ) := by
      have h1 : ((2 : ℝ) / 3) ^ t * (((3 : ℝ) / 2) ^ t * n)
          ≤ ((2 : ℝ) / 3) ^ t * (C^[t] n : ℝ) :=
        mul_le_mul_of_nonneg_left hb (by positivity)
      have h2 : ((2 : ℝ) / 3) ^ t * (((3 : ℝ) / 2) ^ t * n) = n := by
        rw [← mul_assoc, ← mul_pow]; norm_num
      linarith
    rw [div_le_div_iff₀ hp hnpos_real]; linarith
  have hgeom_val : (∑ t ∈ Finset.range k, ((2 : ℝ) / 3) ^ t) = 3 - 3 * (2 / 3) ^ k := by
    rw [geom_sum_eq (by norm_num : ((2 : ℝ) / 3) ≠ 1)]
    rw [div_eq_iff (by norm_num : ((2 : ℝ) / 3) - 1 ≠ 0)]; ring
  calc ∑ t ∈ Finset.range k, (1 : ℝ) / (C^[t] n)
      ≤ ∑ t ∈ Finset.range k, ((2 : ℝ) / 3) ^ t / n := Finset.sum_le_sum perterm
    _ = (∑ t ∈ Finset.range k, ((2 : ℝ) / 3) ^ t) / n := by rw [← Finset.sum_div]
    _ = (3 - 3 * (2 / 3) ^ k) / n := by rw [hgeom_val]

/-- Growth along the odd run: `C^[t] n ≥ (3/2)^t · n` for `t ≤ k`. -/
private theorem run_growth (n k : ℕ) (hodd : ∀ t, t < k → Odd (C^[t] n)) :
    ∀ t, t ≤ k → ((3 : ℝ) / 2) ^ t * n ≤ (C^[t] n : ℝ) := by
  intro t
  induction t with
  | zero => intro _; simp
  | succ s ih =>
    intro hs
    have hs' : s < k := hs
    have ihs := ih (le_of_lt hs')
    have hm_odd : Odd (C^[s] n) := hodd s hs'
    have hnat : 2 * C^[s + 1] n = 3 * C^[s] n + 1 := by
      rw [Function.iterate_succ_apply', C_odd _ hm_odd]
      have hdvd : 2 ∣ (3 * C^[s] n + 1) := by
        rcases hm_odd with ⟨w, hw⟩; exact ⟨3 * w + 2, by omega⟩
      exact Nat.mul_div_cancel' hdvd
    have heq : 2 * (C^[s + 1] n : ℝ) = 3 * (C^[s] n : ℝ) + 1 := by exact_mod_cast hnat
    have hexp : ((3 : ℝ) / 2) ^ (s + 1) * n = (3 / 2) * (((3 : ℝ) / 2) ^ s * n) := by
      rw [pow_succ]; ring
    have step1 : (3 / 2) * (((3 : ℝ) / 2) ^ s * n) ≤ (3 / 2) * (C^[s] n : ℝ) :=
      mul_le_mul_of_nonneg_left ihs (by norm_num)
    rw [hexp]; linarith [heq, step1]

/-- `n` reaches the trivial cycle (enters `1`). -/
def ReachesOne (n : ℕ) : Prop := ∃ k, C^[k] n = 1

/-- If a forward iterate of `n` reaches `1`, so does `n`. -/
theorem reachesOne_of_iterate {n : ℕ} (j : ℕ) (h : ReachesOne (C^[j] n)) : ReachesOne n := by
  obtain ⟨k, hk⟩ := h
  exact ⟨k + j, by rw [Function.iterate_add_apply]; exact hk⟩

/-- `C^[2] 1 = 1`: the point `1` returns to itself after two Collatz steps
(`1 → 2 → 1`). -/
private theorem C_two_one : C^[2] (1 : ℕ) = 1 := by decide

/-- If `x` reaches `1`, so does every forward iterate `C^[j] x` (once `1` is
reached, the orbit visits `1` at every even offset thereafter). -/
private theorem reachesOne_forward {x : ℕ} (j : ℕ) (h : ReachesOne x) :
    ReachesOne (C^[j] x) := by
  obtain ⟨a, ha⟩ := h
  have key : ∀ m, C^[a + 2 * m] x = 1 := by
    intro m
    induction m with
    | zero => simpa using ha
    | succ i ih =>
      have hrw : a + 2 * (i + 1) = 2 + (a + 2 * i) := by ring
      rw [hrw, Function.iterate_add_apply, ih]
      exact C_two_one
  refine ⟨a + j, ?_⟩
  have h2 : a + 2 * j = (a + j) + j := by ring
  have hkey := key j
  rw [h2, Function.iterate_add_apply] at hkey
  exact hkey

/-- Halving: for a positive even seed, the first `v = ν₂(m)` iterates of `C`
just halve, so `C^[t] m = m / 2^t` for `t ≤ v`. -/
private theorem iterate_halving (m : ℕ) (hm : 0 < m) :
    ∀ t, t ≤ m.factorization 2 → C^[t] m = m / 2 ^ t := by
  intro t
  induction t with
  | zero => intro _; simp
  | succ s ih =>
    intro hs
    have ihs := ih (by omega)
    have hdvd : 2 ^ (s + 1) ∣ m :=
      (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hm.ne').mpr hs
    have heven : Even (m / 2 ^ s) := by
      obtain ⟨c, hc⟩ := hdvd
      have hval : m / 2 ^ s = 2 * c := by
        have h2 : m = 2 ^ s * (2 * c) := by rw [hc, pow_succ]; ring
        rw [h2, Nat.mul_div_cancel_left _ (by positivity : 0 < 2 ^ s)]
      exact ⟨c, by omega⟩
    have hstep : C^[s + 1] m = C (m / 2 ^ s) := by
      rw [Function.iterate_succ_apply', ihs]
    have hCe : C (m / 2 ^ s) = (m / 2 ^ s) / 2 := C_even _ heven
    have hdd : (m / 2 ^ s) / 2 = m / 2 ^ (s + 1) := by
      rw [Nat.div_div_eq_div_mul, ← pow_succ]
    rw [hstep, hCe, hdd]

/-- `nextMin n` is a forward iterate of `n`. -/
theorem nextMin_eq_iterate (n : ℕ) : ∃ j, nextMin n = C^[j] n := by
  rcases Nat.eq_zero_or_pos n with hn0 | hnpos
  · subst hn0
    have hz : ∀ i, C^[i] (0 : ℕ) = 0 := by
      intro i
      induction i with
      | zero => rfl
      | succ j ih => rw [Function.iterate_succ_apply', ih]; decide
    refine ⟨0, ?_⟩
    rw [hz 0]
    unfold nextMin
    rw [hz (orun 0)]
    simp
  · have hmpos : 0 < C^[orun n] n := C_iterate_pos hnpos (orun n)
    refine ⟨(C^[orun n] n).factorization 2 + orun n, ?_⟩
    have hhalf : C^[(C^[orun n] n).factorization 2] (C^[orun n] n)
        = C^[orun n] n / 2 ^ (C^[orun n] n).factorization 2 :=
      iterate_halving (C^[orun n] n) hmpos _ (le_refl _)
    have hnm : nextMin n = C^[orun n] n / 2 ^ (C^[orun n] n).factorization 2 := rfl
    rw [hnm, ← hhalf, ← Function.iterate_add_apply]

/-- **Hercher, Lemma 11.** For an odd element `n` of a nontrivial cycle (`¬ ReachesOne n`)
whose members all exceed the verified bound `X0` (encoded by `hbound`: any positive
integer not reaching `1` exceeds `X0` — this is Definition 4), either `T n < (35/18)/X0`,
or `T n + T (nextMin n) < 2·(35/18)/X0`. -/
theorem lemma11 {X0 : ℝ} (hX0 : 0 < X0)
    (hbound : ∀ m : ℕ, 0 < m → ¬ ReachesOne m → X0 < m)
    {n : ℕ} (hn : Odd n) (hnpos : 0 < n) (hncyc : ¬ ReachesOne n) :
    T n < 35 / 18 * (1 / X0) ∨ T n + T (nextMin n) < 2 * (35 / 18) * (1 / X0) := by
  set k := orun n with hk_def
  have hk1 : 1 ≤ k := by rw [hk_def]; exact orun_pos hn
  have hnX0 : X0 < (n : ℝ) := hbound n hnpos hncyc
  have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hnpos
  have hrun : ∀ t, t < k → Odd (C^[t] n) := by
    intro t ht; rw [hk_def] at ht; exact odd_of_lt_orun n ht
  have hMeven : Even (C^[k] n) := by rw [hk_def]; exact even_C_orun n
  have hMpos : 0 < C^[k] n := C_iterate_pos hnpos k
  have hMgrow : ((3 : ℝ) / 2) ^ k * n ≤ (C^[k] n : ℝ) := run_growth n k hrun k (le_refl k)
  -- `T n ≤ (3 - 3(2/3)^k)/n`, in `*(1/n)` form.
  have hTn : T n ≤ (3 - 3 * (2 / 3) ^ k) / n := by
    unfold T; rw [hk_def]; exact remark7_sharp n (orun n) hnpos (fun t ht => odd_of_lt_orun n ht)
  have hTn' : T n ≤ (3 - 3 * ((2 : ℝ) / 3) ^ k) * (1 / (n : ℝ)) := by
    rw [div_eq_mul_one_div] at hTn; exact hTn
  -- common real facts
  have hApos : (0 : ℝ) < 1 / (n : ℝ) := by positivity
  have hAB : (1 : ℝ) / n < 1 / X0 := one_div_lt_one_div_of_lt hX0 hnX0
  have hgG : ((2 : ℝ) / 3) ^ k * ((3 : ℝ) / 2) ^ k = 1 := by rw [← mul_pow]; norm_num
  rcases Nat.lt_or_ge k 3 with hklt | hk3
  · -- Case k ≤ 2: at most two terms, `T n ≤ (5/3)/n`. LEFT.
    have hk2 : k ≤ 2 := by omega
    left
    have hg_lo : (4 : ℝ) / 9 ≤ (2 / 3) ^ k := by
      calc (4 : ℝ) / 9 = (2 / 3) ^ 2 := by norm_num
        _ ≤ (2 / 3) ^ k := pow_le_pow_of_le_one (by norm_num) (by norm_num) hk2
    have qA : (0 : ℝ) ≤ (3 * ((2 : ℝ) / 3) ^ k - 4 / 3) * (1 / (n : ℝ)) :=
      mul_nonneg (by nlinarith [hg_lo]) hApos.le
    have qB : (5 / 3) * (1 / (n : ℝ)) < (5 / 3) * (1 / X0) :=
      mul_lt_mul_of_pos_left hAB (by norm_num)
    have qC : (0 : ℝ) ≤ (5 / 18) * (1 / X0) := by positivity
    linarith [hTn', qA, qB, qC]
  · -- Case k ≥ 3.
    rcases Nat.even_or_odd (C^[k + 1] n) with hev | hodd_k1
    · -- Two or more e-steps: `(n-1)/2` merges into `n`, so `n > 2 X0`. LEFT.
      left
      have hmerge : C^[k + 2] n = C^[k + 1] ((n - 1) / 2) := lemma9 n k hn hrun hMeven hev
      have hhalf_cyc : ¬ ReachesOne ((n - 1) / 2) := by
        intro hr
        have h1 : ReachesOne (C^[k + 1] ((n - 1) / 2)) := reachesOne_forward (k + 1) hr
        rw [← hmerge] at h1
        exact hncyc (reachesOne_of_iterate (k + 2) h1)
      have hne1 : n ≠ 1 := fun h => hncyc ⟨0, by simp [h]⟩
      have hn3 : 3 ≤ n := by rcases hn with ⟨p, hp⟩; omega
      have hhpos : 0 < (n - 1) / 2 := by omega
      have hhX0 : X0 < (((n - 1) / 2 : ℕ) : ℝ) := hbound ((n - 1) / 2) hhpos hhalf_cyc
      have hnat : 2 * ((n - 1) / 2) = n - 1 := by rcases hn with ⟨p, hp⟩; omega
      have hnat2 : (2 : ℝ) * (((n - 1) / 2 : ℕ) : ℝ) = (n : ℝ) - 1 := by
        have hcast : ((2 * ((n - 1) / 2) : ℕ) : ℝ) = ((n - 1 : ℕ) : ℝ) := by rw [hnat]
        rw [Nat.cast_sub (by omega : 1 ≤ n)] at hcast
        push_cast at hcast
        linarith [hcast]
      have hn2X0 : 2 * X0 < (n : ℝ) := by linarith [hhX0, hnat2]
      have hTn3 : T n < 3 / (n : ℝ) := T_lt_three_div hn hnpos
      have hA2 : (1 : ℝ) / n < 1 / (2 * X0) := one_div_lt_one_div_of_lt (by positivity) hn2X0
      have h32 : (3 : ℝ) * (1 / (2 * X0)) = (3 / 2) * (1 / X0) := by field_simp
      have qC : (0 : ℝ) ≤ (8 / 18) * (1 / X0) := by positivity
      have hstep : (3 : ℝ) / n < 35 / 18 * (1 / X0) := by
        rw [div_eq_mul_one_div]
        linarith [hA2, h32, qC]
      linarith [hTn3, hstep]
    · -- Exactly one e-step: `nextMin n = C^[k] n / 2`. RIGHT.
      right
      have hnmodd : Odd (nextMin n) := nextMin_odd hnpos
      have hnmpos : 0 < nextMin n := by rcases hnmodd with ⟨w, hw⟩; omega
      have hnmposR : (0 : ℝ) < (nextMin n : ℝ) := by exact_mod_cast hnmpos
      have hCk1 : C^[k + 1] n = C^[k] n / 2 := by
        rw [Function.iterate_succ_apply', C_even _ hMeven]
      have hq_odd : Odd (C^[k] n / 2) := by rw [← hCk1]; exact hodd_k1
      -- `ν₂(C^[k] n) = 1`.
      have hfac_ge : 1 ≤ (C^[k] n).factorization 2 := by
        rw [← Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hMpos.ne']
        simpa using hMeven.two_dvd
      have hfac_le : (C^[k] n).factorization 2 ≤ 1 := by
        by_contra h
        push_neg at h
        have h4 : (2 : ℕ) ^ 2 ∣ C^[k] n :=
          (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hMpos.ne').mpr h
        obtain ⟨c, hc⟩ := h4
        have : C^[k] n / 2 = 2 * c := by omega
        rw [this] at hq_odd
        exact (Nat.not_odd_iff_even.mpr ⟨c, by ring⟩) hq_odd
      have hfact : (C^[k] n).factorization 2 = 1 := le_antisymm hfac_le hfac_ge
      have hmul : 2 * nextMin n = C^[k] n := by
        have hpc := Nat.ordProj_mul_ordCompl_eq_self (C^[k] n) 2
        rw [hfact, pow_one] at hpc
        have hnm_eq : nextMin n = C^[k] n / 2 := by
          unfold nextMin; rw [← hk_def, hfact, pow_one]
        rw [hnm_eq]; exact hpc
      have hMv1R : 2 * (nextMin n : ℝ) = (C^[k] n : ℝ) := by exact_mod_cast hmul
      have hnm_lb : ((3 : ℝ) / 2) ^ k * n ≤ 2 * (nextMin n : ℝ) := by rw [hMv1R]; exact hMgrow
      have hnm_lb2 : 3 * (n : ℝ) ≤ 6 * ((2 : ℝ) / 3) ^ k * (nextMin n) := by
        have h := mul_le_mul_of_nonneg_left hnm_lb (show (0 : ℝ) ≤ 3 * (2 / 3) ^ k by positivity)
        have e1 : 3 * ((2 : ℝ) / 3) ^ k * (((3 : ℝ) / 2) ^ k * n) = 3 * n := by
          rw [show 3 * ((2 : ℝ) / 3) ^ k * (((3 : ℝ) / 2) ^ k * n)
              = 3 * (((2 : ℝ) / 3) ^ k * ((3 : ℝ) / 2) ^ k) * n by ring, hgG]; ring
        have e2 : 3 * ((2 : ℝ) / 3) ^ k * (2 * (nextMin n : ℝ))
            = 6 * ((2 : ℝ) / 3) ^ k * (nextMin n) := by ring
        rw [e1, e2] at h; exact h
      have hTnm : T (nextMin n) < 3 / (nextMin n : ℝ) := T_lt_three_div hnmodd hnmpos
      have hb : (3 : ℝ) / (nextMin n) ≤ 6 * ((2 : ℝ) / 3) ^ k / n := by
        rw [div_le_div_iff₀ hnmposR hn0]
        linarith [hnm_lb2]
      have hTnm2 : T (nextMin n) < 6 * ((2 : ℝ) / 3) ^ k * (1 / (n : ℝ)) := by
        rw [div_eq_mul_one_div (6 * ((2 : ℝ) / 3) ^ k) (n : ℝ)] at hb
        linarith [hTnm, hb]
      have hg8 : ((2 : ℝ) / 3) ^ k ≤ 8 / 27 := by
        calc ((2 : ℝ) / 3) ^ k ≤ (2 / 3) ^ 3 :=
              pow_le_pow_of_le_one (by norm_num) (by norm_num) hk3
          _ = 8 / 27 := by norm_num
      have p1 : (0 : ℝ) ≤ (8 / 9 - 3 * ((2 : ℝ) / 3) ^ k) * (1 / (n : ℝ)) :=
        mul_nonneg (by nlinarith [hg8]) hApos.le
      have p2 : (35 / 9) * (1 / (n : ℝ)) < (35 / 9) * (1 / X0) :=
        mul_lt_mul_of_pos_left hAB (by norm_num)
      linarith [hTn', hTnm2, p1, p2]

/-- Helper: `nextMin` preserves non-triviality. Since `nextMin x` is a forward
iterate of `x` (`nextMin_eq_iterate`), if `nextMin x` reached `1` then so would
`x` (`reachesOne_of_iterate`); contrapositive gives the claim. -/
private theorem nextMin_reachesOne_free {x : ℕ} (hxc : ¬ ReachesOne x) :
    ¬ ReachesOne (nextMin x) := by
  intro hr
  obtain ⟨j, hj⟩ := nextMin_eq_iterate x
  rw [hj] at hr
  exact hxc (reachesOne_of_iterate j hr)

/-- Helper: `nextMin` of a positive point is positive (it is odd, hence ≥ 1). -/
private theorem nextMin_pos {x : ℕ} (hx : 0 < x) : 0 < nextMin x := by
  rcases nextMin_odd hx with ⟨w, hw⟩; omega

/-- Helper: peel the leading local minimum from a sum over consecutive minima.
`∑_{i<p+1} T (nextMin^[i] x) = T x + ∑_{i<p} T (nextMin^[i] (nextMin x))`. -/
private theorem sum_nextMin_reindex (p x : ℕ) :
    (∑ i ∈ Finset.range (p + 1), T (nextMin^[i] x))
      = T x + ∑ i ∈ Finset.range p, T (nextMin^[i] (nextMin x)) := by
  rw [Finset.sum_range_succ']
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  ring

/-- **Hercher, Lemma 12.** For `m1` consecutive local minima `n, nextMin n, …` of a
nontrivial cycle (all `> X0`), `∑_{i<m1} T (nextMin^[i] n) < (35 m1 + 19)/18 · (1/X0)`. -/
theorem lemma12 {X0 : ℝ} (hX0 : 0 < X0)
    (hbound : ∀ m : ℕ, 0 < m → ¬ ReachesOne m → X0 < m)
    (m1 : ℕ) {n : ℕ} (hn : Odd n) (hnpos : 0 < n) (hncyc : ¬ ReachesOne n) :
    (∑ i ∈ Finset.range m1, T (nextMin^[i] n)) < (35 * m1 + 19) / 18 * (1 / X0) := by
  induction m1 using Nat.strong_induction_on generalizing n hn hnpos hncyc with
  | _ m1 ih =>
    have hc0 : (0 : ℝ) < 1 / X0 := one_div_pos.mpr hX0
    rcases Nat.lt_or_ge m1 2 with hlt2 | hge2
    · -- Base cases `m1 = 0` and `m1 = 1`.
      interval_cases m1
      · -- `m1 = 0`: empty sum, positive RHS.
        simp only [Finset.range_zero, Finset.sum_empty, Nat.cast_zero]
        linarith [hc0]
      · -- `m1 = 1`: single term `T n < 3/n < 3/X0`.
        rw [Finset.sum_range_one, Function.iterate_zero_apply]
        have hnX0 : X0 < (n : ℝ) := hbound n hnpos hncyc
        have hTn : T n < 3 / (n : ℝ) := T_lt_three_div hn hnpos
        have hlt : (1 : ℝ) / n < 1 / X0 := one_div_lt_one_div_of_lt hX0 hnX0
        have hkey : T n < 3 * (1 / X0) := by
          have h3 : (3 : ℝ) / (n : ℝ) = 3 * (1 / n) := by ring
          rw [h3] at hTn
          linarith [mul_lt_mul_of_pos_left hlt (show (0 : ℝ) < 3 by norm_num)]
        calc T n < 3 * (1 / X0) := hkey
          _ = (35 * ((1 : ℕ) : ℝ) + 19) / 18 * (1 / X0) := by push_cast; ring
    · -- `m1 = m2 + 2`: peel one or two minima via Lemma 11 + strong IH.
      obtain ⟨m2, rfl⟩ : ∃ m2, m1 = m2 + 1 + 1 := ⟨m1 - 2, by omega⟩
      have hnm_odd : Odd (nextMin n) := nextMin_odd hnpos
      have hnm_pos : 0 < nextMin n := nextMin_pos hnpos
      have hnm_cyc : ¬ ReachesOne (nextMin n) := nextMin_reachesOne_free hncyc
      have hn2_odd : Odd (nextMin (nextMin n)) := nextMin_odd hnm_pos
      have hn2_pos : 0 < nextMin (nextMin n) := nextMin_pos hnm_pos
      have hn2_cyc : ¬ ReachesOne (nextMin (nextMin n)) := nextMin_reachesOne_free hnm_cyc
      rcases lemma11 hX0 hbound hn hnpos hncyc with hL | hR
      · -- LEFT: `T n < 35/18·(1/X0)`; bound the tail (length `m2+1`) by the IH.
        rw [sum_nextMin_reindex (m2 + 1) n]
        have htail := ih (m2 + 1) (by omega) hnm_odd hnm_pos hnm_cyc
        push_cast at htail
        calc T n + (∑ i ∈ Finset.range (m2 + 1), T (nextMin^[i] (nextMin n)))
            < 35 / 18 * (1 / X0) + (35 * ((m2 : ℝ) + 1) + 19) / 18 * (1 / X0) := by
              linarith [hL, htail]
          _ = (35 * ((m2 + 1 + 1 : ℕ) : ℝ) + 19) / 18 * (1 / X0) := by push_cast; ring
      · -- RIGHT: `T n + T (nextMin n) < 2·(35/18)·(1/X0)`; bound tail (length `m2`) by IH.
        rw [sum_nextMin_reindex (m2 + 1) n, sum_nextMin_reindex m2 (nextMin n)]
        have htail := ih m2 (by omega) hn2_odd hn2_pos hn2_cyc
        calc T n + (T (nextMin n)
              + ∑ i ∈ Finset.range m2, T (nextMin^[i] (nextMin (nextMin n))))
            < 2 * (35 / 18) * (1 / X0) + (35 * (m2 : ℝ) + 19) / 18 * (1 / X0) := by
              linarith [hR, htail]
          _ = (35 * ((m2 + 1 + 1 : ℕ) : ℝ) + 19) / 18 * (1 / X0) := by push_cast; ring

/-- Helper (Cor. 13 support): `T x ≤ (3 - 3(2/3)^{orun x})/x`, in `*(1/x)` form. -/
private theorem Tn_bound {x : ℕ} (hx : Odd x) (hpos : 0 < x) :
    T x ≤ (3 - 3 * ((2:ℝ)/3) ^ (orun x)) * (1 / (x:ℝ)) := by
  have hTn : T x ≤ (3 - 3 * (2/3) ^ (orun x)) / x := by
    unfold T; exact remark7_sharp x (orun x) hpos (fun t ht => odd_of_lt_orun x ht)
  rw [div_eq_mul_one_div] at hTn; exact hTn

/-- Helper (Cor. 13 support): when the step after the local maximum is odd
(`ℓ = 1`), `ν₂(C^{orun x} x) = 1`, so `2 · nextMin x = C^{orun x} x`. This is the
`ℓ = 1` mechanism of Lemma 11, isolated for reuse. -/
private theorem nextMin_double {x : ℕ} (hpos : 0 < x)
    (hl1 : Odd (C^[orun x + 1] x)) : 2 * nextMin x = C^[orun x] x := by
  have hMeven : Even (C^[orun x] x) := even_C_orun x
  have hMpos : 0 < C^[orun x] x := C_iterate_pos hpos (orun x)
  have hCk1 : C^[orun x + 1] x = C^[orun x] x / 2 := by
    rw [Function.iterate_succ_apply', C_even _ hMeven]
  have hq_odd : Odd (C^[orun x] x / 2) := by rw [← hCk1]; exact hl1
  have hfac_ge : 1 ≤ (C^[orun x] x).factorization 2 := by
    rw [← Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hMpos.ne']
    simpa using hMeven.two_dvd
  have hfac_le : (C^[orun x] x).factorization 2 ≤ 1 := by
    by_contra h
    push_neg at h
    have h4 : (2 : ℕ) ^ 2 ∣ C^[orun x] x :=
      (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hMpos.ne').mpr h
    obtain ⟨c, hc⟩ := h4
    have : C^[orun x] x / 2 = 2 * c := by omega
    rw [this] at hq_odd
    exact (Nat.not_odd_iff_even.mpr ⟨c, by ring⟩) hq_odd
  have hfact : (C^[orun x] x).factorization 2 = 1 := le_antisymm hfac_le hfac_ge
  have hpc := Nat.ordProj_mul_ordCompl_eq_self (C^[orun x] x) 2
  rw [hfact, pow_one] at hpc
  have hnm_eq : nextMin x = C^[orun x] x / 2 := by
    unfold nextMin; rw [hfact, pow_one]
  rw [hnm_eq]; exact hpc

/-- Helper (Cor. 13 support): in the `ℓ = 1` case,
`T (nextMin x) < 6(2/3)^{orun x} · (1/x)`. (The `ℓ = 1` branch of Lemma 11.) -/
private theorem Tnm_bound {x : ℕ} (hpos : 0 < x)
    (hl1 : Odd (C^[orun x + 1] x)) :
    T (nextMin x) < 6 * ((2:ℝ)/3) ^ (orun x) * (1 / (x:ℝ)) := by
  have hx0 : (0:ℝ) < (x:ℝ) := by exact_mod_cast hpos
  have hrun : ∀ t, t < orun x → Odd (C^[t] x) := fun t ht => odd_of_lt_orun x ht
  have hMgrow : ((3:ℝ)/2)^(orun x) * x ≤ (C^[orun x] x : ℝ) :=
    run_growth x (orun x) hrun (orun x) (le_refl _)
  have hmul : 2 * nextMin x = C^[orun x] x := nextMin_double hpos hl1
  have hnmodd : Odd (nextMin x) := nextMin_odd hpos
  have hnmpos : 0 < nextMin x := by rcases hnmodd with ⟨w,hw⟩; omega
  have hnmposR : (0:ℝ) < (nextMin x:ℝ) := by exact_mod_cast hnmpos
  have hMv1R : 2 * (nextMin x:ℝ) = (C^[orun x] x:ℝ) := by exact_mod_cast hmul
  have hnm_lb : ((3:ℝ)/2)^(orun x) * x ≤ 2 * (nextMin x:ℝ) := by rw [hMv1R]; exact hMgrow
  have hgG : ((2:ℝ)/3)^(orun x) * ((3:ℝ)/2)^(orun x) = 1 := by rw [← mul_pow]; norm_num
  have hnm_lb2 : 3 * (x:ℝ) ≤ 6 * ((2:ℝ)/3)^(orun x) * (nextMin x) := by
    have h := mul_le_mul_of_nonneg_left hnm_lb (show (0:ℝ) ≤ 3 * (2/3)^(orun x) by positivity)
    have e1 : 3 * ((2:ℝ)/3)^(orun x) * (((3:ℝ)/2)^(orun x) * x) = 3 * x := by
      rw [show 3 * ((2:ℝ)/3)^(orun x) * (((3:ℝ)/2)^(orun x) * x)
          = 3 * (((2:ℝ)/3)^(orun x) * ((3:ℝ)/2)^(orun x)) * x by ring, hgG]; ring
    have e2 : 3 * ((2:ℝ)/3)^(orun x) * (2 * (nextMin x:ℝ))
        = 6 * ((2:ℝ)/3)^(orun x) * (nextMin x) := by ring
    rw [e1, e2] at h; exact h
  have hTnm : T (nextMin x) < 3 / (nextMin x:ℝ) := T_lt_three_div hnmodd hnmpos
  have hb : (3:ℝ)/(nextMin x) ≤ 6 * ((2:ℝ)/3)^(orun x) / x := by
    rw [div_le_div_iff₀ hnmposR hx0]; linarith [hnm_lb2]
  rw [div_eq_mul_one_div (6 * ((2:ℝ)/3)^(orun x)) (x:ℝ)] at hb
  linarith [hTnm, hb]

/-- Helper (Cor. 13 support): the two-term bound in the `ℓ = 1` case,
`T x + T (nextMin x) < (3 + 3(2/3)^{orun x}) · (1/x)`. -/
private theorem two_term_raw {x : ℕ} (hx : Odd x) (hpos : 0 < x)
    (hl1 : Odd (C^[orun x + 1] x)) :
    T x + T (nextMin x) < (3 + 3 * ((2:ℝ)/3) ^ (orun x)) * (1 / (x:ℝ)) := by
  have h1 := Tn_bound hx hpos
  have h2 := Tnm_bound hpos hl1
  have e : (3 - 3*((2:ℝ)/3)^(orun x))*(1/(x:ℝ)) + 6*((2:ℝ)/3)^(orun x)*(1/(x:ℝ))
       = (3 + 3*((2:ℝ)/3)^(orun x))*(1/(x:ℝ)) := by ring
  linarith [h1, h2, e]

/-- Helper (Cor. 13 support): for `orun x ≥ 3` and `ℓ = 1`, the pair bound
`T x + T (nextMin x) < (35/9)·(1/x)`. (Lemma 11's `k ≥ 3, ℓ = 1` constant.) -/
private theorem pair_bound {x : ℕ} (hx : Odd x) (hpos : 0 < x)
    (hk3 : 3 ≤ orun x) (hl1 : Odd (C^[orun x + 1] x)) :
    T x + T (nextMin x) < (35/9) * (1 / (x:ℝ)) := by
  have hx0R : (0:ℝ) < (x:ℝ) := by exact_mod_cast hpos
  have hx0 : (0:ℝ) < 1/(x:ℝ) := one_div_pos.mpr hx0R
  have h := two_term_raw hx hpos hl1
  have hg : ((2:ℝ)/3)^(orun x) ≤ 8/27 := by
    calc ((2:ℝ)/3)^(orun x) ≤ (2/3)^3 :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) hk3
      _ = 8/27 := by norm_num
  have hcoef : 3 + 3*((2:ℝ)/3)^(orun x) ≤ 35/9 := by nlinarith [hg]
  have hle : (3 + 3*((2:ℝ)/3)^(orun x))*(1/(x:ℝ)) ≤ (35/9)*(1/(x:ℝ)) :=
    mul_le_mul_of_nonneg_right hcoef hx0.le
  linarith [h, hle]

/-- Helper (Cor. 13 support): the `k = 3, ℓ = 1` residue identity
`16 · nextMin n = 27 · n + 19` (equivalently `n = 16a+7`, `nextMin n = 27a+13`). -/
private theorem residue_16 {n : ℕ} (hpos : 0 < n)
    (hk3 : orun n = 3) (hl1 : Odd (C^[orun n + 1] n)) :
    16 * nextMin n = 27 * n + 19 := by
  have hrun : ∀ j, j < 3 → Odd (C^[j] n) := by
    intro j hj; exact odd_of_lt_orun n (by rw [hk3]; exact hj)
  obtain ⟨a, ha_pos, ha_n, ha_k⟩ := aux 3 n hrun
  have hmul : 2 * nextMin n = C^[orun n] n := nextMin_double hpos hl1
  rw [hk3] at hmul
  have hn8 : n + 1 = a * 8 := by rw [ha_n]; norm_num
  have hC27 : C^[3] n + 1 = a * 27 := by rw [ha_k]; norm_num
  omega

/-- **Hercher, Corollary 13.** Sharper than Lemma 11: for an odd element `n` of a
nontrivial cycle (members all `> X0`), one of the one/two/three-term averages beats
`97/54 · 1/X0`. -/
theorem cor13 {X0 : ℝ} (hX0 : 0 < X0)
    (hbound : ∀ m : ℕ, 0 < m → ¬ ReachesOne m → X0 < m)
    {n : ℕ} (hn : Odd n) (hnpos : 0 < n) (hncyc : ¬ ReachesOne n) :
    T n < 97 / 54 * (1 / X0)
    ∨ T n + T (nextMin n) < 2 * (97 / 54) * (1 / X0)
    ∨ T n + T (nextMin n) + T (nextMin^[2] n) < 3 * (97 / 54) * (1 / X0) := by
  have hnX0 : X0 < (n:ℝ) := hbound n hnpos hncyc
  have hn0 : (0:ℝ) < (n:ℝ) := by exact_mod_cast hnpos
  have hAB : (1:ℝ)/(n:ℝ) < 1/X0 := one_div_lt_one_div_of_lt hX0 hnX0
  have hApos : (0:ℝ) < 1/(n:ℝ) := one_div_pos.mpr hn0
  have hX0inv : (0:ℝ) < 1/X0 := one_div_pos.mpr hX0
  rcases Nat.lt_or_ge (orun n) 3 with hklt | hk3
  · -- Case `k ≤ 2`: `T n ≤ (5/3)/n < (97/54)/X0`. [1-term]
    left
    have hk2 : orun n ≤ 2 := by omega
    have hTn' := Tn_bound hn hnpos
    have hg_lo : (4:ℝ)/9 ≤ (2/3)^(orun n) := by
      calc (4:ℝ)/9 = (2/3)^2 := by norm_num
        _ ≤ (2/3)^(orun n) := pow_le_pow_of_le_one (by norm_num) (by norm_num) hk2
    have qA : (3 - 3*((2:ℝ)/3)^(orun n)) * (1/(n:ℝ)) ≤ (5/3)*(1/(n:ℝ)) :=
      mul_le_mul_of_nonneg_right (by linarith [hg_lo]) hApos.le
    have qB : (5/3)*(1/(n:ℝ)) < (5/3)*(1/X0) := mul_lt_mul_of_pos_left hAB (by norm_num)
    have qC : (5:ℝ)/3 * (1/X0) ≤ 97/54 * (1/X0) :=
      mul_le_mul_of_nonneg_right (by norm_num) hX0inv.le
    linarith [hTn', qA, qB, qC]
  · rcases Nat.even_or_odd (C^[orun n + 1] n) with hev | hl1
    · -- Case `ℓ ≥ 2`: merge `(n-1)/2` into `n`, so `n > 2X0`, `T n < 3/n < (3/2)/X0`. [1-term]
      left
      have hrun : ∀ t, t < orun n → Odd (C^[t] n) := fun t ht => odd_of_lt_orun n ht
      have hMeven : Even (C^[orun n] n) := even_C_orun n
      have hmerge : C^[orun n + 2] n = C^[orun n + 1] ((n-1)/2) :=
        lemma9 n (orun n) hn hrun hMeven hev
      have hhalf_cyc : ¬ ReachesOne ((n-1)/2) := by
        intro hr
        have h1 : ReachesOne (C^[orun n + 1] ((n-1)/2)) := reachesOne_forward (orun n + 1) hr
        rw [← hmerge] at h1
        exact hncyc (reachesOne_of_iterate (orun n + 2) h1)
      have hne1 : n ≠ 1 := fun h => hncyc ⟨0, by simp [h]⟩
      have hn3 : 3 ≤ n := by rcases hn with ⟨p,hp⟩; omega
      have hhpos : 0 < (n-1)/2 := by omega
      have hhX0 : X0 < (((n-1)/2:ℕ):ℝ) := hbound ((n-1)/2) hhpos hhalf_cyc
      have hnat : 2 * ((n-1)/2) = n - 1 := by rcases hn with ⟨p,hp⟩; omega
      have hnat2 : (2:ℝ) * (((n-1)/2:ℕ):ℝ) = (n:ℝ) - 1 := by
        have hcast : ((2*((n-1)/2):ℕ):ℝ) = ((n-1:ℕ):ℝ) := by rw [hnat]
        rw [Nat.cast_sub (by omega : 1 ≤ n)] at hcast
        push_cast at hcast; linarith [hcast]
      have hn2X0 : 2 * X0 < (n:ℝ) := by linarith [hhX0, hnat2]
      have hTn3 : T n < 3/(n:ℝ) := T_lt_three_div hn hnpos
      have hA2 : (1:ℝ)/n < 1/(2*X0) := one_div_lt_one_div_of_lt (by positivity) hn2X0
      have hstep : (3:ℝ)/n < 97/54*(1/X0) := by
        have e : (3:ℝ)/n = 3*(1/n) := by ring
        have hlt : 3*(1/(n:ℝ)) < 3*(1/(2*X0)) := mul_lt_mul_of_pos_left hA2 (by norm_num)
        have h32 : (3:ℝ)*(1/(2*X0)) = (3/2)*(1/X0) := by field_simp
        have hle : (3/2)*(1/X0) ≤ 97/54*(1/X0) :=
          mul_le_mul_of_nonneg_right (by norm_num) hX0inv.le
        rw [e]; linarith [hlt, h32, hle]
      linarith [hTn3, hstep]
    · -- Case `ℓ = 1`.
      rcases Nat.lt_or_ge (orun n) 4 with hlt4 | hk4
      · -- `k = 3` (delicate).
        have hk3eq : orun n = 3 := by omega
        have hnm_odd : Odd (nextMin n) := nextMin_odd hnpos
        have hnm_pos : 0 < nextMin n := nextMin_pos hnpos
        have hnm_posR : (0:ℝ) < (nextMin n:ℝ) := by exact_mod_cast hnm_pos
        have hnm_cyc : ¬ ReachesOne (nextMin n) := nextMin_reachesOne_free hncyc
        -- `T n ≤ (19/9)/n`.
        have hTn19 : T n ≤ (19/9) * (1/(n:ℝ)) := by
          have h := Tn_bound hn hnpos
          rw [hk3eq] at h
          have e : (3 - 3*((2:ℝ)/3)^3) = 19/9 := by norm_num
          rw [e] at h; exact h
        -- `16 · nextMin n = 27 n + 19`, hence `1/nextMin n ≤ 16/(27 n)`.
        have hres : 16 * nextMin n = 27 * n + 19 := residue_16 hnpos hk3eq hl1
        have hresR : 16 * (nextMin n:ℝ) = 27 * (n:ℝ) + 19 := by exact_mod_cast hres
        have hinv : (1:ℝ)/(nextMin n) ≤ 16/(27*(n:ℝ)) := by
          rw [div_le_div_iff₀ hnm_posR (by positivity)]
          nlinarith [hresR]
        rcases Nat.even_or_odd (C^[orun (nextMin n) + 1] (nextMin n)) with hlp2 | hlp1
        · -- `ℓ' ≥ 2`: merge at `nextMin n`; get `X0 < (nextMin n-1)/2`. [1-term]
          left
          have hrun' : ∀ t, t < orun (nextMin n) → Odd (C^[t] (nextMin n)) :=
            fun t ht => odd_of_lt_orun (nextMin n) ht
          have hMeven' : Even (C^[orun (nextMin n)] (nextMin n)) := even_C_orun (nextMin n)
          have hmerge : C^[orun (nextMin n) + 2] (nextMin n)
              = C^[orun (nextMin n) + 1] ((nextMin n - 1)/2) :=
            lemma9 (nextMin n) (orun (nextMin n)) hnm_odd hrun' hMeven' hlp2
          have hnm_ne1 : nextMin n ≠ 1 := fun h => hnm_cyc ⟨0, by simp [h]⟩
          have hnm3 : 3 ≤ nextMin n := by rcases hnm_odd with ⟨w,hw⟩; omega
          have hmpos'' : 0 < (nextMin n - 1)/2 := by omega
          have hhalf_cyc : ¬ ReachesOne ((nextMin n - 1)/2) := by
            intro hr
            have h1 : ReachesOne (C^[orun (nextMin n) + 1] ((nextMin n - 1)/2)) :=
              reachesOne_forward (orun (nextMin n) + 1) hr
            rw [← hmerge] at h1
            exact hnm_cyc (reachesOne_of_iterate (orun (nextMin n) + 2) h1)
          have hhX0 : X0 < (((nextMin n - 1)/2:ℕ):ℝ) := hbound _ hmpos'' hhalf_cyc
          have hnm_odd2 : nextMin n % 2 = 1 := Nat.odd_iff.mp hnm_odd
          have h32n : 32 * ((nextMin n - 1)/2) = 27 * n + 3 := by omega
          have h32R : (32:ℝ) * (((nextMin n - 1)/2:ℕ):ℝ) = 27*(n:ℝ)+3 := by exact_mod_cast h32n
          have hcase : n = 7 ∨ 14 ≤ n := by omega
          rcases hcase with hn7 | hn14
          · exfalso; apply hncyc; rw [hn7]; exact ⟨11, by decide⟩
          · have hnR14 : (14:ℝ) ≤ (n:ℝ) := by exact_mod_cast hn14
            have h1 : 32 * X0 < 27*(n:ℝ)+3 := by
              have := mul_lt_mul_of_pos_left hhX0 (show (0:ℝ)<32 by norm_num)
              linarith [h32R, this]
            have hkey : X0 < (97/114) * (n:ℝ) := by nlinarith [h1, hnR14]
            have hcross : (19/9)*X0 < (97/54)*(n:ℝ) := by nlinarith [hkey]
            have hfin : (19/9)*(1/(n:ℝ)) < (97/54)*(1/X0) := by
              rw [mul_one_div, mul_one_div, div_lt_div_iff₀ hn0 hX0]
              linarith [hcross]
            linarith [hTn19, hfin]
        · -- `ℓ' = 1`.
          rcases Nat.lt_or_ge (orun (nextMin n)) 3 with hk'le | hk'ge
          · -- `k' ≤ 2`: `T(nextMin n) < (5/3)/nextMin n`; two-term. [2-term]
            right; left
            have hk'2 : orun (nextMin n) ≤ 2 := by omega
            have hTnm5 : T (nextMin n) ≤ (5/3) * (1/(nextMin n:ℝ)) := by
              have h := Tn_bound hnm_odd hnm_pos
              have hg : (4:ℝ)/9 ≤ (2/3)^(orun (nextMin n)) := by
                calc (4:ℝ)/9 = (2/3)^2 := by norm_num
                  _ ≤ _ := pow_le_pow_of_le_one (by norm_num) (by norm_num) hk'2
              have hle : (3 - 3*((2:ℝ)/3)^(orun (nextMin n)))*(1/(nextMin n:ℝ))
                  ≤ (5/3)*(1/(nextMin n:ℝ)) :=
                mul_le_mul_of_nonneg_right (by linarith [hg]) (one_div_pos.mpr hnm_posR).le
              linarith [h, hle]
            have hTnm80 : T (nextMin n) ≤ (80/81)*(1/(n:ℝ)) := by
              have h5 : (5/3)*(1/(nextMin n:ℝ)) ≤ (5/3)*(16/(27*(n:ℝ))) :=
                mul_le_mul_of_nonneg_left hinv (by norm_num)
              have e : (5/3)*(16/(27*(n:ℝ))) = (80/81)*(1/(n:ℝ)) := by ring
              linarith [hTnm5, h5, e]
            have hsum : T n + T (nextMin n) ≤ (251/81)*(1/(n:ℝ)) := by
              have e : (19/9)*(1/(n:ℝ)) + (80/81)*(1/(n:ℝ)) = (251/81)*(1/(n:ℝ)) := by ring
              linarith [hTn19, hTnm80, e]
            have hlt : (251/81)*(1/(n:ℝ)) < 2*(97/54)*(1/X0) := by
              have ha : (251/81)*(1/(n:ℝ)) < (251/81)*(1/X0) :=
                mul_lt_mul_of_pos_left hAB (by norm_num)
              have hb : (251/81)*(1/X0) ≤ 2*(97/54)*(1/X0) :=
                mul_le_mul_of_nonneg_right (by norm_num) hX0inv.le
              linarith
            linarith [hsum, hlt]
          · -- `k' ≥ 3`: `pair_bound` at `nextMin n`; three-term. [3-term]
            right; right
            have hpair := pair_bound hnm_odd hnm_pos hk'ge hlp1
            have hiter : nextMin^[2] n = nextMin (nextMin n) := by
              rw [Function.iterate_succ_apply', Function.iterate_one]
            have hpairb : T (nextMin n) + T (nextMin (nextMin n)) < (35/9)*(16/(27*(n:ℝ))) := by
              have hle : (35/9)*(1/(nextMin n:ℝ)) ≤ (35/9)*(16/(27*(n:ℝ))) :=
                mul_le_mul_of_nonneg_left hinv (by norm_num)
              linarith [hpair, hle]
            have hsum : T n + T (nextMin n) + T (nextMin (nextMin n)) < (1073/243)*(1/(n:ℝ)) := by
              have e560 : (35/9)*(16/(27*(n:ℝ))) = (560/243)*(1/(n:ℝ)) := by ring
              have e : (19/9)*(1/(n:ℝ)) + (560/243)*(1/(n:ℝ)) = (1073/243)*(1/(n:ℝ)) := by ring
              linarith [hTn19, hpairb, e560, e]
            rw [hiter]
            have hlt : (1073/243)*(1/(n:ℝ)) < 3*(97/54)*(1/X0) := by
              have ha : (1073/243)*(1/(n:ℝ)) < (1073/243)*(1/X0) :=
                mul_lt_mul_of_pos_left hAB (by norm_num)
              have hb : (1073/243)*(1/X0) ≤ 3*(97/54)*(1/X0) :=
                mul_le_mul_of_nonneg_right (by norm_num) hX0inv.le
              linarith
            linarith [hsum, hlt]
      · -- `k ≥ 4, ℓ = 1`: `T n + T(nextMin n) < (3 + 3(2/3)^k)/n ≤ (97/27)/n`. [2-term]
        right; left
        have h2 := two_term_raw hn hnpos hl1
        have hg : ((2:ℝ)/3)^(orun n) ≤ 16/81 := by
          calc ((2:ℝ)/3)^(orun n) ≤ (2/3)^4 :=
                pow_le_pow_of_le_one (by norm_num) (by norm_num) hk4
            _ = 16/81 := by norm_num
        have hcoef : 3 + 3*((2:ℝ)/3)^(orun n) ≤ 97/27 := by nlinarith [hg]
        have hbnd : (3+3*((2:ℝ)/3)^(orun n))*(1/(n:ℝ)) ≤ (97/27)*(1/(n:ℝ)) :=
          mul_le_mul_of_nonneg_right hcoef hApos.le
        have hlt : (97/27)*(1/(n:ℝ)) < 2*(97/54)*(1/X0) := by
          have ha : (97/27)*(1/(n:ℝ)) < (97/27)*(1/X0) :=
            mul_lt_mul_of_pos_left hAB (by norm_num)
          have hb : (97/27)*(1/X0) = 2*(97/54)*(1/X0) := by ring
          linarith
        linarith [h2, hbnd, hlt]

/-- **Hercher, Theorem 14.** Sharper packing bound (uses Corollary 13's 3-term grouping):
`∑_{i<m1} T (nextMin^[i] n) < (97 m1 + 73)/54 · (1/X0)`. -/
theorem thm14 {X0 : ℝ} (hX0 : 0 < X0)
    (hbound : ∀ m : ℕ, 0 < m → ¬ ReachesOne m → X0 < m)
    (m1 : ℕ) {n : ℕ} (hn : Odd n) (hnpos : 0 < n) (hncyc : ¬ ReachesOne n) :
    (∑ i ∈ Finset.range m1, T (nextMin^[i] n)) < (97 * m1 + 73) / 54 * (1 / X0) := by
  induction m1 using Nat.strong_induction_on generalizing n hn hnpos hncyc with
  | _ m1 ih =>
    have hc0 : (0 : ℝ) < 1 / X0 := one_div_pos.mpr hX0
    rcases Nat.lt_or_ge m1 3 with hlt3 | hge3
    · -- Base cases `m1 ∈ {0, 1, 2}`.
      interval_cases m1
      · -- `m1 = 0`: empty sum, positive RHS.
        simp only [Finset.range_zero, Finset.sum_empty, Nat.cast_zero, mul_zero, zero_add]
        nlinarith [hc0]
      · -- `m1 = 1`: `T n < 3/n < 3/X0 < (170/54)·(1/X0)`.
        rw [Finset.sum_range_one, Function.iterate_zero_apply]
        have hnX0 : X0 < (n : ℝ) := hbound n hnpos hncyc
        have hTn : T n < 3 / (n : ℝ) := T_lt_three_div hn hnpos
        have hlt : (1 : ℝ) / n < 1 / X0 := one_div_lt_one_div_of_lt hX0 hnX0
        have hkey : T n < 3 * (1 / X0) := by
          have h3 : (3 : ℝ) / (n : ℝ) = 3 * (1 / n) := by ring
          rw [h3] at hTn
          linarith [mul_lt_mul_of_pos_left hlt (show (0 : ℝ) < 3 by norm_num)]
        calc T n < 3 * (1 / X0) := hkey
          _ ≤ (97 * ((1 : ℕ) : ℝ) + 73) / 54 * (1 / X0) := by
              apply mul_le_mul_of_nonneg_right _ hc0.le
              push_cast; norm_num
      · -- `m1 = 2`: Lemma 12 gives `(35·2+19)/18 = 267/54 = (97·2+73)/54`.
        have h := lemma12 hX0 hbound 2 hn hnpos hncyc
        have e : (35 * ((2 : ℕ) : ℝ) + 19) / 18 = (97 * ((2 : ℕ) : ℝ) + 73) / 54 := by
          norm_num
        rw [e] at h
        exact h
    · -- `m1 ≥ 3`: peel 1/2/3 minima via Corollary 13 + strong IH.
      obtain ⟨m2, rfl⟩ : ∃ m2, m1 = m2 + 1 + 1 + 1 := ⟨m1 - 3, by omega⟩
      have hnm_odd : Odd (nextMin n) := nextMin_odd hnpos
      have hnm_pos : 0 < nextMin n := nextMin_pos hnpos
      have hnm_cyc : ¬ ReachesOne (nextMin n) := nextMin_reachesOne_free hncyc
      have hn2_odd : Odd (nextMin (nextMin n)) := nextMin_odd hnm_pos
      have hn2_pos : 0 < nextMin (nextMin n) := nextMin_pos hnm_pos
      have hn2_cyc : ¬ ReachesOne (nextMin (nextMin n)) := nextMin_reachesOne_free hnm_cyc
      have hn3_odd : Odd (nextMin (nextMin (nextMin n))) := nextMin_odd hn2_pos
      have hn3_pos : 0 < nextMin (nextMin (nextMin n)) := nextMin_pos hn2_pos
      have hn3_cyc : ¬ ReachesOne (nextMin (nextMin (nextMin n))) :=
        nextMin_reachesOne_free hn2_cyc
      have hiter2 : nextMin^[2] n = nextMin (nextMin n) := by
        rw [Function.iterate_succ_apply', Function.iterate_one]
      rcases cor13 hX0 hbound hn hnpos hncyc with hL | hM | hR
      · -- Peel 1: `T n < 97/54·(1/X0)`, tail (length `m2+2`) via IH at `nextMin n`.
        rw [sum_nextMin_reindex (m2 + 1 + 1) n]
        have htail := ih (m2 + 1 + 1) (by omega) hnm_odd hnm_pos hnm_cyc
        push_cast at htail
        calc T n + (∑ i ∈ Finset.range (m2 + 1 + 1), T (nextMin^[i] (nextMin n)))
            < 97 / 54 * (1 / X0) + (97 * ((m2 : ℝ) + 1 + 1) + 73) / 54 * (1 / X0) := by
              linarith [hL, htail]
          _ = (97 * ((m2 + 1 + 1 + 1 : ℕ) : ℝ) + 73) / 54 * (1 / X0) := by push_cast; ring
      · -- Peel 2: `T n + T(nextMin n) < 2·(97/54)·(1/X0)`, tail (length `m2+1`) via IH.
        rw [sum_nextMin_reindex (m2 + 1 + 1) n, sum_nextMin_reindex (m2 + 1) (nextMin n)]
        have htail := ih (m2 + 1) (by omega) hn2_odd hn2_pos hn2_cyc
        push_cast at htail
        calc T n + (T (nextMin n)
              + ∑ i ∈ Finset.range (m2 + 1), T (nextMin^[i] (nextMin (nextMin n))))
            < 2 * (97 / 54) * (1 / X0) + (97 * ((m2 : ℝ) + 1) + 73) / 54 * (1 / X0) := by
              linarith [hM, htail]
          _ = (97 * ((m2 + 1 + 1 + 1 : ℕ) : ℝ) + 73) / 54 * (1 / X0) := by push_cast; ring
      · -- Peel 3: three-term bound `< 3·(97/54)·(1/X0)`, tail (length `m2`) via IH.
        rw [hiter2] at hR
        rw [sum_nextMin_reindex (m2 + 1 + 1) n, sum_nextMin_reindex (m2 + 1) (nextMin n),
          sum_nextMin_reindex m2 (nextMin (nextMin n))]
        have htail := ih m2 (by omega) hn3_odd hn3_pos hn3_cyc
        calc T n + (T (nextMin n) + (T (nextMin (nextMin n))
              + ∑ i ∈ Finset.range m2, T (nextMin^[i] (nextMin (nextMin (nextMin n))))))
            < 3 * (97 / 54) * (1 / X0) + (97 * (m2 : ℝ) + 73) / 54 * (1 / X0) := by
              linarith [hR, htail]
          _ = (97 * ((m2 + 1 + 1 + 1 : ℕ) : ℝ) + 73) / 54 * (1 / X0) := by push_cast; ring

/-- **Hercher, Definition 15.** δ := log 3 / log 2 (> 1). -/
noncomputable def δ : ℝ := Real.log 3 / Real.log 2

/-- Product identity underlying Theorem 16. For a finite set `Ω` of positive integers
on which `C` acts as a bijection (closed under `C` and injective on `Ω`), the geometric
constraint `2^(K+L) = ∏_{odd n ∈ Ω} (3 + 1/n)` holds, where `K`, `L` count the odd/even
elements. This is obtained from `∏_{n∈Ω} C n = ∏_{n∈Ω} n` (bijection) after splitting the
Collatz step into its odd (`(3n+1)/2`) and even (`n/2`) branches. -/
private theorem prod_pow_identity (Ω : Finset ℕ) (hpos : ∀ n ∈ Ω, 0 < n)
    (hclosed : ∀ n ∈ Ω, C n ∈ Ω) (hinj : Set.InjOn C Ω) :
    (2 : ℝ) ^ ((Ω.filter (fun n => Odd n)).card + (Ω.filter (fun n => ¬ Odd n)).card)
      = ∏ n ∈ Ω.filter (fun n => Odd n), (3 + 1 / (n : ℝ)) := by
  classical
  set Ωo := Ω.filter (fun n => Odd n) with hΩo
  set Ωe := Ω.filter (fun n => ¬ Odd n) with hΩe
  -- `C` maps `Ω` onto itself: injective self-map of a finite set is a bijection.
  have hsub : Ω.image C ⊆ Ω := by
    intro x hx
    rw [Finset.mem_image] at hx
    obtain ⟨a, ha, rfl⟩ := hx
    exact hclosed a ha
  have hcard : (Ω.image C).card = Ω.card := Finset.card_image_of_injOn hinj
  have himg : Ω.image C = Ω := Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard.symm)
  -- Reindexing: `∏_{n∈Ω} C n = ∏_{n∈Ω} n`.
  have hbij : (∏ n ∈ Ω, (C n : ℝ)) = ∏ n ∈ Ω, (n : ℝ) := by
    have h := Finset.prod_image (f := fun m : ℕ => (m : ℝ)) (g := C) (s := Ω) hinj
    rw [himg] at h
    exact h.symm
  -- Pointwise doubling identities on the two branches.
  have hCodd : ∀ n ∈ Ωo, (2 : ℝ) * (C n : ℝ) = 3 * (n : ℝ) + 1 := by
    intro n hn
    rw [hΩo, Finset.mem_filter] at hn
    have hodd := hn.2
    have hdvd : 2 ∣ (3 * n + 1) := by rcases hodd with ⟨w, hw⟩; exact ⟨3 * w + 2, by omega⟩
    have hnat : 2 * C n = 3 * n + 1 := by rw [C_odd n hodd]; exact Nat.mul_div_cancel' hdvd
    exact_mod_cast hnat
  have hCeven : ∀ n ∈ Ωe, (2 : ℝ) * (C n : ℝ) = (n : ℝ) := by
    intro n hn
    rw [hΩe, Finset.mem_filter] at hn
    have hev : Even n := Nat.not_odd_iff_even.mp hn.2
    have hnat : 2 * C n = n := by rw [C_even n hev]; exact Nat.mul_div_cancel' hev.two_dvd
    exact_mod_cast hnat
  -- Odd branch: `(∏ C n) · 2^K = ∏ (3n+1)`.
  have ho_eq : (∏ n ∈ Ωo, (C n : ℝ)) * (2 : ℝ) ^ Ωo.card = ∏ n ∈ Ωo, (3 * (n : ℝ) + 1) := by
    rw [(Finset.prod_const (2 : ℝ)).symm, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl (fun n hn => by rw [mul_comm (C n : ℝ) 2]; exact hCodd n hn)
  -- Even branch: `(∏ C n) · 2^L = ∏ n`.
  have he_eq : (∏ n ∈ Ωe, (C n : ℝ)) * (2 : ℝ) ^ Ωe.card = ∏ n ∈ Ωe, (n : ℝ) := by
    rw [(Finset.prod_const (2 : ℝ)).symm, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl (fun n hn => by rw [mul_comm (C n : ℝ) 2]; exact hCeven n hn)
  -- Factor the odd numerators: `∏ (3n+1) = (∏ n) · ∏ (3 + 1/n)`.
  have hfact : (∏ n ∈ Ωo, (3 * (n : ℝ) + 1))
      = (∏ n ∈ Ωo, (n : ℝ)) * ∏ n ∈ Ωo, (3 + 1 / (n : ℝ)) := by
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro n hn
    rw [hΩo, Finset.mem_filter] at hn
    have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hpos n hn.1
    have hne : (n : ℝ) ≠ 0 := hn0.ne'
    field_simp
  -- Recombine the two branches.
  have hsplitΩ : (∏ n ∈ Ωo, (n : ℝ)) * (∏ n ∈ Ωe, (n : ℝ)) = ∏ n ∈ Ω, (n : ℝ) := by
    rw [hΩo, hΩe]
    exact Finset.prod_filter_mul_prod_filter_not Ω (fun n => Odd n) (fun n => (n : ℝ))
  have hCsplit : (∏ n ∈ Ω, (C n : ℝ))
      = (∏ n ∈ Ωo, (C n : ℝ)) * (∏ n ∈ Ωe, (C n : ℝ)) := by
    rw [hΩo, hΩe]
    exact (Finset.prod_filter_mul_prod_filter_not Ω (fun n => Odd n) (fun n => (C n : ℝ))).symm
  have hPωpos : (0 : ℝ) < ∏ n ∈ Ω, (n : ℝ) :=
    Finset.prod_pos (fun n hn => by exact_mod_cast hpos n hn)
  have hmain : (∏ n ∈ Ω, (n : ℝ)) * (2 : ℝ) ^ (Ωo.card + Ωe.card)
      = (∏ n ∈ Ω, (n : ℝ)) * ∏ n ∈ Ωo, (3 + 1 / (n : ℝ)) := by
    calc (∏ n ∈ Ω, (n : ℝ)) * (2 : ℝ) ^ (Ωo.card + Ωe.card)
        = (∏ n ∈ Ω, (C n : ℝ)) * (2 : ℝ) ^ (Ωo.card + Ωe.card) := by rw [hbij]
      _ = ((∏ n ∈ Ωo, (C n : ℝ)) * (∏ n ∈ Ωe, (C n : ℝ)))
            * ((2 : ℝ) ^ Ωo.card * (2 : ℝ) ^ Ωe.card) := by rw [hCsplit, pow_add]
      _ = ((∏ n ∈ Ωo, (C n : ℝ)) * (2 : ℝ) ^ Ωo.card)
            * ((∏ n ∈ Ωe, (C n : ℝ)) * (2 : ℝ) ^ Ωe.card) := by ring
      _ = (∏ n ∈ Ωo, (3 * (n : ℝ) + 1)) * (∏ n ∈ Ωe, (n : ℝ)) := by rw [ho_eq, he_eq]
      _ = ((∏ n ∈ Ωo, (n : ℝ)) * ∏ n ∈ Ωo, (3 + 1 / (n : ℝ))) * (∏ n ∈ Ωe, (n : ℝ)) := by
            rw [hfact]
      _ = ((∏ n ∈ Ωo, (n : ℝ)) * (∏ n ∈ Ωe, (n : ℝ))) * ∏ n ∈ Ωo, (3 + 1 / (n : ℝ)) := by ring
      _ = (∏ n ∈ Ω, (n : ℝ)) * ∏ n ∈ Ωo, (3 + 1 / (n : ℝ)) := by rw [hsplitΩ]
  exact mul_left_cancel₀ hPωpos.ne' hmain

/-- **Hercher, Theorem 16.** For a nontrivial Collatz cycle `Ω` (a finite set of positive
integers on which `C` acts bijectively) with `K` odd elements and `L` even elements
(`K ≥ 1`), `δ < (K+L)/K < δ + (∑_{odd n ∈ Ω} 1/n) / (3·K·log 2)`. (The paper writes the
sum as `∑_i T(n_i)`, which equals `∑_{odd n∈Ω} 1/n`.) -/
theorem thm16 (Ω : Finset ℕ) (hpos : ∀ n ∈ Ω, 0 < n)
    (hclosed : ∀ n ∈ Ω, C n ∈ Ω) (hinj : Set.InjOn C Ω)
    (K L : ℕ) (hK : K = (Ω.filter (fun n => Odd n)).card)
    (hL : L = (Ω.filter (fun n => ¬ Odd n)).card) (hKpos : 0 < K) :
    δ < ((K : ℝ) + L) / K ∧
      ((K : ℝ) + L) / K < δ + (∑ n ∈ Ω.filter (fun n => Odd n), (1 : ℝ) / n) / (3 * K * Real.log 2) := by
  classical
  set Ωo := Ω.filter (fun n => Odd n) with hΩo
  set S := ∑ n ∈ Ωo, (1 : ℝ) / (n : ℝ) with hSdef
  -- The geometric identity `2^(K+L) = ∏_{odd n ∈ Ω} (3 + 1/n)`.
  have hident0 := prod_pow_identity Ω hpos hclosed hinj
  rw [← hΩo] at hident0
  rw [← hK, ← hL] at hident0
  -- Basic positivity facts.
  have hKRpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hKpos
  have hane : (K : ℝ) ≠ 0 := hKRpos.ne'
  have hl2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hl3 : (0 : ℝ) < Real.log 3 := Real.log_pos (by norm_num)
  have hl2ne : Real.log 2 ≠ 0 := hl2.ne'
  have hne : Ωo.Nonempty := Finset.card_pos.mp (by rw [← hK]; exact hKpos)
  have hz : ∀ n ∈ Ωo, (0 : ℝ) ≤ 3 + 1 / (n : ℝ) := fun n hn => by positivity
  have hzpos : ∀ n ∈ Ωo, (0 : ℝ) < 3 + 1 / (n : ℝ) := by
    intro n hn
    have hn0 : (0 : ℝ) < (n : ℝ) := by
      rw [hΩo, Finset.mem_filter] at hn; exact_mod_cast hpos n hn.1
    positivity
  have hGpos : (0 : ℝ) < ∏ n ∈ Ωo, (3 + 1 / (n : ℝ)) := Finset.prod_pos hzpos
  have hSnn : (0 : ℝ) ≤ S := by
    rw [hSdef]; exact Finset.sum_nonneg (fun n hn => by positivity)
  have hSpos : (0 : ℝ) < S := by
    rw [hSdef]
    refine Finset.sum_pos (fun n hn => ?_) hne
    have hn0 : (0 : ℝ) < (n : ℝ) := by
      rw [hΩo, Finset.mem_filter] at hn; exact_mod_cast hpos n hn.1
    positivity
  -- Lower bound: each factor exceeds `3`, so `3^K < ∏ (3 + 1/n) = 2^(K+L)`.
  have hlow3 : (3 : ℝ) ^ K < ∏ n ∈ Ωo, (3 + 1 / (n : ℝ)) := by
    have h3 : (∏ _n ∈ Ωo, (3 : ℝ)) = (3 : ℝ) ^ K := by rw [Finset.prod_const, ← hK]
    rw [← h3]
    refine Finset.prod_lt_prod_of_nonempty (fun n hn => by norm_num) (fun n hn => ?_) hne
    have hn0 : (0 : ℝ) < (n : ℝ) := by
      rw [hΩo, Finset.mem_filter] at hn; exact_mod_cast hpos n hn.1
    have : (0 : ℝ) < 1 / (n : ℝ) := by positivity
    linarith
  have hLB : (3 : ℝ) ^ K < (2 : ℝ) ^ (K + L) := by rw [hident0]; exact hlow3
  -- Upper bound via AM–GM: `∏ (3 + 1/n) ≤ (3 + µ)^K` with `µ = S/K`.
  have hw : ∀ n ∈ Ωo, (0 : ℝ) ≤ 1 / (K : ℝ) := fun n hn => by positivity
  have hw' : (∑ _n ∈ Ωo, (1 / (K : ℝ))) = 1 := by
    rw [Finset.sum_const, nsmul_eq_mul, ← hK, mul_one_div, div_self hane]
  have hmean : (∑ n ∈ Ωo, (1 / (K : ℝ)) * (3 + 1 / (n : ℝ))) = 3 + S / (K : ℝ) := by
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← hK, ← hSdef]
    field_simp
  have hprodrpow : (∏ n ∈ Ωo, (3 + 1 / (n : ℝ)) ^ (1 / (K : ℝ)))
      = (∏ n ∈ Ωo, (3 + 1 / (n : ℝ))) ^ (1 / (K : ℝ)) :=
    Real.finset_prod_rpow Ωo (fun n => 3 + 1 / (n : ℝ)) hz (1 / (K : ℝ))
  have hP := Real.geom_mean_le_arith_mean_weighted Ωo (fun _ => 1 / (K : ℝ))
    (fun n => 3 + 1 / (n : ℝ)) hw hw' hz
  have hstep1 : (∏ n ∈ Ωo, (3 + 1 / (n : ℝ))) ^ (1 / (K : ℝ)) ≤ 3 + S / (K : ℝ) := by
    rw [← hprodrpow, ← hmean]; exact hP
  have hbase : (0 : ℝ) ≤ ∏ n ∈ Ωo, (3 + 1 / (n : ℝ)) := hGpos.le
  have hpow := pow_le_pow_left₀ (Real.rpow_nonneg hbase (1 / (K : ℝ))) hstep1 K
  have hsimp : ((∏ n ∈ Ωo, (3 + 1 / (n : ℝ))) ^ (1 / (K : ℝ))) ^ K
      = ∏ n ∈ Ωo, (3 + 1 / (n : ℝ)) := by
    rw [← Real.rpow_natCast ((∏ n ∈ Ωo, (3 + 1 / (n : ℝ))) ^ (1 / (K : ℝ))) K,
        ← Real.rpow_mul hbase, one_div, inv_mul_cancel₀ hane, Real.rpow_one]
  rw [hsimp] at hpow
  have hUB : (2 : ℝ) ^ (K + L) ≤ (3 + S / (K : ℝ)) ^ K := by rw [hident0]; exact hpow
  -- Pass to logarithms.
  have hlogLB : (K : ℝ) * Real.log 3 < ((K : ℝ) + (L : ℝ)) * Real.log 2 := by
    have h := Real.log_lt_log (by positivity) hLB
    rw [Real.log_pow, Real.log_pow] at h
    push_cast at h
    linarith
  have hMpos : (0 : ℝ) < 3 + S / (K : ℝ) := by
    have : (0 : ℝ) ≤ S / (K : ℝ) := div_nonneg hSnn hKRpos.le
    linarith
  have hlogUB : ((K : ℝ) + (L : ℝ)) * Real.log 2 ≤ (K : ℝ) * Real.log (3 + S / (K : ℝ)) := by
    have h := Real.log_le_log (by positivity) hUB
    rw [Real.log_pow, Real.log_pow] at h
    push_cast at h
    linarith
  -- `log(3 + µ) = log 3 + log(1 + µ/3) < log 3 + µ/3`.
  have hlogM : Real.log (3 + S / (K : ℝ)) < Real.log 3 + S / (3 * (K : ℝ)) := by
    have hSK : (0 : ℝ) < S / (3 * (K : ℝ)) := div_pos hSpos (by positivity)
    have hx : (0 : ℝ) < 1 + S / (3 * (K : ℝ)) := by linarith
    have hxne : 1 + S / (3 * (K : ℝ)) ≠ 1 := by intro h; linarith
    have hfac : 3 + S / (K : ℝ) = 3 * (1 + S / (3 * (K : ℝ))) := by field_simp
    rw [hfac, Real.log_mul (by norm_num) hx.ne']
    have hlog1 := Real.log_lt_sub_one_of_pos hx hxne
    linarith
  -- Combine into the sharp two-sided bound before dividing by `K·log 2`.
  have hhigh : ((K : ℝ) + (L : ℝ)) * Real.log 2 < (K : ℝ) * Real.log 3 + S / 3 := by
    have h1 : (K : ℝ) * Real.log (3 + S / (K : ℝ))
        < (K : ℝ) * (Real.log 3 + S / (3 * (K : ℝ))) := mul_lt_mul_of_pos_left hlogM hKRpos
    have h2 : (K : ℝ) * (Real.log 3 + S / (3 * (K : ℝ))) = (K : ℝ) * Real.log 3 + S / 3 := by
      field_simp
    linarith [hlogUB]
  -- Divide through.
  have hδ : δ = Real.log 3 / Real.log 2 := rfl
  refine ⟨?_, ?_⟩
  · rw [hδ, div_lt_div_iff₀ hl2 hKRpos]
    nlinarith [hlogLB]
  · rw [hδ]
    have hden : (0 : ℝ) < (K : ℝ) * Real.log 2 := mul_pos hKRpos hl2
    have hRHS : Real.log 3 / Real.log 2 + S / (3 * (K : ℝ) * Real.log 2)
        = ((K : ℝ) * Real.log 3 + S / 3) / ((K : ℝ) * Real.log 2) := by
      field_simp
    rw [hRHS, div_lt_div_iff₀ hKRpos hden]
    nlinarith [mul_lt_mul_of_pos_left hhigh hKRpos]

/-- Helper: for a positive even `m`, twice its odd part `ordCompl[2] m` is at most `m`
(the `2`-adic valuation is at least `1`). -/
private theorem ordCompl_two_le_half {m : ℕ} (hm : 0 < m) (he : Even m) :
    2 * ordCompl[2] m ≤ m := by
  have hv : 1 ≤ m.factorization 2 := by
    rw [← Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hm.ne']
    simpa using he.two_dvd
  have hproj : 2 ≤ ordProj[2] m := by
    calc (2:ℕ) = 2 ^ 1 := (pow_one 2).symm
      _ ≤ 2 ^ (m.factorization 2) := Nat.pow_le_pow_right (by norm_num) hv
  calc 2 * ordCompl[2] m ≤ ordProj[2] m * ordCompl[2] m :=
        Nat.mul_le_mul_right _ hproj
    _ = m := Nat.ordProj_mul_ordCompl_eq_self m 2

/-- **Hercher, Lemma 20.** For an odd `n > 3`, the next local minimum satisfies
`nextMin n < n ^ δ` (real rpow). (In the paper `n = n_i > X0 > 3`; the bound holds
for any odd `n > 3`.) -/
theorem lemma20 {n : ℕ} (hn : Odd n) (hn3 : 3 < n) :
    (nextMin n : ℝ) < (n : ℝ) ^ δ := by
  -- The three rpow constants for `δ = log 3 / log 2`.
  have hδeq : δ = Real.log 3 / Real.log 2 := rfl
  have hl2ne : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have two_rpow_delta : (2:ℝ) ^ δ = 3 := by
    rw [hδeq, Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 2)]
    rw [show Real.log 2 * (Real.log 3 / Real.log 2) = Real.log 3 by field_simp]
    exact Real.exp_log (by norm_num)
  have hδ1 : (1:ℝ) ≤ δ := by
    rw [hδeq, le_div_iff₀ (Real.log_pos (by norm_num)), one_mul]
    exact Real.log_le_log (by norm_num) (by norm_num)
  have hlog4 : (2:ℝ) * Real.log 2 = Real.log 4 := by
    rw [show (4:ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; ring
  have hδ2 : δ ≤ 2 := by
    rw [hδeq, div_le_iff₀ (Real.log_pos (by norm_num)), hlog4]
    exact Real.log_le_log (by norm_num) (by norm_num)
  -- Basic positivity.
  have hnpos : 0 < n := by omega
  have hn0 : (0:ℝ) < (n:ℝ) := by exact_mod_cast hnpos
  have hnne : (n:ℝ) ≠ 0 := hn0.ne'
  have hn4 : (4:ℝ) ≤ (n:ℝ) := by exact_mod_cast (show 4 ≤ n by omega)
  -- The o-run data.
  have hrun : ∀ j, j < orun n → Odd (C^[j] n) := fun j hj => odd_of_lt_orun n hj
  obtain ⟨a, ha_pos, ha_n, ha_k⟩ := aux (orun n) n hrun
  have hMpos : 0 < C^[orun n] n := C_iterate_pos hnpos (orun n)
  have hMeven : Even (C^[orun n] n) := even_C_orun n
  -- `2 · nextMin n ≤ C^[orun n] n` (odd part ≤ half of the even local maximum).
  have hnm_nat : 2 * nextMin n ≤ C^[orun n] n := by
    unfold nextMin
    exact ordCompl_two_le_half hMpos hMeven
  -- Casts to ℝ.
  have ha1 : (1:ℝ) ≤ (a:ℝ) := by exact_mod_cast ha_pos
  have hnp1 : (n:ℝ) + 1 = (a:ℝ) * (2:ℝ) ^ (orun n) := by exact_mod_cast ha_n
  have hCR : (C^[orun n] n : ℝ) + 1 = (a:ℝ) * (3:ℝ) ^ (orun n) := by exact_mod_cast ha_k
  have hnm_R : 2 * (nextMin n : ℝ) ≤ (C^[orun n] n : ℝ) := by exact_mod_cast hnm_nat
  -- KEY: `(2^k)^δ = 3^k` from `2^δ = 3`.
  have h3k : ((2:ℝ) ^ (orun n)) ^ δ = (3:ℝ) ^ (orun n) := by
    rw [← Real.rpow_natCast (2:ℝ) (orun n), ← Real.rpow_mul (by norm_num),
        mul_comm _ δ, Real.rpow_mul (by norm_num), two_rpow_delta, Real.rpow_natCast]
  -- `a ≤ a^δ` for `a ≥ 1`, `δ ≥ 1`.
  have haδ : (a:ℝ) ≤ (a:ℝ) ^ δ := by
    calc (a:ℝ) = (a:ℝ) ^ (1:ℝ) := (Real.rpow_one _).symm
      _ ≤ (a:ℝ) ^ δ := Real.rpow_le_rpow_of_exponent_le ha1 hδ1
  -- `a · 3^k ≤ (n+1)^δ`.
  have hchain : (a:ℝ) * (3:ℝ) ^ (orun n) ≤ ((n:ℝ) + 1) ^ δ := by
    rw [← h3k]
    calc (a:ℝ) * ((2:ℝ) ^ (orun n)) ^ δ
        ≤ (a:ℝ) ^ δ * ((2:ℝ) ^ (orun n)) ^ δ :=
          mul_le_mul_of_nonneg_right haδ (Real.rpow_nonneg (by positivity) δ)
      _ = ((a:ℝ) * (2:ℝ) ^ (orun n)) ^ δ :=
          (Real.mul_rpow (by positivity) (by positivity)).symm
      _ = ((n:ℝ) + 1) ^ δ := by rw [← hnp1]
  -- `(n+1)^δ ≤ 2 · n^δ`.
  have hlast : ((n:ℝ) + 1) ^ δ ≤ 2 * (n:ℝ) ^ δ := by
    have hfac : (n:ℝ) + 1 = (1 + 1 / (n:ℝ)) * (n:ℝ) := by field_simp
    have hsplit : ((n:ℝ) + 1) ^ δ = (1 + 1 / (n:ℝ)) ^ δ * (n:ℝ) ^ δ := by
      rw [hfac, Real.mul_rpow (by positivity) (by positivity)]
    have hbase1 : (1:ℝ) ≤ 1 + 1 / (n:ℝ) := by
      have : (0:ℝ) ≤ 1 / (n:ℝ) := by positivity
      linarith
    have hpow2 : (1 + 1 / (n:ℝ)) ^ δ ≤ (1 + 1 / (n:ℝ)) ^ (2:ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hbase1 hδ2
    have hpow2n : (1 + 1 / (n:ℝ)) ^ (2:ℝ) = (1 + 1 / (n:ℝ)) * (1 + 1 / (n:ℝ)) := by
      rw [show (2:ℝ) = ((2:ℕ):ℝ) by norm_num, Real.rpow_natCast]; ring
    have htpos : (0:ℝ) ≤ 1 / (n:ℝ) := by positivity
    have htle : 1 / (n:ℝ) ≤ 1 / 4 := by
      rw [div_le_div_iff₀ hn0 (by norm_num)]; linarith [hn4]
    have hle2 : (1 + 1 / (n:ℝ)) * (1 + 1 / (n:ℝ)) ≤ 2 := by
      nlinarith [htpos, htle, mul_nonneg htpos (sub_nonneg.mpr htle)]
    have hrpowle2 : (1 + 1 / (n:ℝ)) ^ δ ≤ 2 := by
      calc (1 + 1 / (n:ℝ)) ^ δ ≤ (1 + 1 / (n:ℝ)) ^ (2:ℝ) := hpow2
        _ = (1 + 1 / (n:ℝ)) * (1 + 1 / (n:ℝ)) := hpow2n
        _ ≤ 2 := hle2
    rw [hsplit]
    exact mul_le_mul_of_nonneg_right hrpowle2 (Real.rpow_nonneg hn0.le δ)
  -- Finish: `2·nextMin ≤ C = a·3^k - 1 < a·3^k ≤ (n+1)^δ ≤ 2·n^δ`.
  linarith [hnm_R, hCR, hchain, hlast]

/-- Corollary 17 core: for a period-`m` cycle of minima (`nextMin^[m] n = n`), the total
`∑_{i<m} T(nextMin^[i] n) ≤ 97 m / 54 · (1/X0)` — the t→∞ average of Theorem 14. -/
theorem sum_T_period_bound {X0 : ℝ} (hX0 : 0 < X0)
    (hbound : ∀ m : ℕ, 0 < m → ¬ ReachesOne m → X0 < m)
    {n : ℕ} (hn : Odd n) (hnpos : 0 < n) (hncyc : ¬ ReachesOne n)
    (m : ℕ) (hm : 0 < m) (hper : nextMin^[m] n = n) :
    (∑ i ∈ Finset.range m, T (nextMin^[i] n)) ≤ 97 * m / 54 * (1 / X0) := by
  set S := ∑ i ∈ Finset.range m, T (nextMin^[i] n) with hS
  -- Block periodicity: `nextMin^[t·m] n = n` for all `t`.
  have hper_mul : ∀ t, nextMin^[t * m] n = n := by
    intro t
    induction t with
    | zero => simp
    | succ s ih =>
      have hsplit : (s + 1) * m = s * m + m := by ring
      rw [hsplit, Function.iterate_add_apply, hper, ih]
  -- The sum over `t` periods equals `t · S`.
  have sum_period : ∀ t : ℕ,
      (∑ i ∈ Finset.range (t * m), T (nextMin^[i] n)) = (t : ℝ) * S := by
    intro t
    induction t with
    | zero => simp
    | succ s ih =>
      have hsplit : (s + 1) * m = s * m + m := by ring
      rw [hsplit, Finset.sum_range_add, ih]
      have hblock : (∑ i ∈ Finset.range m, T (nextMin^[s * m + i] n)) = S := by
        rw [hS]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        have hcomm : s * m + i = i + s * m := by ring
        rw [hcomm, Function.iterate_add_apply, hper_mul s]
      rw [hblock]; push_cast; ring
  -- Conclude by letting `t → ∞`: for each `ε > 0`, `S < 97 m/54·(1/X0) + ε`.
  have hX0ne : X0 ≠ 0 := hX0.ne'
  apply le_of_forall_pos_lt_add
  intro ε hε
  have hεne : ε ≠ 0 := hε.ne'
  obtain ⟨t, ht⟩ := exists_nat_gt (73 * (1 / X0) / (54 * ε))
  have hcpos : (0 : ℝ) < 73 * (1 / X0) / (54 * ε) := by positivity
  have htR : (0 : ℝ) < (t : ℝ) := lt_trans hcpos ht
  -- Theorem 14 at `m1 = t·m`, rewritten via `sum_period`.
  have hthm := thm14 hX0 hbound (t * m) hn hnpos hncyc
  rw [sum_period t] at hthm
  push_cast at hthm
  -- `hthm : ↑t · S < (97·(↑t·↑m) + 73)/54 · (1/X0)`; split the RHS.
  have hsplitR : (97 * ((t : ℝ) * (m : ℝ)) + 73) / 54 * (1 / X0)
      = 97 * ((t : ℝ) * (m : ℝ)) / 54 * (1 / X0) + 73 / 54 * (1 / X0) := by ring
  rw [hsplitR] at hthm
  -- Tail term `73/54·(1/X0) ≤ ↑t·ε` for the chosen `t`.
  have hteps : 73 / 54 * (1 / X0) ≤ (t : ℝ) * ε := by
    have hmul := mul_lt_mul_of_pos_right ht hε
    have e : 73 * (1 / X0) / (54 * ε) * ε = 73 / 54 * (1 / X0) := by
      field_simp
    linarith [hmul, e]
  -- Multiply the target by `↑t` and cancel.
  have eq2 : (t : ℝ) * (97 * (m : ℝ) / 54 * (1 / X0) + ε)
      = 97 * ((t : ℝ) * (m : ℝ)) / 54 * (1 / X0) + (t : ℝ) * ε := by ring
  have hfin : (t : ℝ) * S < (t : ℝ) * (97 * (m : ℝ) / 54 * (1 / X0) + ε) := by
    rw [eq2]; linarith [hthm, hteps]
  exact lt_of_mul_lt_mul_left hfin htR.le

/-! ### GLOBAL ↔ MINIMA BRIDGE (Part B1: the orbit is a bijective `C`-set) -/

/-- The forward orbit of `n₁` up to length `p`, as a `Finset ℕ`. -/
def cycleOrbit (n1 p : ℕ) : Finset ℕ := (Finset.range p).image (fun j => C^[j] n1)

/-- Membership in the orbit unfolds to a bounded iterate witness. -/
theorem mem_cycleOrbit {n1 p x : ℕ} :
    x ∈ cycleOrbit n1 p ↔ ∃ j, j < p ∧ C^[j] n1 = x := by
  unfold cycleOrbit
  rw [Finset.mem_image]
  constructor
  · rintro ⟨j, hj, rfl⟩; exact ⟨j, Finset.mem_range.mp hj, rfl⟩
  · rintro ⟨j, hj, rfl⟩; exact ⟨j, Finset.mem_range.mpr hj, rfl⟩

/-- **(B1a)** Positivity: every orbit element of a positive seed is positive. -/
theorem cycleOrbit_pos {n1 p : ℕ} (hn1 : 0 < n1) :
    ∀ x ∈ cycleOrbit n1 p, 0 < x := by
  intro x hx
  rw [mem_cycleOrbit] at hx
  obtain ⟨j, _, rfl⟩ := hx
  exact C_iterate_pos hn1 j

/-- **(B1b)** Closure: on a `p`-cycle (`C^[p] n₁ = n₁`, `p ≥ 1`) the orbit is closed
under `C`. If `x = C^[j] n₁` with `j+1 < p` the successor stays in range; if `j+1 = p`
the successor is `C^[p] n₁ = n₁ = C^[0] n₁`. -/
theorem cycleOrbit_closed {n1 p : ℕ} (hp : 0 < p) (hcyc : C^[p] n1 = n1) :
    ∀ x ∈ cycleOrbit n1 p, C x ∈ cycleOrbit n1 p := by
  intro x hx
  rw [mem_cycleOrbit] at hx
  obtain ⟨j, hj, rfl⟩ := hx
  rw [mem_cycleOrbit]
  rcases Nat.lt_or_ge (j + 1) p with hlt | hge
  · exact ⟨j + 1, hlt, by rw [Function.iterate_succ_apply']⟩
  · have hjp : j + 1 = p := by omega
    refine ⟨0, hp, ?_⟩
    have hstep : C (C^[j] n1) = n1 := by
      have h : C^[j + 1] n1 = C (C^[j] n1) := Function.iterate_succ_apply' C j n1
      rw [← h, hjp, hcyc]
    exact hstep.symm

/-- **(B1c)** `C` maps the orbit into itself (set form of closure). -/
theorem cycleOrbit_mapsTo {n1 p : ℕ} (hp : 0 < p) (hcyc : C^[p] n1 = n1) :
    Set.MapsTo C (cycleOrbit n1 p) (cycleOrbit n1 p) :=
  fun x hx => cycleOrbit_closed hp hcyc x hx

/-- **(B1d)** `C` is surjective from the orbit onto itself: every `C^[j] n₁` is `C` of
its predecessor (using `C^[p] n₁ = n₁` to supply a predecessor for `j = 0`). -/
theorem cycleOrbit_surjOn {n1 p : ℕ} (hp : 0 < p) (hcyc : C^[p] n1 = n1) :
    Set.SurjOn C (cycleOrbit n1 p) (cycleOrbit n1 p) := by
  intro y hy
  rw [Finset.mem_coe, mem_cycleOrbit] at hy
  obtain ⟨j, hj, rfl⟩ := hy
  rcases Nat.eq_zero_or_pos j with hj0 | hjpos
  · subst hj0
    refine ⟨C^[p - 1] n1, ?_, ?_⟩
    · rw [Finset.mem_coe, mem_cycleOrbit]; exact ⟨p - 1, by omega, rfl⟩
    · rw [Function.iterate_zero_apply,
        show C (C^[p - 1] n1) = C^[(p - 1) + 1] n1 from
          (Function.iterate_succ_apply' C (p - 1) n1).symm,
        show (p - 1) + 1 = p by omega, hcyc]
  · refine ⟨C^[j - 1] n1, ?_, ?_⟩
    · rw [Finset.mem_coe, mem_cycleOrbit]; exact ⟨j - 1, by omega, rfl⟩
    · rw [show C (C^[j - 1] n1) = C^[(j - 1) + 1] n1 from
          (Function.iterate_succ_apply' C (j - 1) n1).symm,
        show (j - 1) + 1 = j by omega]

/-- **(B1e) INJECTIVITY.** `C` is injective on the orbit of a `p`-cycle. Although `C` is
not injective on `ℕ`, on a cycle it is a surjective self-map of a finite set, hence a
bijection (`Finset.injOn_of_surjOn_of_card_le` with equal cardinalities). -/
theorem cycleOrbit_injOn {n1 p : ℕ} (hp : 0 < p) (hcyc : C^[p] n1 = n1) :
    Set.InjOn C (cycleOrbit n1 p) :=
  Finset.injOn_of_surjOn_of_card_le C (cycleOrbit_mapsTo hp hcyc)
    (cycleOrbit_surjOn hp hcyc) (le_refl _)

/-- **(B1) Bridge corollary — Theorem 16 applies to any nontrivial `p`-cycle.**
For odd positive `n₁` on a `p`-cycle (`C^[p] n₁ = n₁`, `p ≥ 1`), the orbit `Ω` is a
finite set of positive integers on which `C` acts bijectively, so `thm16` yields the
two-sided bound on `(K+L)/K` with `K`,`L` the odd/even element counts. -/
theorem thm16_of_cycle {n1 p : ℕ} (hn1 : Odd n1) (hn1pos : 0 < n1)
    (hp : 0 < p) (hcyc : C^[p] n1 = n1) :
    let Ω := cycleOrbit n1 p
    let K := (Ω.filter (fun n => Odd n)).card
    let L := (Ω.filter (fun n => ¬ Odd n)).card
    δ < ((K : ℝ) + L) / K ∧
      ((K : ℝ) + L) / K
        < δ + (∑ n ∈ Ω.filter (fun n => Odd n), (1 : ℝ) / n) / (3 * K * Real.log 2) := by
  intro Ω K L
  have hn1mem : n1 ∈ Ω := by rw [mem_cycleOrbit]; exact ⟨0, hp, rfl⟩
  have hKpos : 0 < K := by
    apply Finset.card_pos.mpr
    exact ⟨n1, Finset.mem_filter.mpr ⟨hn1mem, hn1⟩⟩
  exact thm16 Ω (cycleOrbit_pos hn1pos) (cycleOrbit_closed hp hcyc)
    (cycleOrbit_injOn hp hcyc) K L rfl rfl hKpos

/-! ### GLOBAL ↔ MINIMA BRIDGE (Part B2 building blocks: block segmentation) -/

/-- Block length of a local minimum `n`: the number of Collatz steps from `n` to the
next local minimum `nextMin n`. It is the o-run length `orun n` (odd steps up to the
local maximum `C^[orun n] n`) plus the `2`-adic valuation of that maximum (the e-run of
halvings down to the odd part). -/
noncomputable def blockLen (n : ℕ) : ℕ := orun n + (C^[orun n] n).factorization 2

/-- **(B2-i)** The next minimum is reached after exactly `blockLen n` Collatz steps:
`nextMin n = C^[blockLen n] n`. -/
theorem nextMin_eq_blockLen_iterate {n : ℕ} (hn : 0 < n) :
    nextMin n = C^[blockLen n] n := by
  have hmpos : 0 < C^[orun n] n := C_iterate_pos hn (orun n)
  have hhalf : C^[(C^[orun n] n).factorization 2] (C^[orun n] n)
      = C^[orun n] n / 2 ^ (C^[orun n] n).factorization 2 :=
    iterate_halving (C^[orun n] n) hmpos _ (le_refl _)
  unfold blockLen nextMin
  rw [show orun n + (C^[orun n] n).factorization 2
        = (C^[orun n] n).factorization 2 + orun n from Nat.add_comm _ _,
      Function.iterate_add_apply, hhalf]

/-- **(B2-ii)** The o-run occupies offsets `[0, orun n)` (all odd, by `odd_of_lt_orun`);
the e-run occupies offsets `[orun n, blockLen n)`, and every such iterate is even.
Concretely for `s < ν₂(C^[orun n] n)`, `C^[orun n + s] n = C^[orun n] n / 2^s` is even. -/
theorem erun_even {n : ℕ} (hn : 0 < n) {s : ℕ}
    (hs : s < (C^[orun n] n).factorization 2) :
    Even (C^[orun n + s] n) := by
  have hmpos : 0 < C^[orun n] n := C_iterate_pos hn (orun n)
  have hhalf : C^[s] (C^[orun n] n) = C^[orun n] n / 2 ^ s :=
    iterate_halving (C^[orun n] n) hmpos s (le_of_lt hs)
  have hval : C^[orun n + s] n = C^[orun n] n / 2 ^ s := by
    rw [show orun n + s = s + orun n from Nat.add_comm _ _, Function.iterate_add_apply, hhalf]
  -- `2^(s+1) ∣ C^[orun n] n`, so the quotient by `2^s` is even.
  have hdvd : 2 ^ (s + 1) ∣ C^[orun n] n :=
    (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hmpos.ne').mpr hs
  obtain ⟨c, hc⟩ := hdvd
  have hq : C^[orun n] n / 2 ^ s = 2 * c := by
    have h2 : C^[orun n] n = 2 ^ s * (2 * c) := by rw [hc, pow_succ]; ring
    rw [h2, Nat.mul_div_cancel_left _ (by positivity : 0 < 2 ^ s)]
  rw [hval, hq]
  exact ⟨c, by ring⟩

/-- **(B2-iii)** Positivity of block length for odd (positive) `n`: at least the o-run is
nonempty (`orun n ≥ 1`), so `blockLen n ≥ 1`. -/
theorem blockLen_pos {n : ℕ} (hn : Odd n) : 0 < blockLen n := by
  unfold blockLen
  have := orun_pos hn
  omega

/-- Positivity is preserved along the minima iteration. -/
theorem nextMin_iterate_pos {n : ℕ} (hn : 0 < n) : ∀ i, 0 < nextMin^[i] n := by
  intro i
  induction i with
  | zero => simpa using hn
  | succ j ih => rw [Function.iterate_succ_apply']; exact nextMin_pos ih

/-- Block-start offset: the Collatz-step offset at which the `i`-th local minimum
`nextMin^[i] n₁` occurs, i.e. `∑_{i'<i} blockLen (nextMin^[i'] n₁)`. -/
noncomputable def blockStart (n1 : ℕ) : ℕ → ℕ
  | 0 => 0
  | i + 1 => blockStart n1 i + blockLen (nextMin^[i] n1)

/-- **(B2-G1)** The block-start offset lands exactly on the `i`-th minimum:
`C^[blockStart n₁ i] n₁ = nextMin^[i] n₁`. This is the spine of the trajectory
decomposition: consecutive blocks concatenate the Collatz orbit from one minimum to the
next. -/
theorem C_blockStart_eq_nextMin_iterate {n1 : ℕ} (hn1 : 0 < n1) :
    ∀ i, C^[blockStart n1 i] n1 = nextMin^[i] n1 := by
  intro i
  induction i with
  | zero => simp [blockStart]
  | succ j ih =>
    have hposj : 0 < nextMin^[j] n1 := nextMin_iterate_pos hn1 j
    rw [blockStart,
      show blockStart n1 j + blockLen (nextMin^[j] n1)
        = blockLen (nextMin^[j] n1) + blockStart n1 j from Nat.add_comm _ _,
      Function.iterate_add_apply, ih, ← nextMin_eq_blockLen_iterate hposj,
      Function.iterate_succ_apply']

/-- **(B2-G2)** For a minima-period `m` (`nextMin^[m] n₁ = n₁`), the total block length
`blockStart n₁ m` is a full Collatz period: `C^[blockStart n₁ m] n₁ = n₁`. This links the
minima period to the full cycle length `p`, so the orbit `cycleOrbit n₁ (blockStart n₁ m)`
is exactly the cycle. -/
theorem C_blockStart_period {n1 m : ℕ} (hn1 : 0 < n1) (hper : nextMin^[m] n1 = n1) :
    C^[blockStart n1 m] n1 = n1 := by
  rw [C_blockStart_eq_nextMin_iterate hn1 m, hper]

end CollatzHercher

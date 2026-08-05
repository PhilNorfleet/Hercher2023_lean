import Mathlib

/-!
# Foundations for continued-fraction best approximation (layer G2)

Convergent interleaving / parity-monotonicity for the regular continued fraction
`GenContFract.of v` of a real (more generally an element of a `LinearOrderedField`
that is `Archimedean` + `FloorRing`).

Mathlib provides the determinant identity (`SimpContFract.determinant`), the
denominator monotonicity (`GenContFract.of_den_mono`), the error bound
(`GenContFract.abs_sub_convs_le`), and convergence (`GenContFract.of_convergence`),
but NOT the interleaving structure of the convergents.  This file supplies it.
-/

open GenContFract
open GenContFract (of)

set_option autoImplicit false

namespace CFBestApprox

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [FloorRing K]

/-- The denominators of the regular continued fraction are monotone.  Repackaging of
`GenContFract.of_den_mono`. -/
theorem dens_monotone (v : K) : Monotone (of v).dens :=
  monotone_nat_of_le_succ (fun _ => of_den_mono)

/-- All denominators of the regular continued fraction of `v` are strictly positive
(`Bₙ ≥ B₀ = 1`). -/
theorem dens_pos (v : K) (n : ℕ) : 0 < (of v).dens n := by
  have h : (of v).dens 0 ≤ (of v).dens n := dens_monotone v (Nat.zero_le n)
  rw [zeroth_den_eq_one] at h
  linarith

/-- **One-step convergent difference.**  For a non-terminated index, consecutive
convergents differ by `(-1)^n / (Bₙ · Bₙ₊₁)`, the sign alternating with parity.
This is the determinant identity divided through by `Bₙ · Bₙ₊₁`. -/
theorem convs_succ_sub (v : K) {n : ℕ} (h : ¬(of v).TerminatedAt n) :
    (of v).convs (n + 1) - (of v).convs n
      = (-1) ^ n / ((of v).dens n * (of v).dens (n + 1)) := by
  have hd0 : 0 < (of v).dens n := dens_pos v n
  have hd1 : 0 < (of v).dens (n + 1) := dens_pos v (n + 1)
  have det : (of v).nums n * (of v).dens (n + 1) - (of v).dens n * (of v).nums (n + 1)
      = (-1) ^ (n + 1) := (SimpContFract.of v).determinant h
  rw [conv_eq_num_div_den, conv_eq_num_div_den]
  rw [div_sub_div _ _ (ne_of_gt hd1) (ne_of_gt hd0)]
  rw [div_eq_div_iff (by positivity) (by positivity)]
  linear_combination (-(of v).dens n * (of v).dens (n + 1)) * det

omit [LinearOrder K] [IsStrictOrderedRing K] [FloorRing K] in
/-- Helper: `(-1)^n · (-1)^n = 1`. -/
private theorem neg_one_pow_sq (n : ℕ) : ((-1 : K)) ^ n * (-1) ^ n = 1 := by
  rw [← mul_pow]; norm_num

omit [LinearOrder K] [IsStrictOrderedRing K] [FloorRing K] in
/-- Helper: `(-1)^n · (-1)^(n+1) = -1`. -/
private theorem neg_one_pow_mul_succ (n : ℕ) : ((-1 : K)) ^ n * (-1) ^ (n + 1) = -1 := by
  rw [pow_succ, ← mul_assoc, neg_one_pow_sq]; ring

/-- **Two-step convergent sign (the interleaving core).**  For every `n`,
`(-1)^n · (Bₙ₊₂-convergent − Bₙ-convergent) ≥ 0`.  Concretely: even-indexed convergents
increase two-at-a-time (`n` even ⇒ factor `+1`) and odd-indexed convergents decrease
(`n` odd ⇒ factor `-1`).  Handles terminating and non-terminating cases uniformly. -/
theorem two_step_sign (v : K) (n : ℕ) :
    0 ≤ (-1) ^ n * ((of v).convs (n + 2) - (of v).convs n) := by
  by_cases hn : (of v).TerminatedAt n
  · -- terminated: convergents are constant from `n` on
    rw [convs_stable_of_terminated (by lia) hn, sub_self, mul_zero]
  · -- non-terminated at n: one-step formula at n
    have hstep_n : (of v).convs (n + 1) - (of v).convs n
        = (-1) ^ n / ((of v).dens n * (of v).dens (n + 1)) := convs_succ_sub v hn
    have hd0 : 0 < (of v).dens n := dens_pos v n
    have hd1 : 0 < (of v).dens (n + 1) := dens_pos v (n + 1)
    have hd2 : 0 < (of v).dens (n + 2) := dens_pos v (n + 2)
    by_cases hn1 : (of v).TerminatedAt (n + 1)
    · -- terminated at n+1: convs(n+2) = convs(n+1)
      have heq : (of v).convs (n + 2) = (of v).convs (n + 1) :=
        convs_stable_of_terminated (by lia) hn1
      rw [heq, hstep_n, mul_div_assoc', neg_one_pow_sq]
      positivity
    · -- both non-terminated: combine the two one-step formulas
      have hstep_n1 : (of v).convs (n + 2) - (of v).convs (n + 1)
          = (-1) ^ (n + 1) / ((of v).dens (n + 1) * (of v).dens (n + 2)) :=
        convs_succ_sub v hn1
      -- the key reciprocal inequality: 1/(Bₙ Bₙ₊₁) ≥ 1/(Bₙ₊₁ Bₙ₊₂)
      have hmono : (of v).dens n ≤ (of v).dens (n + 2) := dens_monotone v (by lia)
      have hD1 : (0 : K) < (of v).dens n * (of v).dens (n + 1) := by positivity
      have hD2 : (0 : K) < (of v).dens (n + 1) * (of v).dens (n + 2) := by positivity
      have hDle : (of v).dens n * (of v).dens (n + 1)
          ≤ (of v).dens (n + 1) * (of v).dens (n + 2) := by
        calc (of v).dens n * (of v).dens (n + 1)
            = (of v).dens (n + 1) * (of v).dens n := by ring
          _ ≤ (of v).dens (n + 1) * (of v).dens (n + 2) := by
                apply mul_le_mul_of_nonneg_left hmono (le_of_lt hd1)
      have hrecip : 1 / ((of v).dens (n + 1) * (of v).dens (n + 2))
          ≤ 1 / ((of v).dens n * (of v).dens (n + 1)) :=
        one_div_le_one_div_of_le hD1 hDle
      -- express the two-step difference explicitly
      have hval : (-1) ^ n * ((of v).convs (n + 2) - (of v).convs n)
          = 1 / ((of v).dens n * (of v).dens (n + 1))
            - 1 / ((of v).dens (n + 1) * (of v).dens (n + 2)) := by
        have hsplit : (of v).convs (n + 2) - (of v).convs n
            = ((of v).convs (n + 2) - (of v).convs (n + 1))
              + ((of v).convs (n + 1) - (of v).convs n) := by ring
        rw [hsplit, hstep_n1, hstep_n, mul_add, mul_div_assoc', mul_div_assoc',
          neg_one_pow_mul_succ, neg_one_pow_sq]
        ring
      rw [hval]; linarith [hrecip]

/-- **Even convergents increase.** `A₂ₖ/B₂ₖ ≤ A₂ₖ₊₂/B₂ₖ₊₂`. -/
theorem convs_even_le (v : K) (k : ℕ) :
    (of v).convs (2 * k) ≤ (of v).convs (2 * k + 2) := by
  have h := two_step_sign v (2 * k)
  have hs : ((-1 : K)) ^ (2 * k) = 1 := by rw [pow_mul]; norm_num
  rw [hs, one_mul] at h
  linarith

/-- **Odd convergents decrease.** `A₂ₖ₊₃/B₂ₖ₊₃ ≤ A₂ₖ₊₁/B₂ₖ₊₁`. -/
theorem convs_odd_ge (v : K) (k : ℕ) :
    (of v).convs (2 * k + 3) ≤ (of v).convs (2 * k + 1) := by
  have h := two_step_sign v (2 * k + 1)
  have hs : ((-1 : K)) ^ (2 * k + 1) = -1 := by rw [pow_succ, pow_mul]; norm_num
  rw [hs] at h
  have : (2 * k + 1) + 2 = 2 * k + 3 := by ring
  rw [this] at h
  linarith

/-- The even-indexed convergents form a monotone (non-decreasing) sequence. -/
theorem monotone_convs_even (v : K) : Monotone (fun k => (of v).convs (2 * k)) :=
  monotone_nat_of_le_succ (fun k => by
    have := convs_even_le v k
    simpa [Nat.mul_succ] using this)

/-- The odd-indexed convergents form an antitone (non-increasing) sequence. -/
theorem antitone_convs_odd (v : K) : Antitone (fun k => (of v).convs (2 * k + 1)) :=
  antitone_nat_of_succ_le (fun k => by
    have := convs_odd_ge v k
    have e : 2 * (k + 1) + 1 = 2 * k + 3 := by ring
    simpa [e] using this)

section Value

variable [Archimedean K] [TopologicalSpace K] [OrderTopology K]

open Filter Topology

/-- The subsequence index maps `k ↦ 2k` and `k ↦ 2k+1` tend to infinity. -/
private theorem tendsto_two_mul : Tendsto (fun k : ℕ => 2 * k) atTop atTop :=
  tendsto_atTop_mono (f := fun k => k) (fun k => by lia) tendsto_id

private theorem tendsto_two_mul_add_one : Tendsto (fun k : ℕ => 2 * k + 1) atTop atTop :=
  tendsto_atTop_mono (f := fun k => k) (fun k => by lia) tendsto_id

/-- The even-indexed convergents converge to `v`. -/
theorem tendsto_convs_even (v : K) :
    Tendsto (fun k => (of v).convs (2 * k)) atTop (𝓝 v) :=
  (of_convergence v).comp tendsto_two_mul

/-- The odd-indexed convergents converge to `v`. -/
theorem tendsto_convs_odd (v : K) :
    Tendsto (fun k => (of v).convs (2 * k + 1)) atTop (𝓝 v) :=
  (of_convergence v).comp tendsto_two_mul_add_one

/-- **Even convergents lie below the value.** `A₂ₖ/B₂ₖ ≤ v`. -/
theorem convs_even_le_val (v : K) (k : ℕ) : (of v).convs (2 * k) ≤ v :=
  (monotone_convs_even v).ge_of_tendsto (tendsto_convs_even v) k

/-- **Odd convergents lie above the value.** `v ≤ A₂ₖ₊₁/B₂ₖ₊₁`. -/
theorem val_le_convs_odd (v : K) (k : ℕ) : v ≤ (of v).convs (2 * k + 1) :=
  (antitone_convs_odd v).le_of_tendsto (tendsto_convs_odd v) k

/-- **The interleaving sandwich.** `A₂ₖ/B₂ₖ ≤ v ≤ A₂ₖ₊₁/B₂ₖ₊₁` for all `k`. -/
theorem convs_even_le_val_le_convs_odd (v : K) (k j : ℕ) :
    (of v).convs (2 * k) ≤ v ∧ v ≤ (of v).convs (2 * j + 1) :=
  ⟨convs_even_le_val v k, val_le_convs_odd v j⟩

end Value

/-!
## Layer G3 — the denominator recurrence and lower bound

The regular continued fraction of `v` has all partial numerators equal to `1`
(`of_partNum_eq_one_and_exists_int_partDen_eq`), so the general continuant
recurrence `dens_recurrence` specialises to the classical two-term recurrence
`Bₙ₊₂ = aₙ₊₁·Bₙ₊₁ + Bₙ`.  From it we read off the denominator lower bound that
feeds Hercher's Lemma 22.
-/

omit [IsStrictOrderedRing K] in
/-- **Exact denominator recurrence.**  If the `(n+1)`-st partial denominator (partial
quotient `aₙ₊₁`) of `of v` equals `b`, then `Bₙ₊₂ = b·Bₙ₊₁ + Bₙ`.  This is the classical
recurrence `qₖ = aₖ·qₖ₋₁ + qₖ₋₂` for the regular continued fraction. -/
theorem dens_succ_succ_eq (v : K) {n : ℕ} {b : K}
    (h : (of v).partDens.get? (n + 1) = some b) :
    (of v).dens (n + 2) = b * (of v).dens (n + 1) + (of v).dens n := by
  obtain ⟨gp, hs, hb⟩ := exists_s_b_of_partDen h
  obtain ⟨ha, _⟩ := of_partNum_eq_one_and_exists_int_partDen_eq hs
  have hrec : (of v).dens (n + 2) = gp.b * (of v).dens (n + 1) + gp.a * (of v).dens n :=
    dens_recurrence hs rfl rfl
  rw [hrec, ha, hb, one_mul]

omit [IsStrictOrderedRing K] in
/-- **Numerator recurrence.**  The companion of `dens_succ_succ_eq` for the numerators:
`Aₙ₊₂ = b·Aₙ₊₁ + Aₙ`. -/
theorem nums_succ_succ_eq (v : K) {n : ℕ} {b : K}
    (h : (of v).partDens.get? (n + 1) = some b) :
    (of v).nums (n + 2) = b * (of v).nums (n + 1) + (of v).nums n := by
  obtain ⟨gp, hs, hb⟩ := exists_s_b_of_partDen h
  obtain ⟨ha, _⟩ := of_partNum_eq_one_and_exists_int_partDen_eq hs
  have hrec : (of v).nums (n + 2) = gp.b * (of v).nums (n + 1) + gp.a * (of v).nums n :=
    nums_recurrence hs rfl rfl
  rw [hrec, ha, hb, one_mul]

/-- **Denominator lower bound (G3).**  If the `(n+1)`-st partial quotient of `of v` is at
least `c`, then `Bₙ₊₂ ≥ c·Bₙ₊₁ + Bₙ`.  Together with `dens_monotone` this is exactly the
inequality `q_k ≥ c·q_{k-1} + q_{k-2}` used to lower-bound denominators of rationals whose
`k`-th partial quotient is bounded below. -/
theorem dens_succ_succ_ge (v : K) {n : ℕ} {b c : K}
    (h : (of v).partDens.get? (n + 1) = some b) (hc : c ≤ b) :
    c * (of v).dens (n + 1) + (of v).dens n ≤ (of v).dens (n + 2) := by
  rw [dens_succ_succ_eq v h]
  have hd1 : (0 : K) ≤ (of v).dens (n + 1) := le_of_lt (dens_pos v (n + 1))
  have : c * (of v).dens (n + 1) ≤ b * (of v).dens (n + 1) :=
    mul_le_mul_of_nonneg_right hc hd1
  linarith

/-!
## Layer G2-in-the-last-quotient — the Möbius/mediant monotonicity core

Fixing a prefix of partial quotients determines continuants `pₖ₋₁, pₖ₋₂, qₖ₋₁, qₖ₋₂` with
`pₖ₋₁·qₖ₋₂ − pₖ₋₂·qₖ₋₁ = ±1` (the determinant identity).  The value of the continued
fraction with free last quotient `t` is the linear-fractional map
`t ↦ (t·pₖ₋₁ + pₖ₋₂)/(t·qₖ₋₁ + qₖ₋₂)`.  We prove it is strictly monotone on `t ≥ 1`, with
direction fixed by the sign of the determinant.  This is the mechanism behind the
convergent interleaving, now isolated as a reusable statement about a fixed prefix.

(The connection of these abstract continuants to `(of v).nums`/`(of v).dens` at a given
index is the determinant identity `SimpContFract.determinant`; wiring the free-parameter
map to `of` requires the squash/`convs'` bridge and is left to a later layer.)
-/

omit [FloorRing K] in
/-- **Linear-fractional monotonicity, determinant `+1`.**  For `q₁ > 0`, `q₂ ≥ 0` and
`p₁·q₂ − p₂·q₁ = 1`, the map `t ↦ (t·p₁ + p₂)/(t·q₁ + q₂)` is strictly increasing for
`t ≥ 1`.  With `(p₁,q₁) = (Aₖ₋₁,Bₖ₋₁)`, `(p₂,q₂) = (Aₖ₋₂,Bₖ₋₂)` this is the even-prefix
case (`k` even ⇒ determinant `+1`). -/
theorem linFrac_strictMonoOn (p1 p2 q1 q2 : K)
    (hq1 : 0 < q1) (hq2 : 0 ≤ q2) (hdet : p1 * q2 - p2 * q1 = 1) :
    StrictMonoOn (fun t => (t * p1 + p2) / (t * q1 + q2)) (Set.Ici (1 : K)) := by
  intro s hs t ht hst
  simp only [Set.mem_Ici] at hs ht
  have hds : 0 < s * q1 + q2 := by nlinarith
  have hdt : 0 < t * q1 + q2 := by nlinarith
  rw [div_lt_div_iff₀ hds hdt]
  have key : (t * p1 + p2) * (s * q1 + q2) - (s * p1 + p2) * (t * q1 + q2)
      = (t - s) * (p1 * q2 - p2 * q1) := by ring
  rw [hdet, mul_one] at key
  nlinarith [key, sub_pos.mpr hst]

omit [FloorRing K] in
/-- **Linear-fractional monotonicity, determinant `−1`.**  For `q₁ > 0`, `q₂ ≥ 0` and
`p₁·q₂ − p₂·q₁ = −1`, the map `t ↦ (t·p₁ + p₂)/(t·q₁ + q₂)` is strictly decreasing for
`t ≥ 1`.  This is the odd-prefix case (`k` odd ⇒ determinant `−1`). -/
theorem linFrac_strictAntiOn (p1 p2 q1 q2 : K)
    (hq1 : 0 < q1) (hq2 : 0 ≤ q2) (hdet : p1 * q2 - p2 * q1 = -1) :
    StrictAntiOn (fun t => (t * p1 + p2) / (t * q1 + q2)) (Set.Ici (1 : K)) := by
  intro s hs t ht hst
  simp only [Set.mem_Ici] at hs ht
  have hds : 0 < s * q1 + q2 := by nlinarith
  have hdt : 0 < t * q1 + q2 := by nlinarith
  rw [div_lt_div_iff₀ hdt hds]
  have key : (t * p1 + p2) * (s * q1 + q2) - (s * p1 + p2) * (t * q1 + q2)
      = (t - s) * (p1 * q2 - p2 * q1) := by ring
  rw [hdet] at key
  nlinarith [key, sub_pos.mpr hst]

/-!
## Layer G1 — locally constant leading partial quotient (base case `a₀`)

The full G1 statement (all of the first `k` partial quotients are constant across an
interval whose endpoints share them) is proved by induction along the Gauss map
`x ↦ (Int.fract x)⁻¹`, using `convs'_succ` and the monotonicity above.  Here we establish
the base case `k = 1`: the leading term `a₀ = (of x).h = ⌊x⌋` is constant on any interval
whose endpoints agree on it.  The inductive step is left to a later layer.
-/

omit [IsStrictOrderedRing K] in
/-- **Leading partial quotient is locally constant (G1, base case).**  If `α` and `β` have
the same head `(of α).h = (of β).h` (equivalently `⌊α⌋ = ⌊β⌋`), then every `x ∈ [α,β]` has
the same head.  This is the `k = 1` case of "the first `k` partial quotients are determined
across an interval whose endpoints share them". -/
theorem of_h_eq_of_mem_Icc {α β x : K} (hx : x ∈ Set.Icc α β)
    (h : (of α).h = (of β).h) : (of x).h = (of α).h := by
  have hαβ : ⌊α⌋ = ⌊β⌋ := by
    rw [of_h_eq_floor, of_h_eq_floor] at h; exact_mod_cast h
  have hfloor : ⌊x⌋ = ⌊α⌋ := by
    have h1 := Int.floor_le_floor hx.1
    have h2 := Int.floor_le_floor hx.2
    omega
  rw [of_h_eq_floor, of_h_eq_floor, hfloor]

/-!
## Layer G1 — locally constant partial-quotient prefix (the inductive step)

We now lift the base case to the full statement: if `α` and `β` share their head
`(of α).h = (of β).h` and their first `k` partial denominators
`(of α).partDens.get? i = (of β).partDens.get? i` for `i < k`, then **every** point of the
(unordered) interval `[α,β]` shares the same head and the same first `k` partial denominators.

The proof is induction along the **Gauss map** `G(x) = (Int.fract x)⁻¹`.  The two Mathlib
translation lemmas `of_s_succ` and `of_s_head` give the digit shift `aₙ₊₁(x) = aₙ(G x)`
(with `a₀` handled separately), and `G` maps the unordered interval `[α,β]` to `[Gα,Gβ]`
(orientation is irrelevant for the *unordered* interval, which is why `Set.uIcc` is the right
carrier — the Gauss map is orientation-reversing on a floor-level interval).
-/

/-- **Digit shift along the Gauss map.**  The `(n+1)`-st partial denominator of `of v`
equals the `n`-th partial denominator of `of (Int.fract v)⁻¹` (the Gauss image).  This is
`GenContFract.of_s_succ` transported through `partDens = s.map (·.b)`. -/
theorem partDens_get?_succ (v : K) (n : ℕ) :
    (of v).partDens.get? (n + 1) = (of (Int.fract v)⁻¹).partDens.get? n := by
  unfold GenContFract.partDens
  rw [Stream'.Seq.map_get?, Stream'.Seq.map_get?, of_s_succ]

omit [IsStrictOrderedRing K] in
/-- **Leading digit as the Gauss head.**  For a non-integer `v` (`Int.fract v ≠ 0`), the
`0`-th partial denominator `a₁ = ⌊(Int.fract v)⁻¹⌋` is exactly the head of the Gauss image
`of (Int.fract v)⁻¹`.  This is the `a₀ ↔ a₁`-boundary companion of `partDens_get?_succ`. -/
theorem partDens_get?_zero {v : K} (hv : Int.fract v ≠ 0) :
    (of v).partDens.get? 0 = some ((of (Int.fract v)⁻¹).h) := by
  have hs : (of v).s.get? 0 = some ⟨1, (⌊(Int.fract v)⁻¹⌋ : K)⟩ := of_s_head hv
  rw [partDen_eq_s_b hs, of_h_eq_floor]

omit [IsStrictOrderedRing K] in
/-- **Integer values terminate immediately.**  If `Int.fract v = 0` (i.e. `v ∈ ℤ`) then
`of v` has no `0`-th partial denominator. -/
theorem partDens_get?_zero_none {v : K} (hv : Int.fract v = 0) :
    (of v).partDens.get? 0 = none := by
  rw [partDen_none_iff_s_none]
  have h0 : IntFractPair.stream v 0 = some (IntFractPair.of v) := IntFractPair.stream_zero v
  have hfr : (IntFractPair.of v).fr = 0 := by simp [IntFractPair.of, hv]
  have h1 : IntFractPair.stream v 1 = none := IntFractPair.stream_eq_none_of_fr_eq_zero h0 hfr
  exact (of_terminatedAt_n_iff_succ_nth_intFractPair_stream_eq_none (v := v) (n := 0)).mpr h1

omit [IsStrictOrderedRing K] in
/-- **Leading partial quotient locally constant on the unordered interval.**  The `Set.uIcc`
strengthening of `of_h_eq_of_mem_Icc` (no ordering assumption on `α, β`). -/
theorem of_h_eq_of_mem_uIcc {α β x : K} (hx : x ∈ Set.uIcc α β)
    (h : (of α).h = (of β).h) : (of x).h = (of α).h := by
  have hαβ : ⌊α⌋ = ⌊β⌋ := by rw [of_h_eq_floor, of_h_eq_floor] at h; exact_mod_cast h
  rw [Set.uIcc_eq_union] at hx
  rw [of_h_eq_floor, of_h_eq_floor]
  rcases hx with hx | hx <;>
  · have h1 := Int.floor_le_floor hx.1
    have h2 := Int.floor_le_floor hx.2
    congr 1; omega

/-- **The Gauss map transports the unordered interval.**  On a floor-level interval
(`⌊α⌋ = ⌊β⌋`) with non-integer endpoints, `x ∈ [α,β]` is non-integer too and its Gauss
image `(Int.fract x)⁻¹` lies in `[Gα, Gβ]`.  `Int.fract` is a translation (hence monotone)
on the common-floor interval and `(·)⁻¹` is antitone on the positive fractional parts; the
unordered interval `Set.uIcc` absorbs the orientation reversal. -/
theorem gauss_mem {α β x : K} (hfl : ⌊α⌋ = ⌊β⌋) (ha : Int.fract α ≠ 0) (hb : Int.fract β ≠ 0)
    (hx : x ∈ Set.uIcc α β) :
    Int.fract x ≠ 0 ∧ (Int.fract x)⁻¹ ∈ Set.uIcc (Int.fract α)⁻¹ (Int.fract β)⁻¹ := by
  have hfx : ⌊x⌋ = ⌊α⌋ := by
    rw [Set.uIcc_eq_union] at hx
    rcases hx with h | h <;>
    · have h1 := Int.floor_le_floor h.1; have h2 := Int.floor_le_floor h.2; omega
  have ha' : 0 < Int.fract α := lt_of_le_of_ne (Int.fract_nonneg α) (Ne.symm ha)
  have hb' : 0 < Int.fract β := lt_of_le_of_ne (Int.fract_nonneg β) (Ne.symm hb)
  have hfin : Int.fract x ∈ Set.uIcc (Int.fract α) (Int.fract β) := by
    simp only [Int.fract, hfx, hfl]
    rw [Set.mem_uIcc] at hx ⊢
    rcases hx with h | h
    · left; exact ⟨by linarith [h.1], by linarith [h.2]⟩
    · right; exact ⟨by linarith [h.1], by linarith [h.2]⟩
  have hcx : 0 < Int.fract x := by
    rw [Set.mem_uIcc] at hfin
    rcases hfin with ⟨h1, _⟩ | ⟨h1, _⟩ <;> linarith
  refine ⟨ne_of_gt hcx, ?_⟩
  rw [Set.mem_uIcc] at hfin ⊢
  rcases hfin with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · right; exact ⟨(inv_le_inv₀ hb' hcx).mpr h2, (inv_le_inv₀ hcx ha').mpr h1⟩
  · left; exact ⟨(inv_le_inv₀ ha' hcx).mpr h2, (inv_le_inv₀ hcx hb').mpr h1⟩

/-- **G1 inductive step — the shared partial-quotient prefix (unordered form).**  If the reals
`α` and `β` share their head and their first `k` partial denominators, then every point of the
unordered interval `[α,β]` shares that head and those first `k` partial denominators.  This is
the full lift of `of_h_eq_of_mem_Icc` from `k = 1` (head only) to arbitrary depth, and is the
G1 enabler for Hercher's Lemma 22 (interior points are forced to reproduce the common CF
prefix). -/
theorem of_partDens_locally_const :
    ∀ (k : ℕ) {α β : K}, (of α).h = (of β).h →
      (∀ i < k, (of α).partDens.get? i = (of β).partDens.get? i) →
      ∀ {x : K}, x ∈ Set.uIcc α β →
        (of x).h = (of α).h ∧
          ∀ i < k, (of x).partDens.get? i = (of α).partDens.get? i := by
  intro k
  induction k with
  | zero =>
    intro α β hh _ x hx
    exact ⟨of_h_eq_of_mem_uIcc hx hh, fun i hi => absurd hi (by omega)⟩
  | succ k ih =>
    intro α β hh hp x hx
    have hhx : (of x).h = (of α).h := of_h_eq_of_mem_uIcc hx hh
    have hfl : ⌊α⌋ = ⌊β⌋ := by rw [of_h_eq_floor, of_h_eq_floor] at hh; exact_mod_cast hh
    refine ⟨hhx, ?_⟩
    by_cases hα0 : Int.fract α = 0
    · -- integer endpoint ⇒ the whole interval degenerates to a point
      have hpα : (of α).partDens.get? 0 = none := partDens_get?_zero_none hα0
      have hpβ : (of β).partDens.get? 0 = none := by rw [← hp 0 (by omega)]; exact hpα
      have hβ0 : Int.fract β = 0 := by
        by_contra hc
        rw [partDens_get?_zero hc] at hpβ; exact (Option.some_ne_none _) hpβ
      have hαeq : α = (⌊α⌋ : K) := by have := Int.fract_add_floor α; simp [hα0] at this; linarith
      have hβeq : β = (⌊β⌋ : K) := by have := Int.fract_add_floor β; simp [hβ0] at this; linarith
      have hαβ : α = β := by rw [hαeq, hβeq, hfl]
      subst hαβ
      rw [Set.uIcc_self, Set.mem_singleton_iff] at hx
      subst hx
      exact fun i _ => rfl
    · -- non-integer endpoints ⇒ Gauss induction
      have hpα0 : (of α).partDens.get? 0 = some ((of (Int.fract α)⁻¹).h) := partDens_get?_zero hα0
      have hβ0 : Int.fract β ≠ 0 := by
        intro hc
        have hn : (of α).partDens.get? 0 = none := by
          rw [hp 0 (by omega)]; exact partDens_get?_zero_none hc
        rw [hpα0] at hn; exact (Option.some_ne_none _) hn
      -- transport the shared prefix to the Gauss images
      have hh' : (of (Int.fract α)⁻¹).h = (of (Int.fract β)⁻¹).h := by
        have e := hp 0 (by omega)
        rw [partDens_get?_zero hα0, partDens_get?_zero hβ0] at e
        exact Option.some.inj e
      have hp' : ∀ i < k, (of (Int.fract α)⁻¹).partDens.get? i
          = (of (Int.fract β)⁻¹).partDens.get? i := by
        intro i hi
        have e := hp (i + 1) (by omega)
        rwa [partDens_get?_succ, partDens_get?_succ] at e
      obtain ⟨hfractx, hmem⟩ := gauss_mem hfl hα0 hβ0 hx
      obtain ⟨ihh, ihp⟩ := ih hh' hp' hmem
      intro i hi
      cases i with
      | zero => rw [partDens_get?_zero hfractx, partDens_get?_zero hα0, ihh]
      | succ m => rw [partDens_get?_succ, partDens_get?_succ]; exact ihp m (by omega)

/-- **G1 for an ordered closed interval.**  Specialisation of `of_partDens_locally_const` to
`α ≤ β` and `x ∈ [α,β]`.  Directly usable when the endpoints are given in order. -/
theorem of_partDens_locally_const_Icc {k : ℕ} {α β : K} (hab : α ≤ β)
    (hh : (of α).h = (of β).h)
    (hp : ∀ i < k, (of α).partDens.get? i = (of β).partDens.get? i)
    {x : K} (hx : x ∈ Set.Icc α β) :
    (of x).h = (of α).h ∧
      ∀ i < k, (of x).partDens.get? i = (of α).partDens.get? i :=
  of_partDens_locally_const k hh hp (by rwa [Set.uIcc_of_le hab])

/-- **G1 for the open interval interior.**  Interior points of `(α,β)` reproduce the shared
head and shared first `k` partial denominators.  This is the form consumed by Lemma 22, where
one bounds the denominators of the rationals strictly between two consecutive convergents. -/
theorem of_partDens_locally_const_Ioo {k : ℕ} {α β : K}
    (hh : (of α).h = (of β).h)
    (hp : ∀ i < k, (of α).partDens.get? i = (of β).partDens.get? i)
    {x : K} (hx : x ∈ Set.Ioo α β) :
    (of x).h = (of α).h ∧
      ∀ i < k, (of x).partDens.get? i = (of α).partDens.get? i :=
  of_partDens_locally_const k hh hp (Set.mem_uIcc_of_le (le_of_lt hx.1) (le_of_lt hx.2))

/-!
## Layer G1 → continuants — shared convergent numerators/denominators

The continuants `Aⱼ = (of v).nums j`, `Bⱼ = (of v).dens j` are determined by the head `a₀`
and the partial denominators `a₁,…,aⱼ` through the classical two-term recurrence
(`nums_succ_succ_eq`/`dens_succ_succ_eq`), with the terminating case covered by
`nums_stable_of_terminated`/`dens_stable_of_terminated`.  Hence two values sharing the head
and the first `k` partial denominators share **all** continuants up to index `k`.  Combined
with the G1 interval theorem, interior points of `[α,β]` therefore carry the *same*
continuants `pₖ₋₁,pₖ₋₂,qₖ₋₁,qₖ₋₂` — exactly the linear-fractional parameters that
`linFrac_strictMonoOn`/`linFrac_strictAntiOn` act on.  This is the numerator/denominator
bridge that G4 (Lemma 22) needs, obtained without the `convs'`/squash machinery.
-/

omit [IsStrictOrderedRing K] in
/-- **Shared partial-quotient prefix ⇒ shared continuants.**  If `α` and `β` share their head
and their first `k` partial denominators, then their convergent numerators and denominators
agree at every index `j ≤ k`. -/
theorem conts_eq_of_partDens_prefix {k : ℕ} {α β : K} (hh : (of α).h = (of β).h)
    (hp : ∀ i < k, (of α).partDens.get? i = (of β).partDens.get? i) :
    ∀ j, j ≤ k → (of α).nums j = (of β).nums j ∧ (of α).dens j = (of β).dens j := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j IH =>
    intro hjk
    match j with
    | 0 =>
      exact ⟨by rw [zeroth_num_eq_h, zeroth_num_eq_h, hh], by
        rw [zeroth_den_eq_one, zeroth_den_eq_one]⟩
    | 1 =>
      by_cases h0 : (of α).partDens.get? 0 = none
      · have hα : (of α).TerminatedAt 0 := terminatedAt_iff_partDen_none.mpr h0
        have hβ0 : (of β).partDens.get? 0 = none := by rw [← hp 0 (by omega)]; exact h0
        have hβ : (of β).TerminatedAt 0 := terminatedAt_iff_partDen_none.mpr hβ0
        have e0 := IH 0 (by omega) (by omega)
        exact ⟨by
            rw [nums_stable_of_terminated (by omega) hα,
              nums_stable_of_terminated (by omega) hβ]; exact e0.1, by
            rw [dens_stable_of_terminated (by omega) hα,
              dens_stable_of_terminated (by omega) hβ]; exact e0.2⟩
      · obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.mp h0
        have hbβ : (of β).partDens.get? 0 = some b := by rw [← hp 0 (by omega)]; exact hb
        obtain ⟨gpα, hsα, hbα⟩ := exists_s_b_of_partDen hb
        obtain ⟨gpβ, hsβ, hbβ'⟩ := exists_s_b_of_partDen hbβ
        obtain ⟨haα, _⟩ := of_partNum_eq_one_and_exists_int_partDen_eq hsα
        obtain ⟨haβ, _⟩ := of_partNum_eq_one_and_exists_int_partDen_eq hsβ
        exact ⟨by rw [first_num_eq hsα, first_num_eq hsβ, haα, haβ, hbα, hbβ', hh], by
          rw [first_den_eq hsα, first_den_eq hsβ, hbα, hbβ']⟩
    | (m + 2) =>
      have hpm : (of α).partDens.get? (m + 1) = (of β).partDens.get? (m + 1) :=
        hp (m + 1) (by omega)
      have em := IH m (by omega) (by omega)
      have em1 := IH (m + 1) (by omega) (by omega)
      by_cases h0 : (of α).partDens.get? (m + 1) = none
      · have hα : (of α).TerminatedAt (m + 1) := terminatedAt_iff_partDen_none.mpr h0
        have hβ0 : (of β).partDens.get? (m + 1) = none := by rw [← hpm]; exact h0
        have hβ : (of β).TerminatedAt (m + 1) := terminatedAt_iff_partDen_none.mpr hβ0
        exact ⟨by
            rw [nums_stable_of_terminated (by omega) hα,
              nums_stable_of_terminated (by omega) hβ]; exact em1.1, by
            rw [dens_stable_of_terminated (by omega) hα,
              dens_stable_of_terminated (by omega) hβ]; exact em1.2⟩
      · obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.mp h0
        have hbβ : (of β).partDens.get? (m + 1) = some b := by rw [← hpm]; exact hb
        exact ⟨by rw [nums_succ_succ_eq α hb, nums_succ_succ_eq β hbβ, em.1, em1.1], by
          rw [dens_succ_succ_eq α hb, dens_succ_succ_eq β hbβ, em.2, em1.2]⟩

/-- **Interior points share the convergent continuants (G1 → G4 bridge).**  If `α` and `β`
share their head and first `k` partial denominators, then every point `x` of `[α,β]` has the
same convergent numerators and denominators as `α` up to index `k`.  In particular the
continuants `pₖ₋₁,pₖ₋₂,qₖ₋₁,qₖ₋₂` (the parameters of `linFrac_strictMonoOn`/`linFrac_strictAntiOn`)
are common to `α` and to every interior rational — the geometric input to Lemma 22. -/
theorem conts_eq_of_mem_uIcc {k : ℕ} {α β : K} (hh : (of α).h = (of β).h)
    (hp : ∀ i < k, (of α).partDens.get? i = (of β).partDens.get? i)
    {x : K} (hx : x ∈ Set.uIcc α β) :
    ∀ j, j ≤ k → (of x).nums j = (of α).nums j ∧ (of x).dens j = (of α).dens j := by
  obtain ⟨hhx, hpx⟩ := of_partDens_locally_const k hh hp hx
  exact conts_eq_of_partDens_prefix hhx hpx

/-!
## Layer G4 — the value ↔ linear-fractional identity and the complete-quotient sandwich

The final ingredient wiring the abstract `linFrac` monotonicity to the actual continued
fraction is the exact value formula
`v = (t·Aₖ₋₁ + Aₖ₋₂)/(t·Bₖ₋₁ + Bₖ₋₂)`,
where `t` is the `k`-th complete quotient of `v` (the tail value `ζₖ ≥ 1`).  Mathlib packages
the exact truncation value as `GenContFract.compExactValue`, and
`compExactValue_correctness_of_stream_eq_some` says `v` equals it; unfolding the one-step
continuant `nextConts` gives the linear-fractional form directly in terms of `nums`/`dens`.

Feeding this to `linFrac_strictMonoOn`/`linFrac_strictAntiOn` (with the shared continuants
supplied by `conts_eq_of_mem_uIcc`) inverts the value order into an order on complete
quotients — the **complete-quotient sandwich** that is the analytic heart of Lemma 22.
-/

omit [IsStrictOrderedRing K] in
/-- **STEP 1 — value as a linear-fractional map of its complete quotient.**  If the stream of
`v` reaches index `n+1` with fractional part `ifp.fr ≠ 0`, then, writing `t = ifp.fr⁻¹` for the
`(n+2)`-th complete quotient (`⌊t⌋ = aₙ₊₂ = partDens.get? (n+1)`, and `t ≥ 1`),
`v = (t·Aₙ₊₁ + Aₙ)/(t·Bₙ₊₁ + Bₙ)`
with `Aⱼ = (of v).nums j`, `Bⱼ = (of v).dens j`.  This is Mathlib's `compExactValue`
correctness, unfolded to the classical continuant form. -/
theorem val_eq_linFrac_compQuot (v : K) {n : ℕ} {ifp : IntFractPair K}
    (hs : IntFractPair.stream v (n + 1) = some ifp) (hfr : ifp.fr ≠ 0) :
    v = (ifp.fr⁻¹ * (of v).nums (n + 1) + (of v).nums n)
        / (ifp.fr⁻¹ * (of v).dens (n + 1) + (of v).dens n) := by
  calc v = GenContFract.compExactValue ((of v).contsAux (n + 1)) ((of v).contsAux (n + 1 + 1))
              ifp.fr := compExactValue_correctness_of_stream_eq_some hs
    _ = _ := by
        unfold GenContFract.compExactValue; rw [if_neg hfr]
        unfold GenContFract.nextConts GenContFract.nextNum GenContFract.nextDen
        simp only [one_mul]; rfl

/-- **Complete quotient is `≥ 1`.**  The tail value `ifp.fr⁻¹` (the `(n+2)`-th complete
quotient) is at least `1`, since `ifp.fr ∈ (0,1)`. -/
theorem compQuot_ge_one (v : K) {n : ℕ} {ifp : IntFractPair K}
    (hs : IntFractPair.stream v (n + 1) = some ifp) (hfr : ifp.fr ≠ 0) : 1 ≤ ifp.fr⁻¹ := by
  obtain ⟨h0, h1⟩ := IntFractPair.nth_stream_fr_nonneg_lt_one hs
  have hpos : 0 < ifp.fr := lt_of_le_of_ne h0 (Ne.symm hfr)
  rw [le_inv_comm₀ (by norm_num) hpos]; simpa using le_of_lt h1

/-- **Continuant determinant, `(n+1,n)` pairing.**  The linear-fractional parameters
`(p₁,q₁) = (Aₙ₊₁,Bₙ₊₁)`, `(p₂,q₂) = (Aₙ,Bₙ)` satisfy `p₁q₂ − p₂q₁ = (−1)ⁿ` (the sign that
selects `linFrac_strictMonoOn` for even `n` and `linFrac_strictAntiOn` for odd `n`). -/
theorem conts_det_succ (v : K) {n : ℕ} {ifp : IntFractPair K}
    (hs : IntFractPair.stream v (n + 1) = some ifp) :
    (of v).nums (n + 1) * (of v).dens n - (of v).nums n * (of v).dens (n + 1) = (-1) ^ n := by
  have hnt : ¬ (of v).TerminatedAt n := by
    rw [of_terminatedAt_n_iff_succ_nth_intFractPair_stream_eq_none, hs]
    exact Option.some_ne_none _
  have det : (of v).nums n * (of v).dens (n + 1) - (of v).dens n * (of v).nums (n + 1)
      = (-1) ^ (n + 1) := (SimpContFract.of v).determinant hnt
  linear_combination -det

/-- **Complete-quotient sandwich, determinant `+1` (even `n`).**  If `α` and `β` share the
continuants `Aₙ₊₁,Bₙ₊₁,Aₙ,Bₙ` (as supplied by `conts_eq_of_mem_uIcc`), both stream to index
`n+1` with non-zero fractional part, and `p₁q₂ − p₂q₁ = 1`, then `α < β` forces the complete
quotients to be ordered *the same way*: `tα < tβ`.  Proof: both values are `linFrac` of their
complete quotients with the *same* parameters, and `linFrac` is strictly increasing. -/
theorem compQuot_lt {n : ℕ} {α β : K} {ifpα ifpβ : IntFractPair K}
    (hsα : IntFractPair.stream α (n + 1) = some ifpα) (hfrα : ifpα.fr ≠ 0)
    (hsβ : IntFractPair.stream β (n + 1) = some ifpβ) (hfrβ : ifpβ.fr ≠ 0)
    (hn1 : (of β).nums (n + 1) = (of α).nums (n + 1))
    (hd1 : (of β).dens (n + 1) = (of α).dens (n + 1))
    (hn2 : (of β).nums n = (of α).nums n) (hd2 : (of β).dens n = (of α).dens n)
    (hdet : (of α).nums (n + 1) * (of α).dens n - (of α).nums n * (of α).dens (n + 1) = 1)
    (hαβ : α < β) : ifpα.fr⁻¹ < ifpβ.fr⁻¹ := by
  have hα := val_eq_linFrac_compQuot α hsα hfrα
  have hβ := val_eq_linFrac_compQuot β hsβ hfrβ
  rw [hn1, hd1, hn2, hd2] at hβ
  have hmono := linFrac_strictMonoOn ((of α).nums (n + 1)) ((of α).nums n)
    ((of α).dens (n + 1)) ((of α).dens n) (dens_pos α (n + 1)) (le_of_lt (dens_pos α n)) hdet
  have haM : ifpα.fr⁻¹ ∈ Set.Ici (1 : K) := compQuot_ge_one α hsα hfrα
  have hbM : ifpβ.fr⁻¹ ∈ Set.Ici (1 : K) := compQuot_ge_one β hsβ hfrβ
  have hlt : (fun t => (t * (of α).nums (n + 1) + (of α).nums n)
      / (t * (of α).dens (n + 1) + (of α).dens n)) ifpα.fr⁻¹
      < (fun t => (t * (of α).nums (n + 1) + (of α).nums n)
      / (t * (of α).dens (n + 1) + (of α).dens n)) ifpβ.fr⁻¹ := by
    simp only []; rw [← hα, ← hβ]; exact hαβ
  exact (hmono.lt_iff_lt haM hbM).mp hlt

/-- **Complete-quotient sandwich, determinant `−1` (odd `n`).**  The `linFrac_strictAntiOn`
companion of `compQuot_lt`: with `p₁q₂ − p₂q₁ = −1`, `α < β` *reverses* the order of complete
quotients: `tβ < tα`. -/
theorem compQuot_gt {n : ℕ} {α β : K} {ifpα ifpβ : IntFractPair K}
    (hsα : IntFractPair.stream α (n + 1) = some ifpα) (hfrα : ifpα.fr ≠ 0)
    (hsβ : IntFractPair.stream β (n + 1) = some ifpβ) (hfrβ : ifpβ.fr ≠ 0)
    (hn1 : (of β).nums (n + 1) = (of α).nums (n + 1))
    (hd1 : (of β).dens (n + 1) = (of α).dens (n + 1))
    (hn2 : (of β).nums n = (of α).nums n) (hd2 : (of β).dens n = (of α).dens n)
    (hdet : (of α).nums (n + 1) * (of α).dens n - (of α).nums n * (of α).dens (n + 1) = -1)
    (hαβ : α < β) : ifpβ.fr⁻¹ < ifpα.fr⁻¹ := by
  have hα := val_eq_linFrac_compQuot α hsα hfrα
  have hβ := val_eq_linFrac_compQuot β hsβ hfrβ
  rw [hn1, hd1, hn2, hd2] at hβ
  have hanti := linFrac_strictAntiOn ((of α).nums (n + 1)) ((of α).nums n)
    ((of α).dens (n + 1)) ((of α).dens n) (dens_pos α (n + 1)) (le_of_lt (dens_pos α n)) hdet
  have haM : ifpα.fr⁻¹ ∈ Set.Ici (1 : K) := compQuot_ge_one α hsα hfrα
  have hbM : ifpβ.fr⁻¹ ∈ Set.Ici (1 : K) := compQuot_ge_one β hsβ hfrβ
  have hlt : (fun t => (t * (of α).nums (n + 1) + (of α).nums n)
      / (t * (of α).dens (n + 1) + (of α).dens n)) ifpα.fr⁻¹
      < (fun t => (t * (of α).nums (n + 1) + (of α).nums n)
      / (t * (of α).dens (n + 1) + (of α).dens n)) ifpβ.fr⁻¹ := by
    simp only []; rw [← hα, ← hβ]; exact hαβ
  exact (StrictAntiOn.lt_iff_gt hanti haM hbM).mp hlt

/-!
## Layer G4 — toward Hercher's Lemma 22

The remaining machinery: a **floor link** identifying the branch partial quotient with
`⌊t⌋`, stream-support bookkeeping, a **reach** lemma (interior points genuinely attain the
branch depth), and the final denominator lower bound.
-/

omit [IsStrictOrderedRing K] in
/-- **Floor link (STEP 1 companion).**  The `(n+1)`-st partial denominator is the integer part
of the complete quotient `t = ifp.fr⁻¹`, i.e. `aₙ₊₂ = ⌊t⌋`. -/
theorem partDens_eq_floor_compQuot (v : K) {n : ℕ} {ifp : IntFractPair K}
    (hs : IntFractPair.stream v (n + 1) = some ifp) (hfr : ifp.fr ≠ 0) :
    (of v).partDens.get? (n + 1) = some (⌊ifp.fr⁻¹⌋ : K) := by
  rw [partDen_eq_s_b (get?_of_eq_some_of_get?_intFractPair_stream_fr_ne_zero hs hfr)]; rfl

omit [IsStrictOrderedRing K] in
/-- Stream support is downward closed with non-zero fractional part: if the stream reaches
index `n+1`, it reaches index `n` with a non-terminating fractional part. -/
theorem stream_pred_of_succ (v : K) {n : ℕ} {ifp : IntFractPair K}
    (hs : IntFractPair.stream v (n + 1) = some ifp) :
    ∃ ifp', IntFractPair.stream v n = some ifp' ∧ ifp'.fr ≠ 0 := by
  rcases hn : IntFractPair.stream v n with _ | ifp'
  · rw [IntFractPair.succ_nth_stream_eq_none_iff.mpr (Or.inl hn)] at hs; exact absurd hs (by simp)
  · exact ⟨ifp', rfl,
      fun hfr0 => absurd (IntFractPair.stream_eq_none_of_fr_eq_zero hn hfr0 ▸ hs) (by simp)⟩

omit [IsStrictOrderedRing K] in
/-- If the `(n+1)`-st partial denominator exists, the stream reaches index `n+1` with a
non-zero fractional part (so the complete quotient `t = ifp.fr⁻¹` is available there). -/
theorem stream_of_partDen (v : K) {n : ℕ} {c : K}
    (hc : (of v).partDens.get? (n + 1) = some c) :
    ∃ ifp, IntFractPair.stream v (n + 1) = some ifp ∧ ifp.fr ≠ 0 := by
  have hnt : ¬ (of v).TerminatedAt (n + 1) := by
    rw [terminatedAt_iff_partDen_none, hc]; simp
  have hne : IntFractPair.stream v (n + 1 + 1) ≠ none :=
    fun h => hnt (of_terminatedAt_n_iff_succ_nth_intFractPair_stream_eq_none.mpr h)
  rcases hh : IntFractPair.stream v (n + 1 + 1) with _ | ifp2
  · exact absurd hh hne
  · exact stream_pred_of_succ v hh

section Lemma22

variable [Archimedean K] [TopologicalSpace K] [OrderTopology K]

/-- **Reach.**  An interior point of `(α,β)` (with `α,β` sharing the prefix through partial
denominator index `n` and `α` branching at index `n+1`) attains the branch depth: its stream
reaches index `n+1` with a non-zero fractional part, so its complete quotient exists there.

If `x` terminated at or before the branch it would equal a shared convergent `A_{n+1}/B_{n+1}`,
which the interleaving sandwich (`convs_even_le_val`/`val_le_convs_odd`) places outside the open
interval `(α,β)` — contradiction. -/
theorem reach {n : ℕ} {α β x : K} {a : K}
    (hh : (of α).h = (of β).h)
    (hpref : ∀ i < n + 1, (of α).partDens.get? i = (of β).partDens.get? i)
    (ha : (of α).partDens.get? (n + 1) = some a)
    (hx : x ∈ Set.Ioo α β) :
    ∃ ifpx, IntFractPair.stream x (n + 1) = some ifpx ∧ ifpx.fr ≠ 0 := by
  have huIcc : x ∈ Set.uIcc α β := Set.mem_uIcc_of_le (le_of_lt hx.1) (le_of_lt hx.2)
  obtain ⟨hhx, hpx⟩ := of_partDens_locally_const_Ioo hh hpref hx
  have hαn : (of α).partDens.get? n ≠ none := by
    intro hcon
    have h1 : (of α).TerminatedAt n := terminatedAt_iff_partDen_none.mpr hcon
    have h2 : (of α).TerminatedAt (n + 1) := terminated_stable (by omega) h1
    rw [terminatedAt_iff_partDen_none] at h2; rw [h2] at ha; exact absurd ha (by simp)
  have hxn : (of x).partDens.get? n ≠ none := by rw [hpx n (by omega)]; exact hαn
  have hntx : ¬ (of x).TerminatedAt n := fun h => hxn (terminatedAt_iff_partDen_none.mp h)
  have hne : IntFractPair.stream x (n + 1) ≠ none :=
    fun h => hntx (of_terminatedAt_n_iff_succ_nth_intFractPair_stream_eq_none.mpr h)
  rcases hsx : IntFractPair.stream x (n + 1) with _ | ifpx
  · exact absurd hsx hne
  · refine ⟨ifpx, rfl, fun hfr0 => ?_⟩
    have htermx : (of x).TerminatedAt (n + 1) :=
      of_terminatedAt_n_iff_succ_nth_intFractPair_stream_eq_none.mpr
        (IntFractPair.stream_eq_none_of_fr_eq_zero hsx hfr0)
    have hxval : x = (of x).convs (n + 1) := of_correctness_of_terminatedAt htermx
    obtain ⟨hnx, hdx⟩ := conts_eq_of_mem_uIcc hh hpref huIcc (n + 1) (le_refl _)
    have hconv : (of x).convs (n + 1) = (of α).convs (n + 1) := by
      rw [conv_eq_num_div_den, conv_eq_num_div_den, hnx, hdx]
    rw [hconv] at hxval
    rcases Nat.even_or_odd (n + 1) with ⟨j, hj⟩ | ⟨j, hj⟩
    · have hj2 : n + 1 = 2 * j := by omega
      have hle : (of α).convs (n + 1) ≤ α := by rw [hj2]; exact convs_even_le_val α j
      have hlt1 : α < (of α).convs (n + 1) := hxval ▸ hx.1
      linarith [hle, hlt1]
    · have hj2 : n + 1 = 2 * j + 1 := by omega
      have hconvαβ : (of α).convs (n + 1) = (of β).convs (n + 1) := by
        obtain ⟨hnαβ, hdαβ⟩ := conts_eq_of_partDens_prefix hh hpref (n + 1) (le_refl _)
        rw [conv_eq_num_div_den, conv_eq_num_div_den, hnαβ, hdαβ]
      have hge : β ≤ (of β).convs (n + 1) := by rw [hj2]; exact val_le_convs_odd β j
      have hβx : β ≤ x := by rw [hxval, hconvαβ]; exact hge
      linarith [hβx, hx.2]

/-- **Hercher's Lemma 22 (faithful denominator lower bound).**  Let `0 < α < β` (any reals in
`K`) share the continued-fraction prefix `[a₀; a₁, …, a_{k-1}]` — encoded as equal heads
`hh` and equal partial denominators through index `n` (`hpref`, so `k = n+2` in the human
convention) — and let them branch at index `n+1` with partial quotients `a` and `b`
(`ha`, `hb`).  Then **every** real `x` in the open interval `(α,β)` has
`(min a b + 1)·B_{k-1} + B_{k-2} ≤ (of x).dens (n+3)`,
where `B_{k-1} = (of α).dens (n+1)`, `B_{k-2} = (of α).dens n` are the shared continuants.
The left-hand side is exactly the denominator of `γ = [a₀; …, a_{k-1}, min(a,b)+1]`, the
simplest fraction in `(α,β)`; the right-hand side is `≤` the reduced denominator of `x` (by
`dens_monotone`), so no rational in `(α,β)` has a smaller denominator than `γ`.

Proof: G1 (`of_partDens_locally_const_Ioo`) forces `x` to share the prefix, `conts_eq_of_mem_uIcc`
gives the shared continuants, `reach` provides `x`'s complete quotient `t_x`, the
complete-quotient sandwich (`compQuot_lt`/`compQuot_gt`, dispatched on the parity of `n` via
`conts_det_succ`) gives `min a b ≤ ⌊t_x⌋ = a_k(x)` and `min a b < t_x`.  If `a_k(x) ≥ min+1`
the bound is `dens_succ_succ_ge` directly; if `a_k(x) = min` then `t_x` is non-integer, so `x`
carries a further quotient `a_{k+1}(x) ≥ 1` and one more application of `dens_succ_succ_ge`/
`dens_succ_succ_eq` recovers the `+1`. -/
theorem lemma22 {n : ℕ} {α β x a b : K}
    (hh : (of α).h = (of β).h)
    (hpref : ∀ i < n + 1, (of α).partDens.get? i = (of β).partDens.get? i)
    (ha : (of α).partDens.get? (n + 1) = some a)
    (hb : (of β).partDens.get? (n + 1) = some b)
    (hx : x ∈ Set.Ioo α β) :
    (min a b + 1) * (of α).dens (n + 1) + (of α).dens n ≤ (of x).dens (n + 3) := by
  have huIcc : x ∈ Set.uIcc α β := Set.mem_uIcc_of_le (le_of_lt hx.1) (le_of_lt hx.2)
  obtain ⟨ifpα, hsα, hfrα⟩ := stream_of_partDen α ha
  obtain ⟨ifpβ, hsβ, hfrβ⟩ := stream_of_partDen β hb
  obtain ⟨ifpx, hsx, hfrx⟩ := reach hh hpref ha hx
  set A : ℤ := ⌊ifpα.fr⁻¹⌋ with hA
  set B : ℤ := ⌊ifpβ.fr⁻¹⌋ with hB
  set C : ℤ := ⌊ifpx.fr⁻¹⌋ with hC
  have haf : a = (A : K) := by
    have := ha.symm.trans (partDens_eq_floor_compQuot α hsα hfrα); exact Option.some.inj this
  have hbf : b = (B : K) := by
    have := hb.symm.trans (partDens_eq_floor_compQuot β hsβ hfrβ); exact Option.some.inj this
  have hcx : (of x).partDens.get? (n + 1) = some (C : K) := partDens_eq_floor_compQuot x hsx hfrx
  obtain ⟨hnx1, hdx1⟩ := conts_eq_of_mem_uIcc hh hpref huIcc (n + 1) (le_refl _)
  obtain ⟨hnx0, hdx0⟩ := conts_eq_of_mem_uIcc hh hpref huIcc n (by omega)
  obtain ⟨hab1, hdab1⟩ := conts_eq_of_partDens_prefix hh hpref (n + 1) (le_refl _)
  obtain ⟨hab0, hdab0⟩ := conts_eq_of_partDens_prefix hh hpref n (by omega)
  have key : min A B ≤ C ∧ (min A B : K) < ifpx.fr⁻¹ := by
    rcases Nat.even_or_odd n with hpar | hpar
    · have hdet1 : (of α).nums (n + 1) * (of α).dens n - (of α).nums n * (of α).dens (n + 1) = 1 := by
        rw [conts_det_succ α hsα]; exact hpar.neg_one_pow
      have h1 : ifpα.fr⁻¹ < ifpx.fr⁻¹ :=
        compQuot_lt hsα hfrα hsx hfrx hnx1 hdx1 hnx0 hdx0 hdet1 hx.1
      refine ⟨le_trans (min_le_left A B) (Int.floor_le_floor (le_of_lt h1)), ?_⟩
      calc (min A B : K) ≤ (A : K) := by exact_mod_cast min_le_left A B
        _ ≤ ifpα.fr⁻¹ := Int.floor_le _
        _ < ifpx.fr⁻¹ := h1
    · have hdetx : (of x).nums (n + 1) * (of x).dens n - (of x).nums n * (of x).dens (n + 1) = -1 := by
        rw [conts_det_succ x hsx]; exact hpar.neg_one_pow
      have h1 : ifpβ.fr⁻¹ < ifpx.fr⁻¹ :=
        compQuot_gt hsx hfrx hsβ hfrβ (hab1.symm.trans hnx1.symm) (hdab1.symm.trans hdx1.symm)
          (hab0.symm.trans hnx0.symm) (hdab0.symm.trans hdx0.symm) hdetx hx.2
      refine ⟨le_trans (min_le_right A B) (Int.floor_le_floor (le_of_lt h1)), ?_⟩
      calc (min A B : K) ≤ (B : K) := by exact_mod_cast min_le_right A B
        _ ≤ ifpβ.fr⁻¹ := Int.floor_le _
        _ < ifpx.fr⁻¹ := h1
  obtain ⟨hAC, hmin_lt_tx⟩ := key
  rw [← hdx1, ← hdx0]
  have hmin_cast : min a b = ((min A B : ℤ) : K) := by rw [haf, hbf]; push_cast; rfl
  rcases (by omega : min A B + 1 ≤ C ∨ C = min A B) with hbdry | hbdry
  · have hge : (min a b + 1) * (of x).dens (n + 1) + (of x).dens n ≤ (of x).dens (n + 2) := by
      have : min a b + 1 ≤ (C : K) := by rw [hmin_cast]; exact_mod_cast hbdry
      exact dens_succ_succ_ge x hcx this
    have hmono : (of x).dens (n + 2) ≤ (of x).dens (n + 3) := dens_monotone x (by omega)
    linarith
  · have hCeq : (C : K) = min a b := by rw [hmin_cast]; exact_mod_cast hbdry
    have hfract_pos : 0 < Int.fract ifpx.fr⁻¹ := by
      have hCmin : ((C : ℤ) : K) = min (A : K) (B : K) := by exact_mod_cast hbdry
      rw [Int.fract, hCmin]; linarith [hmin_lt_tx]
    have hs2 : IntFractPair.stream x (n + 1 + 1) = some (IntFractPair.of ifpx.fr⁻¹) :=
      IntFractPair.stream_succ_of_some hsx hfrx
    have hfr2 : (IntFractPair.of ifpx.fr⁻¹).fr ≠ 0 := ne_of_gt hfract_pos
    have hc2 : (of x).partDens.get? (n + 1 + 1)
        = some (⌊(IntFractPair.of ifpx.fr⁻¹).fr⁻¹⌋ : K) := partDens_eq_floor_compQuot x hs2 hfr2
    have hc2ge : (1 : K) ≤ (⌊(IntFractPair.of ifpx.fr⁻¹).fr⁻¹⌋ : K) := of_one_le_get?_partDen hc2
    have hd2 : (of x).dens (n + 1 + 2)
        = (⌊(IntFractPair.of ifpx.fr⁻¹).fr⁻¹⌋ : K) * (of x).dens (n + 1 + 1)
          + (of x).dens (n + 1) := dens_succ_succ_eq x hc2
    have hd1 : (of x).dens (n + 2) = (C : K) * (of x).dens (n + 1) + (of x).dens n :=
      dens_succ_succ_eq x hcx
    have hp1 : 0 < (of x).dens (n + 1) := dens_pos x (n + 1)
    have hp2 : 0 < (of x).dens (n + 2) := dens_pos x (n + 2)
    rw [hCeq] at hd1
    have he2 : (of x).dens (n + 1 + 2) = (of x).dens (n + 3) := by ring_nf
    have he1 : (of x).dens (n + 1 + 1) = (of x).dens (n + 2) := by ring_nf
    rw [he2, he1] at hd2
    nlinarith [hd2, hd1, hc2ge, hp1, hp2]

end Lemma22

end CFBestApprox

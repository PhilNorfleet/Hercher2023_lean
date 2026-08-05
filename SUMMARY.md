# Formalization of Hercher 2023 (Collatz *m*-cycles)

**Paper**: C. Hercher, "There are no Collatz *m*-Cycles with *m* ≤ 91",
*Journal of Integer Sequences* **26** (2023), Article 23.3.5
([arXiv:2201.00406v3](https://arxiv.org/abs/2201.00406)).

The complete analytic engine and continued-fraction machinery of the paper are
formally verified in Lean 4 with **zero `sorry` gaps and zero custom axioms**
(every result depends only on Mathlib's base `{propext, Classical.choice,
Quot.sound}`).

> **Read this first — the headline number.** We formalize a rigorous main theorem
> of **"no Collatz *m*-cycle for *m* ≤ 82"**, *not* the paper's *m* ≤ 91. This is
> not a limitation of the formalization effort: the paper's extension from ≤ 82 to
> ≤ 91 runs through a step in the proof of Theorem 21 that we found to be
> **erroneous** (see [§ Deviation from the paper](#deviation-from-the-paper-the-theorem-21-tail-error)).
> `m ≤ 82` is the honest ceiling reachable from the paper's *sound* lemmas.

---

## Build instructions

```bash
# Fetch the Mathlib cache (avoids rebuilding Mathlib from source):
lake exe cache get

# Build the entire project:
lake build

# Build a single module:
lake build Collatz.Hercher
```

**Requirements**: Lean 4 `v4.32.0` (via elan), Mathlib `v4.32.0`.

### Verifying the axiom discipline

Every headline result is checked to depend only on the Mathlib base axioms.
For any declaration `D`:

```lean
#print axioms D   -- must print ⊆ {propext, Classical.choice, Quot.sound}
```

There are **no `axiom` declarations, no `sorry`, no `admit`, and no
`native_decide`** anywhere in `Collatz/`.

---

## Project structure

| File | Lines | Description |
|------|------:|-------------|
| `Hercher.lean`             | 1586 | Core: `C`, `orun`, `T`, `nextMin`, `δ`; Lemmas 8/9/11/12/20, Cor 13, **Theorems 14/16**, `sum_T_period_bound` |
| `Bridge.lean`              |  375 | Global↔minima bridge (B1+B2), `thm16_of_cycle`, `bridge_reciprocal_sum`, `bridge_odd_card`, **Corollary 17** |
| `CFBestApprox.lean`        |  843 | Continued-fraction best-approximation machinery (G1–G4); **Lemma 22** (over any linear-ordered field) |
| `Thm21Pigeonhole.lean`     |   72 | `cyclic_window_max` — the averaging/pigeonhole step of Theorem 21 |
| `Thm21Growth.lean`         |  125 | `orun_le_log`, `geometric_orun_window` — the `lemma8`+`lemma20` geometric growth |
| `Thm21.lean`               |  368 | **Theorem 21 core** — `thm21_v_bound`, `thm21_sum_bound`, `thm21` (the `(K+L)/K` estimate) |
| `DeltaBounds.lean`         |  112 | Certified bounds on δ = log₂3 via the Taylor engine `Real.abs_log_sub_add_sum_range_le` |
| `DeltaBoundsTight.lean`    |  158 | δ certified to width `5.9·10⁻⁴⁵` (`delta_lb`, `delta_ub`) |
| `DeltaConvergents.lean`    |  579 | 37 CF-convergent determinant + bracket lemmas; `legendre_forcing`, `den_ge_of_between` |
| `DeltaCFDepth.lean`        |  222 | Convergent-quality **lower** bound `abs_sub_convs_gt`; `irrational_delta`; `delta_quality_lower_convergent`; `delta_dens_monotone` |
| `CFDepth36.lean`           | 1395 | Incremental Gauss-map tower: `(of δ).dens 35`, `(of δ).dens 36` as exact integers (CF depth 36) |
| `RoundStep.lean`           |  175 | `round_step`, `dens_le_den` — Lemma 22 packaged for the rational bootstrap point |
| `LegendreContradiction.lean` | 227 | `legendre_contradiction` — the finite Legendre argument; `delta_dens_le_of_convergent` bridge |
| `MainTheorem.lean`         |  117 | **`no_m_cycle_le_82`** — the main theorem |
| **Total**                  | **6354** | **0 `sorry`, 0 custom axioms, 0 `native_decide`** |

The `blueprint/` directory holds the machine-readable node ledger
(`blueprint.json`) tracking per-result status, fidelity findings, and
deviations.

---

## Result-by-result summary

Hercher's numbered results map onto the modules as follows. All are
**fully proved, 0 `sorry`, 0 custom axioms** unless marked otherwise.

- **Lemma 8** (`lemma8`) — `n, C n, …, C^{k-1} n` all odd ⟹ `2^k ∣ (n+1)` and
  `2^k − 1 ≤ n`. Induction on `k`.
- **Remark 7 / Lemma 9 / Lemmas 11, 12 / Cor 13** — the reciprocal-sum
  (`T`) bookkeeping culminating in the average-`T` bounds.
- **Theorem 14** (`thm14`) — `∑ T(nᵢ) < (97·m₁ + 73)/54 · (1/X0)`.
- **Theorem 16** (`thm16`, `thm16_of_cycle`) — the two-sided bound
  `δ < (K+L)/K < δ + (∑ 1/n)/(3K·log2)`.
  *Fidelity note:* the paper renders the constant with a fraction-bar garble
  ("3·log 2"); the derived and proved constant is `1/(3K·log 2)`.
- **Lemma 20** (`lemma20`) — `nextMin n < n^δ`.
- **Corollary 17** (`cor17`) — assembles Theorem 16 + the global↔minima bridge +
  `sum_T_period_bound` into `δ < (K+L)/K < δ + (97m/54/X0)/(3K·log2)`.
- **Theorem 21 core** (`thm21`) — the refined `(K+L)/K` estimate.
  **Proved with an honest, weaker tail term** (see below); the paper's own tail
  term is not used because it is unsound.
- **Lemma 22** (`lemma22`) — the "smallest denominator of any fraction in an open
  interval" best-approximation lemma. Proved in full generality over any
  linear-ordered field, from the G1–G4 continued-fraction layers built here.
- **Theorem 23** (main theorem) — **`no_m_cycle_le_82`**: *no Collatz m-cycle for
  m ≤ 82*, **fully proved** via the sound Simons–de Weger / Legendre route
  (Corollary 17 gives `(K+L)/K` within `C/K` of δ; Legendre's theorem forces
  `(K+L)/K` to be a convergent of δ; the convergent-quality **lower** bound plus
  the certified denominators `(of δ).dens 35 = 397560349370386783` and
  `dens 36 = 4242721909926539673` yield the contradiction with the upper bound
  `K < 1.4784·82·δ^82 < 4·10¹⁸`). This route **never uses Theorem 21's flawed
  tail**. See [§ Deviation](#deviation-from-the-paper-the-theorem-21-tail-error)
  for why `82`, not `91`.

The two external cited facts — Barina's verified no-small-cycle bound
`X0 = 704·2⁶⁰` and Simons–de Weger's combinatorial upper bound
`K < 1.4784·m·δ^m` — enter as **explicit hypotheses** of the main theorem, not
as axioms.

---

## Deviation from the paper: the Theorem 21 tail error

This is the reason the formalized main theorem is `m ≤ 82` rather than the
paper's `m ≤ 91`, and it is the single most important thing to understand about
this contribution.

### The claim

In the proof of Theorem 21 (arXiv:2201.00406v3, §3), bounding the *tail* of
`∑ T(nᵢ)` over the `m2`-window of consecutive local minima, the paper writes,
verbatim:

> "…and since `n_{m−m2+1+ℓ} < n_{m−m2+1}^{(δ^ℓ)} ≤ n_{m−m2+1}^δ`, we get the
> inequality `T(n_{m−m2+1+ℓ}) < 3/(2^v−1)^δ`."

### The two defects

1. **A false inequality.** `n^{(δ^ℓ)} ≤ n^δ` fails for `ℓ ≥ 2`: since `δ > 1`,
   `δ^ℓ > δ`, and the base `n > 1`, so the exponentiation points the wrong way.

2. **A backwards deduction (fatal).** `T(n) < 3/n` is *decreasing* in `n`, so an
   **upper** bound on the later window minima `n_{i₀+ℓ}` can only yield a
   **lower** bound on `T(n_{i₀+ℓ})` — never the upper bound claimed. Obtaining
   `T(n_{i₀+ℓ}) < 3/(2^v−1)^δ` requires a **lower** bound
   `n_{i₀+ℓ} > (2^v−1)^δ` on the later window minima, which is never established
   and in fact contradicts Lemma 20 (`n_{i+1} < nᵢ^δ`) for `ℓ = 1`.

### Why it is not locally fixable

Only the *first* window minimum is provably large (`n_{i₀} ≥ 2^v − 1`). The
pigeonhole step supplies only the *total* o-step count over the window, never a
per-minimum lower bound. In the rigorous worst case one late window minimum
absorbs essentially all the o-steps while the others sit near `X0`, so the best
provable tail bound is `∑T ≈ m·3/X0`. We verified numerically that this honest
bound **stalls the paper's bootstrap at `K ≈ 4.6·10¹⁸`**, which beats the
Simons–de Weger upper bound only up to `m = 82`.

### Independent corroboration (zbMATH)

This is **not only our own reading.** The zbMATH review of the paper
(**Zbl 1536.11052**) independently flags the same issue: the reviewer *"wonders
whether the proof of the main result could be simplified by using Corollary 17
instead of Theorem 21 whose proof has a potential flaw near the end."* The flaw
they point to ("near the end" of Theorem 21's proof) is precisely the tail step
above, and the alternative they suggest — Corollary 17 — is exactly the sound
route we take. The reviewer *wondered* whether Corollary 17 could recover the
result; our formalization **answers that question quantitatively: the Corollary
17 route rigorously yields `m ≤ 82`, not `m ≤ 91`.**

### What we formalized instead

`thm21` is proved with the honest, sound tail term `3(m2−1)/X0` (every cycle
minimum exceeds `X0`), clearly documented as a deviation. For the *main theorem*
we use the sound Simons–de Weger / Legendre route, which never needs Theorem 21's
tail at all and yields `m ≤ 82`. The theorem `m ≤ 91` itself is very likely true
(Simons–de Weger established `m ≤ 68` by other means); it is *this proof* of the
`82→91` extension that does not go through.

*(A charitable possibility we could not rule out: the paper's Sagemath worksheet
may compute `∑T` by a correct route, with only the printed prose flawed.)*

---

## External hypotheses

The main theorem `no_m_cycle_le_82` is proved *relative to two external cited
facts*, both entered as **explicit hypotheses** (not axioms, not `sorry`):

1. **Barina's no-small-cycle bound** (`hbound`): every element of a nontrivial
   cycle exceeds `X0 = 704·2⁶⁰ ≈ 8.1·10²⁰`. This is a large but finite verified
   computation (D. Barina, *Convergence verification of the Collatz problem*,
   J. Supercomputing 77 (2021)); it is the standard input used throughout the
   Hercher/Simons–de Weger line of work.

2. **The Simons–de Weger upper bound** (`hSdW`): `K < 1.4784·m·δ^m`
   (Simons–de Weger, Acta Arith. 117 (2005), Theorem 3; cited by Hercher as
   "Theorem 3 in [12]").

The second hypothesis is external **of necessity, not convenience.** Its proof is
a collision of two bounds on the linear form `Λ = (K+L)·log2 − K·log3`: an
*elementary* upper bound on `Λ` that is exponentially small in `K` (essentially
our `lemma20` chained — this is where the `δ^m` originates), against a lower
bound on `Λ` that decays only *polynomially* (`Λ > C·K⁻¹³·³`). That lower bound
comes solely from **Rhin's effective linear-forms-in-two-logarithms** estimate
for `|x·log2 + y·log3|`. No sub-exponential lower bound on `Λ` is available by
elementary means (the trivial `Λ > 2⁻⁽ᴷ⁺ᴸ⁾` decays *faster* than the upper
bound and yields nothing), and a looser constant does not help — the
transcendence-free constant is `≈ 18`, which overshoots our `K < q₃₆` ceiling
by roughly 9×.

Mathlib currently has **no** effective linear forms in logarithms (no Baker,
Rhin, Laurent–Mignotte–Nesterenko, or Matveev — only qualitative
Lindemann–Weierstrass and Liouville). Formalizing the required two-logarithm
bound with explicit constants would be a standalone, multi-month contribution,
larger than this entire development. Keeping `hSdW` as one named, peer-reviewed
hypothesis is therefore the honest and standard treatment.

Note the **lower** bound on `K` — the other half of the argument — is proved
here *without any transcendence*, via Legendre's theorem and the certified
continued fraction of δ (`legendre_contradiction'` + `CFDepth36`).

## Fidelity findings

Two constants in the paper are PDF-rendering garbles, confirmed against the clean
v3 source and corrected in the formalization:

- **Theorem 16 constant** — rendered "3·log 2"; the correct, proved constant is
  `1/(3K·log 2)`.
- **Theorem 21 index** — rendered `k_i ≤ log(n_{i+1})/log2`; by Definition 6
  (`kᵢ` = o-steps following `nᵢ`) and Lemma 8 this is `log(nᵢ + 1)/log2`, a
  subscript garble, consistent with the proof's own next line.

---

## Hurdles and gotchas

1. **`GenContFract.of` does not kernel-reduce on `ℚ`.** `decide`/`rfl` get stuck
   on `Rat` operations (well-founded recursion behind `gcd`), and `native_decide`
   is banned for soundness. Concrete `dens`/`partDens` facts must be proved by
   explicit Gauss-map unfolding, or sidestepped via the Legendre route
   (`Real.exists_rat_eq_convergent`) plus certified rational convergents.

2. **Certified high-precision log₂3.** Reaching `10⁻⁴³` on δ (needed for the deep
   CF convergents) uses `Real.abs_log_sub_add_sum_range_le` at series order
   ~150 for log 2 and the faster identity `log 3 = log 2 + Σ (1/3)^k/k`
   (order ~95) for log 3 — sidestepping the infeasible `3^q > 2^p` route, whose
   integers would have ~10²² digits.

3. **The Theorem 21 tail (above)** — the central mathematical hurdle, resolved by
   an honest weaker bound plus the sound Legendre route for the main theorem.

4. **Independent kernel re-verification.** Every subagent result was
   re-checked by the orchestrator (compile + `#print axioms` + statement-fidelity
   against the authored theorem), never trusted from self-reports. One early
   agent reported a false "solved" that depended on `sorryAx`; it was caught this
   way.

---

## Statistics

- **Lean version**: 4.32.0
- **Mathlib version**: v4.32.0
- **Modules**: 14
- **Total lines**: 6354
- **`sorry` count**: 0
- **Custom `axiom` count**: 0 (axiom footprint ⊆ `{propext, Classical.choice, Quot.sound}`)
- **`native_decide` count**: 0
- **Full library build**: `lake build Collatz` succeeds (8670 jobs)
- **Main theorem**: `no_m_cycle_le_82` — no Collatz *m*-cycle for **m ≤ 82**
  (rigorous; Barina's `X0 = 704·2⁶⁰` and the Simons–de Weger upper bound
  `K < 1.4784·m·δ^m` as the two explicit external hypotheses)

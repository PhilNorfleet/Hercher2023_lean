# Collatz *m*-cycles — formalization of Hercher (2023)

A Lean 4 / Mathlib formalization of the analytic and continued-fraction machinery
of

> C. Hercher, *There are no Collatz m-Cycles with m ≤ 91*,
> J. Integer Sequences **26** (2023), Art. 23.3.5 ([arXiv:2201.00406](https://arxiv.org/abs/2201.00406)).

**Machine-verified main theorem** (`Collatz/MainTheorem.lean`):

```lean
theorem no_m_cycle_le_82 … : False   -- no Collatz m-cycle with m ≤ 82
```

proved at **0 `sorry`, 0 custom axioms, 0 `native_decide`** (axiom footprint ⊆
`{propext, Classical.choice, Quot.sound}`), with Barina's `X0 = 704·2⁶⁰` and the
Simons–de Weger upper bound `K < 1.4784·m·δ^m` as the two explicit external
hypotheses.

> **The headline number is `m ≤ 82`, not the paper's `m ≤ 91`.** The `82→91`
> extension relies on a step in Hercher's Theorem 21 that we found to be
> **erroneous**; `m ≤ 82` is the honest ceiling reachable from the paper's sound
> lemmas. The full analytic engine, Corollary 17, and Lemma 22 *are* formalized.
> See **[`SUMMARY.md`](SUMMARY.md)** for the complete write-up, the Theorem 21
> error, and the external-hypothesis discussion.

## Build

```bash
lake exe cache get   # fetch the Mathlib cache
lake build           # build the whole library
```

Requires Lean 4 `v4.32.0` and Mathlib `v4.32.0` (via elan).

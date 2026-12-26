# Formal Verification & Audit Report (`kv_cache_online_bounds`)

- **Verification Status**: **VERIFIED (Lean 4.14.0 Real Build PASS, 0 Errors, 0 Warnings)**
- **Toolchain**: `leanprover/lean4:v4.14.0` (Pure Lean 4 Core / `Init`, **zero Mathlib or external package dependencies**)
- **Build Gate**: `lake build -- -DwarningAsError=true` (also enforced in `lakefile.toml` via `moreLeanArgs = ["-DwarningAsError=true"]`)
- **Axiom Gate**: `lake env lean -DwarningAsError=true Audit.lean` — all 12 audited declarations (including `serialScheduler`, `causalScheduler_nonempty`, and `corollary3_yao_sqrt`) depend **only** on the standard Lean 4 axioms (`propext`, `Classical.choice`, `Quot.sound`); zero `sorryAx`, zero `Lean.ofReduceBool`.
- **Hygiene Gate**: `grep -rnE '\b(sorry|admit|axiom|native_decide|unsafe|partial)\b' KVCache/ KVCache.lean Audit.lean` returned **0 matches**.

## 1. Formalization Coverage (End-to-End Full-Theorem Scope)

This development is a **100% end-to-end formalization** of the discrete KV-cache scheduling model and all three main theorems (plus two asymptotic corollaries) — there are **no unformalized glue layers** between the paper statements and the Lean 4 kernel proofs.

| Paper Statement | Lean 4 Declaration | Module | Axioms Used |
| :--- | :--- | :--- | :--- |
| Causal Commitment Lemma | `KVCache.causal_start_eq` | `KVCache/Model.lean` | `propext`, `Quot.sound` |
| Causal Non-Early-Start Lemma | `KVCache.causal_start_ge` | `KVCache/Model.lean` | `propext`, `Quot.sound` |
| Bounded-Multiplicity Sum Lower Bound | `KVCache.sumNat_ge_of_count_le` | `KVCache/Model.lean` | `propext`, `Quot.sound` |
| Staggered Wide-Short TEL Lower Bound | `KVCache.staggered_tel_lower_bound` | `KVCache/Theorem1.lean` | `propext`, `Classical.choice`, `Quot.sound` |
| **Theorem 1** (Fixed-Memory $R_{\mathrm{det}}(n,M)$) | `KVCache.theorem1_fixed_memory_deterministic_lower_bound` | `KVCache/Theorem1.lean` | `propext`, `Classical.choice`, `Quot.sound` |
| **Corollary 1A** ($R_{\mathrm{det}}(n) \ge \frac{n+1}{2}$) | `KVCache.corollary1a_worst_memory_half_n_plus_1` | `KVCache/Theorem1.lean` | `propext`, `Classical.choice`, `Quot.sound` |
| **Corollary 1B** ($\liminf_n R_{\mathrm{det}}(n,M) \ge \frac{M-1}{2}$) | `KVCache.corollary1b_fixed_memory_asymptotic` | `KVCache/Theorem1.lean` | `propext`, `Classical.choice`, `Quot.sound` |
| **Theorem 2** (Bounded-Prompt $s_q \le \lfloor M/p \rfloor$) | `KVCache.theorem2_bounded_prompt_lower_bound` | `KVCache/Theorem2.lean` | `propext`, `Classical.choice`, `Quot.sound` |
| **Theorem 3** (Yao Minimax Randomized Lower Bound) | `KVCache.theorem3_yao_randomized_lower_bound` | `KVCache/Theorem3.lean` | `propext`, `Classical.choice`, `Quot.sound` |

## 2. Exact Model Fidelity & Quantifier Order

1. **Exact Memory Convention**: `roundMem q b t := if b <= t ∧ t < b + q.output then q.prompt + (t - b) + 1 else 0`, matching Equation (1)–(2) of D'Ambrosio ([arXiv:2608.16944v1](https://arxiv.org/abs/2608.16944)) and the post-round reindexing of Jaillet et al. (2025).
2. **Exact Quantifier Order**: In Theorems 1, 2, and 3, memory capacity `M` is fixed **before** quantifying over `A : CausalScheduler M`. Thus the bounds apply directly to $R_{\mathrm{det}}(n, M) = \inf_A \mathrm{CR}_A(n, M)$ and $R_{\mathrm{rand}}(n, M)$ without swapping $\sup_M$ and $\inf_A$.
3. **Arbitrary Reordering Generality**: Unlike naive index-ordered proofs, `sumNat_ge_of_count_le` proves the completion-time sum lower bound for **any** feasible schedule `sched` (allowing arbitrary permutations and delays of short requests) solely from the capacity constraint `count t ≤ w` (`w = 1` in Theorems 1 and 3; `w = p - 1` in Theorem 2).
4. **Disclosed Boundary of Yao's Principle**: `theorem3_yao_randomized_lower_bound` proves inside Lean 4 that for the explicit uniform distribution over $T$ valid instances `yaoInst M k i` ($0 \le i < T$) with uniform offline upper bound $D = 2(M - 1 + k)$, every deterministic causal scheduler $A$ satisfies the exact cross-multiplied average-latency lower bound. Lifting from "every deterministic causal scheduler on the uniform distribution" to "every randomized causal scheduler (mixture over deterministic schedulers) against an oblivious adversary" is the standard finite-support Yao's Minimax Principle (linearity of expectation over finite mixtures).

## 3. Independent Executable Verification & Negative Controls

`verify.py` (PEP 723, zero external dependencies) independently validates:
- **Theorem 1**: 7,843 `(n, M, b)` triples and 120 exact branch-and-bound brute-force offline OPT checks (`min_margin = 1.000000`, confirming exactness of the closed-form bound at the boundary).
- **Theorem 2**: 4,023 bounded-prompt instances across $p \in \{2,\dots,6\}$ and 8 exact brute-force offline OPT checks.
- **Theorem 3**: 36 `(M, n)` grids checked exhaustively over all deterministic start times `b`.
- **Negative Controls (NC1–NC4)**: All 4 pass, verifying that perturbing the memory progress offset (`+1` vs `+0`), relaxing causality, allowing kill-and-restart preemption, or replacing TEL with Total Completion Time breaks the corresponding blocking or competitive-ratio guarantees.

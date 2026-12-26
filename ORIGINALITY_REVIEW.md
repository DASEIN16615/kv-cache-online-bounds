# Originality & Prior-Art Review (`kv_cache_online_bounds`)

- **Review Date**: 2026-12-02
- **Target Track**: **Track M (Pure Algorithms / Theoretical CS Increment)** with 100% Lean 4 Core end-to-end formalization.

## 1. Primary Baseline & Novelty Delta

The closest prior work is Ian D'Ambrosio, *A Tight Linear Deterministic Competitive Ratio for Fully Online KV-Cache Scheduling* ([arXiv:2608.16944v1](https://arxiv.org/abs/2608.16944), August 14, 2026), which closed the polynomial gap left by Jaillet et al. (2025) by proving $\frac{n-1}{12} \le R_{\mathrm{det}}(n) \le n$ at the single quadratic memory point $M = 2(n-1)n$.

In Section 1 and Section 6, D'Ambrosio explicitly listed four open questions:
1. Determine the tight two-parameter fixed-memory dependence of $R_{\mathrm{det}}(n, M)$ for arbitrary fixed $M$ (including small fixed $M$).
2. Determine whether bounded prompt sizes ($s_q \le \alpha M$, as opposed to $s_q = M/2$) change the asymptotic behavior.
3. Optimize the non-tight constants ($1/12$ vs $1$).
4. Understand randomized / non-deterministic regimes.

### Concrete Contributions Beyond `arXiv:2608.16944v1`

| Dimension | D'Ambrosio ([arXiv:2608.16944v1](https://arxiv.org/abs/2608.16944)) | This Work (`kv_cache_online_bounds`) |
| :--- | :--- | :--- |
| Fixed-memory $R_{\mathrm{det}}(n, M)$ | Only at $M = 2(n-1)n$ | **All** $n \ge 2$ and **all** $M \ge 3$: $R_{\mathrm{det}}(n, M) \ge \frac{n(M-1) + (M-3)}{2n + 2M - 5}$ |
| Small fixed $M$ ($n \to \infty$) | Open | $\liminf_{n \to \infty} R_{\mathrm{det}}(n, M) \ge \frac{M - 1}{2}$ for every $M \ge 3$ |
| Worst-over-memory $R_{\mathrm{det}}(n)$ | $\frac{n - 1}{12} \le R_{\mathrm{det}}(n) \le n$ | $\frac{n + 1}{2} \le R_{\mathrm{det}}(n) \le n$ (**6x** asymptotic tightening; **18x** at $n=2$) |
| Bounded prompt $s_q \le \lfloor M/p \rfloor$ | Open | Linear hardness persists: $R_{\mathrm{det}}^{(s \le M/p)}(n,M) \ge \frac{(M-1)+(n-1)\lfloor M/p \rfloor}{2(M-1)+2(n-1)} = \Omega(n/p)$ |
| Randomized $R_{\mathrm{rand}}(n, M)$ | Not addressed | Uniform $T$-branch Yao minimax bound: $R_{\mathrm{rand}}(n, M) \ge \Omega\bigl(\frac{M\sqrt{n}}{M+n}\bigr)$, hence $R_{\mathrm{rand}}(n) = \Omega(\sqrt{n})$ |
| Lean 4 formalization | Lean 4.32.2 + Mathlib | **Pure Lean 4.14.0 Core** (zero Mathlib, builds in seconds) |

## 2. Prior-Art & Scooping Check (Sep–Dec 2026)

Literature searches across arXiv (`cs.DS`), OpenReview, and ResearchGate through **2026-12-02** confirmed:
- Feng, Liu, Yang, and Zhang ([arXiv:2607.09248v1](https://arxiv.org/abs/2607.09248), July 2026) study non-clairvoyant KV-cache scheduling with **kill-and-restart preemption** minimizing total completion time $\sum C_q$, a strictly different model and objective (see our Negative Controls NC3 and NC4).
- Ao, Luo, Simchi-Levi, and Wang ([arXiv:2504.11320v4](https://arxiv.org/abs/2504.11320), June 2026) study fluid-guided stochastic arrivals rather than adversarial online TEL.
- No subsequent paper between August 14, 2026 and December 2, 2026 resolves the fixed-memory function $R_{\mathrm{det}}(n, M)$, the bounded-prompt regime $s_q \le M/p$, or the oblivious-adversary randomized lower bound $R_{\mathrm{rand}}(n, M)$ in the nonpreemptive adversarial TEL model.

## 3. Honest Limitations & Future Directions

1. **Gap between lower and upper bounds**: For fixed $M$, we prove $R_{\mathrm{det}}(n, M) \ge \Omega(\min(n, M))$, while the uniform serial upper bound gives $R_{\mathrm{det}}(n, M) \le n$. Determining whether a work-conserving batching scheduler achieves $O(M)$ for fixed $M$ and large $n$ remains an attractive open problem.
2. **Randomized upper bound**: Our Theorem 3 establishes $R_{\mathrm{rand}}(n) = \Omega(\sqrt{n})$; determining whether a randomized causal scheduler can achieve $O(\sqrt{n})$ or whether $R_{\mathrm{rand}}(n) = \Theta(n)$ remains open.

# Fixed-Memory, Bounded-Prompt, and Randomized Lower Bounds for Fully Online KV-Cache Scheduling

End-to-end machine-checked proofs in **pure Lean 4.14.0 Core** (zero Mathlib dependency) plus an independent PEP 723 Python verification and negative-control suite extending Ian D'Ambrosio ([arXiv:2608.16944v1](https://arxiv.org/abs/2608.16944), 2026).

> **R2.1 Verification Status (`VERIFIED`)**: All R2 fixes (`ValidInstance` `reqId` `Nodup` constraint, explicit `serialScheduler` / `causalScheduler_nonempty` witness, `corollary3_yao_sqrt` with pure-Core `natSqrt` + `natSqrt_spec`, independent LaTeX theorem counters) are **verified under Lean 4.14.0 (`-DwarningAsError=true`)**, with `Audit.lean` confirming all 12/12 declarations use only standard axioms (`propext`, `Classical.choice`, `Quot.sound`) and `verify.py` passing all checks + NC1–NC4.

## Main Results

1. **Theorem 1 (Fixed-Memory Two-Parameter Deterministic Lower Bound)**: For every $n \ge 2$ and every fixed memory $M \ge 3$,
   $$R_{\mathrm{det}}(n, M) \ge \frac{n(M - 1) + (M - 3)}{2n + 2M - 5}.$$
   - **Corollary 1A**: $R_{\mathrm{det}}(n) \ge \frac{n+1}{2}$ for all $n \ge 2$ (a **6x** asymptotic tightening over D'Ambrosio's $\frac{n-1}{12}$, and **18x** at $n=2$).
   - **Corollary 1B**: $\liminf_{n \to \infty} R_{\mathrm{det}}(n, M) \ge \frac{M-1}{2}$ for every fixed $M \ge 3$.
2. **Theorem 2 (Bounded-Prompt Hardness)**: Even restricting every request prompt to $s_q \le \lfloor M/p \rfloor$ (for any integer $p \ge 2$ and $M \ge \max(4, p(p-1))$), linear $\Omega(n/p)$ hardness persists.
3. **Theorem 3 (Randomized Online Lower Bound via Yao's Principle)**: Against an oblivious adversary, an explicit uniform $T$-branch distribution yields $R_{\mathrm{rand}}(n, M) = \Omega\bigl(\frac{M\sqrt{n}}{M+n}\bigr)$ and $R_{\mathrm{rand}}(n) = \Omega(\sqrt{n})$.

## Quick Reproduction

```bash
# 1. Build Lean 4 project (warnings as errors, zero Mathlib needed)
lake build -- -DwarningAsError=true

# 2. Verify kernel axioms (only standard Lean 4 axioms: propext, Classical.choice, Quot.sound)
lake env lean -DwarningAsError=true Audit.lean

# 3. Run independent Python verifier + exact brute-force OPT + 4 negative controls
uv run verify.py
# (or: python3 verify.py)

# 4. Verify archive integrity
sha256sum -c SHA256SUMS
```

## Directory Layout

- `KVCache/Model.lean`: Exact discrete KV-cache scheduling model, causality lemmas, and bounded-multiplicity counting lemma (`sumNat_ge_of_count_le`).
- `KVCache/Theorem1.lean`: Staggered wide-short family, Theorem 1, Corollary 1A, and Corollary 1B.
- `KVCache/Theorem2.lean`: Bounded-prompt wave family and Theorem 2.
- `KVCache/Theorem3.lean`: Uniform $T$-branch Yao distribution and Theorem 3.
- `Audit.lean`: `#print axioms` audit for all 12 audited declarations (including `serialScheduler`, `causalScheduler_nonempty`, and `corollary3_yao_sqrt`).
- `verify.py`: Independent PEP 723 Python verifier with branch-and-bound offline OPT solver and 4 negative controls (NC1–NC4).
- `records/`: Captured Lean 4 build/axiom log (`lean_audit.log`) and Python verification summary (`verify_results.json`).
- `paper.tex` / `paper.pdf`: Complete research manuscript.
- `FORMAL_VERIFICATION.md`, `ORIGINALITY_REVIEW.md`, `proof.zh.md`: Verification, originality, and Chinese proof guide.

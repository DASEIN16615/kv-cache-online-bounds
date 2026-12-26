# 中文证明导读：全在线 KV-Cache 调度的固定内存界、受限 Prompt 界与随机化下界

本文档面向协调者与读者，以直观、严谨的方式梳理本工程在纯 Lean 4 标准库（v4.14.0）中端到端机器验证的三个核心定理。

## 1. 精确模型回顾

给定固定整数显存容量 $M \ge 2$，每个请求 $q = (a_q, s_q, o_q)$ 在到达时刻 $a_q \ge 0$ 才被在线调度器获知，其中 $s_q \ge 1$ 为 prompt 长度，$o_q \ge 1$ 为输出 token 数，且满足 $s_q + o_q \le M$。
- 若 $q$ 在第 $b_q \ge a_q$ 轮启动（不可抢占、不可暂停），则在活跃轮次 $t \in [b_q, b_q + o_q - 1]$ 占用显存 $s_q + (t - b_q) + 1$，并于 $C_q = b_q + o_q$ 完成。
- 任意轮次 $t$ 所有活跃请求的显存之和不得超过 $M$。
- 目标为最小化总端到端延迟 $\mathrm{TEL}(I) = \sum_{q \in I} (C_q - a_q)$。
- **因果性（Causality）**：若两个实例在时刻 $t$ 及之前揭示的请求前缀完全一致，则确定性在线调度器对已揭示请求“是否在 $t$ 之前启动”的决策必须完全一致。

## 2. 定理 1：任意固定内存 $M \ge 3$ 的双参数确定性下界与 6 倍常数收紧

**核心技巧（错峰宽短请求族）**：
原论文 [arXiv:2608.16944v1](https://arxiv.org/abs/2608.16944) 将 $k$ 个宽短请求同时在 $b + M/2$ 释放，这迫使离线最优解自身也要支付 $\Theta(k^2)$ 的排队代价，从而不得不把内存抬高到 $M = 2k(k+1)$ 才能压住 $k^2$ 项。

我们的关键洞察是**将宽短请求逐轮错峰释放**：
1. 在 $t = 0$ 释放单个长请求 $L = (0, 1, M-1)$，记确定性因果调度器 $A$ 在单请求实例 $\{L\}$ 上的启动时刻为 $b$。
2. 在 $r = b + 1$ 起，逐轮释放 $k = n - 1$ 个满宽单 token 短请求 $S_j = (b + 1 + j, M - 1, 1)$（$j = 0, \dots, k-1$）。
3. **因果锁定**：$t \le b$ 时新实例与 $\{L\}$ 前缀完全相同，故 $A$ 必在 $b$ 启动 $L$（活跃于 $[b, b+M-2]$，每轮至少占 2 单位显存）。
4. **阻塞与互斥**：每个 $S_j$ 活跃时占用 $M$ 单位显存，既无法与 $L$ 重叠（$M + 2 > M$），也无法彼此重叠（每轮最多 1 个）。通过 Lean 中对任意重排成立的计数引理 `sumNat_ge_of_count_le`（$w = 1$），全部短请求完工时刻之和满足 $2\sum b_{S_j} \ge 2k(b+M-1) + k(k-1)$，减去到达时刻之和 $2k(b+1) + k(k-1)$，净得 $\mathrm{TEL}(I; A) \ge b + n(M - 1)$。
5. **离线双分支比较**：
   - 若 $b \ge M - 2$：离线先在 $0$ 跑 $L$（$M-1 \le b+1$ 完工），再按到达时刻零等待跑全部 $S_j$，$\mathrm{OPT} \le M - 1 + k$。
   - 若 $b \le M - 3$：离线先零等待跑全部 $S_j$（$b+1+k$ 完工），再跑 $L$，$\mathrm{OPT} \le 2k + M + b$。
6. 合并两分支即得对**任意 $n \ge 2, M \ge 3$**：
   $$R_{\mathrm{det}}(n, M) \ge \frac{n(M - 1) + (M - 3)}{2n + 2M - 5}.$$
   - 令 $M \to \infty$ 得 $R_{\mathrm{det}}(n) \ge \frac{n+1}{2}$（较原论文 $\frac{n-1}{12}$ 渐近收紧 **6 倍**，$n=2$ 时收紧 **18 倍**）；
   - 固定任意 $M \ge 3$ 令 $n \to \infty$ 得 $\liminf_n R_{\mathrm{det}}(n, M) \ge \frac{M-1}{2}$。

## 3. 定理 2：受限 Prompt 体制（$s_q \le \lfloor M/p \rfloor$）仍保持线性难度

针对原论文 Section 6 提出的“限制 prompt 大小是否改变渐近复杂度”问题：对任意整数 $p \ge 2$ 及 $M \ge \max(4, p(p-1))$，取 $s = \lfloor M/p \rfloor$、每波并发数 $w = p - 1$，在 $r = b + M - s$ 起逐波释放 $m$ 波共 $k = m(p-1)$ 个请求 $S_{u,v} = (r + u, s, 1)$。
- $L$ 在 $t \ge r$ 时占显存 $\ge M - s + 2$，与 $S_{u,v}$（占 $s + 1$）之和 $\ge M + 3 > M$，全部短请求被阻塞至 $b + M - 1$ 之后；
- 由于 $p(s+1) > M$，每轮最多并发 $w = p - 1$ 个短请求；而 $(p-1)(s+1) \le M$，故离线调度恰好每轮零等待消化一整波；
- 再次调用通用计数引理 `sumNat_ge_of_count_le`（$w = p - 1$），得 $\mathrm{TEL}(I; A) \ge (b + M - 1) + k \cdot \lfloor M/p \rfloor$，而 $\mathrm{OPT} \le 2(M - 1) + 2k$，证得 $R_{\mathrm{det}}^{(s \le M/p)}(n, M) \ge \frac{(M-1) + (n-1)\lfloor M/p \rfloor}{2(M-1) + 2(n-1)} = \Omega(n/p)$。

## 4. 定理 3：对抗无知敌手（Oblivious Adversary）的随机化下界（Yao 极小极大原理）

固定 $M \ge 4$、$n = k + 1 \ge 2$、分支数 $T \ge 2$，步长 $h = \lfloor M/2 \rfloor$。构造在 $T$ 个错峰实例 $I_i = \mathrm{instStaggered}(M, k, 1 + i h)$（$i = 0, \dots, T-1$）上的均匀分布：
- 所有分支均满足统一离线最优上界 $\mathrm{OPT}(I_i) \le 2(M - 1 + k)$；
- 对任意确定性因果调度器 $A$（单请求启动时刻为 $b$）：
  - 若 $b < 1 + (T - 1)h$，取 $i^* = \lfloor (b + h - 1)/h \rfloor < T$，则 $b < r_{i^*} \le b + h$，仅该分支就迫使 $A$ 支付 $\ge k(M - h)$；
  - 若 $b \ge 1 + (T - 1)h$，则对每个分支 $i$，由 `causal_start_ge` 知 $A$ 在 $r_i$ 之前不能启动 $L$，故分支 $i$ 支付 $\ge (M + k) + i h$，对 $T$ 个分支求和得 $2\sum \mathrm{TEL} \ge T(2(M+k) + (T-1)h)$。
- 取 $T = \lfloor \sqrt{k} \rfloor + 1$ 平衡两分支，由 Yao 极小极大原理立得 $R_{\mathrm{rand}}(n, M) \ge \Omega\bigl(\frac{M\sqrt{n}}{M+n}\bigr)$，从而 $R_{\mathrm{rand}}(n) = \Omega(\sqrt{n})$。

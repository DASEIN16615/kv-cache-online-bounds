/-
  KVCache/Theorem3.lean
  Theorem 3: Oblivious-Adversary Randomized Lower Bound via Yao's Minimax Principle.
  For every fixed memory M >= 4, n = k + 1 >= 2, and branch count T >= 2,
  constructs an explicit uniform T-branch distribution of valid n-request instances
  with uniform offline optimum bound D = 2 * (M - 1 + k), and proves that EVERY
  deterministic causal scheduler A incurs average competitive ratio >= Omega(M*sqrt(n)/(M+n)).
  Pure Lean 4 Core (v4.14.0), zero Mathlib dependency.
-/

import KVCache.Theorem1

namespace KVCache

/-- Release time of the i-th branch in the uniform Yao distribution. -/
def yaoRelease (M i : Nat) : Nat :=
  1 + i * (M / 2)

/-- The i-th branch instance in the uniform Yao distribution. -/
def yaoInst (M k i : Nat) : Instance :=
  instStaggered M k (yaoRelease M i)

/-- The offline comparator schedule for branch i. -/
def yaoOpt (M k i : Nat) : Nat → Nat :=
  if M - 1 ≤ yaoRelease M i then compLate1 (yaoRelease M i)
  else compEarly1 k (yaoRelease M i)

theorem yaoInst_valid {M : Nat} (hM : 4 ≤ M) (k i : Nat) :
    ValidInstance M (yaoInst M k i) :=
  instStaggered_valid (by omega) k (yaoRelease M i)

theorem yaoInst_length (M k i : Nat) :
    (yaoInst M k i).length = k + 1 :=
  instStaggered_length M k (yaoRelease M i)

theorem yaoOpt_feasible {M : Nat} (hM : 4 ≤ M) (k i : Nat) :
    Feasible M (yaoInst M k i) (yaoOpt M k i) := by
  unfold yaoOpt yaoInst
  by_cases h : M - 1 ≤ yaoRelease M i
  · simp only [h, ↓reduceIte]
    exact compLate1_feasible (by omega) h
  · simp only [h, ↓reduceIte]
    exact compEarly1_feasible (by omega)

theorem yaoOpt_tel_pos {M k i : Nat} (hM : 4 ≤ M) :
    0 < tel (yaoInst M k i) (yaoOpt M k i) := by
  unfold yaoOpt yaoInst
  by_cases h : M - 1 ≤ yaoRelease M i
  · simp only [h, ↓reduceIte, compLate1_tel]; omega
  · simp only [h, ↓reduceIte, compEarly1_tel]; omega

/-- Uniform offline optimum upper bound across ALL branches i:
    tel (yaoInst M k i) (yaoOpt M k i) <= 2 * (M - 1 + k). -/
theorem yaoOpt_tel_le {M k i : Nat} :
    tel (yaoInst M k i) (yaoOpt M k i) ≤ 2 * (M - 1 + k) := by
  unfold yaoOpt yaoInst
  by_cases h : M - 1 ≤ yaoRelease M i
  · simp only [h, ↓reduceIte, compLate1_tel]; omega
  · simp only [h, ↓reduceIte, compEarly1_tel]; omega

/-- In any feasible schedule for instStaggered M k r where L starts at >= r,
    total TEL is at least (r + M - 1) + k. -/
theorem staggered_tel_ge_of_late_long {M k r : Nat}
    {sched : Nat → Nat} (hF : Feasible M (instStaggered M k r) sched)
    (hL : r ≤ sched 0) :
    (r + M - 1) + k ≤ tel (instStaggered M k r) sched := by
  unfold tel instStaggered
  simp only [List.map_cons, sumNat_cons, longReq, Nat.sub_zero]
  rw [List.map_map]
  have hshorts : k ≤ sumNat ((List.range k).map
      ((fun q => (sched q.reqId + q.output) - q.arrival) ∘ shortReq1 M r)) := by
    have h1 : sumNat ((List.range k).map (fun _ => 1)) ≤
        sumNat ((List.range k).map
          ((fun q => (sched q.reqId + q.output) - q.arrival) ∘ shortReq1 M r)) := by
      apply sumNat_le_sumNat
      intro j hj
      have hj' : j < k := List.mem_range.mp hj
      have hmem_j : shortReq1 M r j ∈ instStaggered M k r := by
        simp only [instStaggered, List.mem_cons, List.mem_map, List.mem_range]
        exact Or.inr ⟨j, hj', rfl⟩
      have harr : r + j ≤ sched (j + 1) := hF.1 (shortReq1 M r j) hmem_j
      simp only [Function.comp_apply, shortReq1]
      omega
    rw [sumNat_const, List.length_range, Nat.mul_one] at h1
    exact h1
  omega

/-- Helper: sum_{i=0}^{T-1} (i * h) = sumNat (List.range T) * h. -/
theorem sumNat_range_mul (T h : Nat) :
    sumNat ((List.range T).map (fun i => i * h)) = sumNat (List.range T) * h := by
  induction T with
  | zero => simp [sumNat]
  | succ T ih =>
    rw [List.range_succ, List.map_append, sumNat_append, sumNat_append]
    simp only [List.map_cons, List.map_nil, sumNat_cons, sumNat_nil, Nat.add_zero]
    rw [ih, Nat.add_mul]

/-- Helper: 2 * sum_{i=0}^{T-1} (c + i * h) = T * (2 * c + (T - 1) * h). -/
theorem two_mul_sumNat_arith (T c h : Nat) :
    2 * sumNat ((List.range T).map (fun i => c + i * h)) =
      T * (2 * c + (T - 1) * h) := by
  have h1 := sumNat_map_add (List.range T) (fun _ => c) (fun i => i * h)
  rw [sumNat_const, List.length_range, sumNat_range_mul] at h1
  rw [h1, Nat.mul_add]
  have hr := two_mul_sumNat_range T
  calc 2 * (T * c) + 2 * (sumNat (List.range T) * h)
      = T * (2 * c) + (2 * sumNat (List.range T)) * h := by
          rw [Nat.mul_left_comm 2 T c, Nat.mul_assoc 2 (sumNat (List.range T)) h]
    _ = T * (2 * c) + (T * (T - 1)) * h := by rw [hr]
    _ = T * (2 * c) + T * ((T - 1) * h) := by rw [Nat.mul_assoc]
    _ = T * (2 * c + (T - 1) * h) := by rw [← Nat.mul_add]

/-- THEOREM 3 (Oblivious-Adversary Randomized Lower Bound via Yao's Minimax Principle):
    Fix M >= 4, k >= 1 (n = k + 1), and T >= 2.
    For EVERY deterministic causal scheduler A at fixed memory M:
    - Every branch i < T is a valid (k + 1)-request instance at memory M with a feasible
      offline schedule yaoOpt M k i whose TEL is positive and at most D = 2 * (M - 1 + k).
    - The sum of A's latencies over all T branches satisfies:
        min (2 * k * (M - M / 2)) (T * (2 * (M + k) + (T - 1) * (M / 2)))
          <= 2 * sum_{i=0}^{T-1} tel (yaoInst M k i) (A.sched (yaoInst M k i)). -/
theorem theorem3_yao_randomized_lower_bound
    (M k T : Nat) (hM : 4 ≤ M) (hT : 2 ≤ T) (A : CausalScheduler M) :
    (∀ i < T,
      (yaoInst M k i).length = k + 1 ∧
      ValidInstance M (yaoInst M k i) ∧
      Feasible M (yaoInst M k i) (yaoOpt M k i) ∧
      0 < tel (yaoInst M k i) (yaoOpt M k i) ∧
      tel (yaoInst M k i) (yaoOpt M k i) ≤ 2 * (M - 1 + k)) ∧
    Nat.min (2 * k * (M - M / 2)) (T * (2 * (M + k) + (T - 1) * (M / 2))) ≤
      2 * sumNat ((List.range T).map (fun i => tel (yaoInst M k i) (A.sched (yaoInst M k i)))) := by
  constructor
  · intro i _
    exact ⟨yaoInst_length M k i, yaoInst_valid hM k i, yaoOpt_feasible hM k i,
      yaoOpt_tel_pos hM, yaoOpt_tel_le⟩
  · have hh : 2 ≤ M / 2 := by omega
    let b := A.sched [longReq M] 0
    have hV_sing : ValidInstance M [longReq M] := by
      constructor
      · intro q hq
        simp only [List.mem_singleton] at hq
        subst hq
        exact longReq_valid (by omega)
      · simp
    by_cases hcase : b < 1 + (T - 1) * (M / 2)
    · -- Case 1: b < r_{T-1}. Pick i* = (b + M / 2 - 1) / (M / 2) < T.
      let iStar := (b + M / 2 - 1) / (M / 2)
      have hdiv_mod : (M / 2) * iStar + (b + M / 2 - 1) % (M / 2) = b + M / 2 - 1 :=
        Nat.div_add_mod (b + M / 2 - 1) (M / 2)
      have hmod_lt : (b + M / 2 - 1) % (M / 2) < M / 2 := Nat.mod_lt _ (by omega)
      have hi_comm : iStar * (M / 2) = (M / 2) * iStar := Nat.mul_comm iStar (M / 2)
      have h_b_lt_r : b < yaoRelease M iStar := by
        unfold yaoRelease
        rw [hi_comm]
        omega
      have h_r_le_bh : yaoRelease M iStar ≤ b + M / 2 := by
        unfold yaoRelease
        rw [hi_comm]
        omega
      have hi_lt_T : iStar < T := by
        have hTh : b + M / 2 - 1 < T * (M / 2) := by
          have s1 : T * (M / 2) = (T - 1) * (M / 2) + (M / 2) := by
            have s0 : T = (T - 1) + 1 := by omega
            calc T * (M / 2) = ((T - 1) + 1) * (M / 2) := by rw [← s0]
              _ = (T - 1) * (M / 2) + (M / 2) := Nat.succ_mul (T - 1) (M / 2)
          omega
        exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hTh)
      have hV_i : ValidInstance M (yaoInst M k iStar) := yaoInst_valid hM k iStar
      have hrev : revealedThrough b [longReq M] = revealedThrough b (yaoInst M k iStar) := by
        have h1 : revealedThrough b [longReq M] = [longReq M] := by
          unfold revealedThrough longReq; simp
        have h2 : revealedThrough b (yaoInst M k iStar) = [longReq M] :=
          revealedThrough_instStaggered h_b_lt_r
        rw [h1, h2]
      have hL_eq : A.sched (yaoInst M k iStar) 0 = b :=
        causal_start_eq A hV_sing hV_i (List.mem_cons_self _ _) (Nat.zero_le _) hrev
      have hF_i : Feasible M (yaoInst M k iStar) (A.sched (yaoInst M k iStar)) :=
        A.feasible (yaoInst M k iStar) hV_i
      have htel_i : (b + M - 1) + k * (b + M - yaoRelease M iStar) ≤
          tel (yaoInst M k iStar) (A.sched (yaoInst M k iStar)) :=
        staggered_tel_lower_bound (by omega) hF_i hL_eq h_b_lt_r (by omega)
      have hdelay : M - M / 2 ≤ b + M - yaoRelease M iStar := by omega
      have hk_delay : k * (M - M / 2) ≤ tel (yaoInst M k iStar) (A.sched (yaoInst M k iStar)) := by
        have hmul : k * (M - M / 2) ≤ k * (b + M - yaoRelease M iStar) :=
          Nat.mul_le_mul_left k hdelay
        omega
      have hmem_sum : tel (yaoInst M k iStar) (A.sched (yaoInst M k iStar)) ≤
          sumNat ((List.range T).map (fun i => tel (yaoInst M k i) (A.sched (yaoInst M k i)))) :=
        mem_le_sumNat (List.range T) (fun i => tel (yaoInst M k i) (A.sched (yaoInst M k i)))
          (List.mem_range.mpr hi_lt_T)
      have hmin : Nat.min (2 * k * (M - M / 2)) (T * (2 * (M + k) + (T - 1) * (M / 2))) ≤
          2 * k * (M - M / 2) := Nat.min_le_left _ _
      have hmul2 : 2 * k * (M - M / 2) = 2 * (k * (M - M / 2)) := Nat.mul_assoc 2 k (M - M / 2)
      omega
    · -- Case 2: b >= 1 + (T - 1) * (M / 2). For every i < T, A cannot start L before r_i.
      have hge_all : ∀ i ∈ List.range T,
          (M + k) + i * (M / 2) ≤ tel (yaoInst M k i) (A.sched (yaoInst M k i)) := by
        intro i hi
        have hiT : i < T := List.mem_range.mp hi
        have hri_le_b : yaoRelease M i ≤ b := by
          unfold yaoRelease
          have hih : i * (M / 2) ≤ (T - 1) * (M / 2) := Nat.mul_le_mul_right (M / 2) (by omega)
          omega
        have hV_i : ValidInstance M (yaoInst M k i) := yaoInst_valid hM k i
        have hrev_lt : ∀ t < yaoRelease M i,
            revealedThrough t [longReq M] = revealedThrough t (yaoInst M k i) := by
          intro t ht
          have h1 : revealedThrough t [longReq M] = [longReq M] := by
            unfold revealedThrough longReq; simp
          have h2 : revealedThrough t (yaoInst M k i) = [longReq M] :=
            revealedThrough_instStaggered ht
          rw [h1, h2]
        have hL_ge : yaoRelease M i ≤ A.sched (yaoInst M k i) 0 :=
          causal_start_ge A hV_sing hV_i (List.mem_cons_self _ _) rfl hri_le_b hrev_lt
        have hF_i : Feasible M (yaoInst M k i) (A.sched (yaoInst M k i)) :=
          A.feasible (yaoInst M k i) hV_i
        have htel_i : (yaoRelease M i + M - 1) + k ≤ tel (yaoInst M k i) (A.sched (yaoInst M k i)) :=
          staggered_tel_ge_of_late_long hF_i hL_ge
        have hr_unfold : yaoRelease M i = 1 + i * (M / 2) := rfl
        rw [hr_unfold] at htel_i
        omega
      have hsum_ge : sumNat ((List.range T).map (fun i => (M + k) + i * (M / 2))) ≤
          sumNat ((List.range T).map (fun i => tel (yaoInst M k i) (A.sched (yaoInst M k i)))) :=
        sumNat_le_sumNat (List.range T) _ _ hge_all
      have harith := two_mul_sumNat_arith T (M + k) (M / 2)
      have hmin : Nat.min (2 * k * (M - M / 2)) (T * (2 * (M + k) + (T - 1) * (M / 2))) ≤
          T * (2 * (M + k) + (T - 1) * (M / 2)) := Nat.min_le_right _ _
      omega


/-- Pure Lean 4 Core helper for exact integer floor square root `⌊√k⌋`. -/
def natSqrtAux (k : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => if (n + 1) * (n + 1) ≤ k then n + 1 else natSqrtAux k n

/-- Exact integer floor square root `⌊√k⌋` in pure Lean 4 Core. -/
def natSqrt (k : Nat) : Nat := natSqrtAux k k

theorem natSqrtAux_sq_le (k : Nat) : ∀ n, natSqrtAux k n * natSqrtAux k n ≤ k
  | 0 => Nat.zero_le k
  | n + 1 => by
    unfold natSqrtAux
    split
    · assumption
    · exact natSqrtAux_sq_le k n

theorem lt_succ_natSqrtAux_sq (k : Nat) :
    ∀ n, k < (n + 1) * (n + 1) → k < (natSqrtAux k n + 1) * (natSqrtAux k n + 1)
  | 0, h => h
  | n + 1, h => by
    unfold natSqrtAux
    split
    · exact h
    · rename_i hle
      exact lt_succ_natSqrtAux_sq k n (Nat.lt_of_not_ge hle)

theorem natSqrt_spec (k : Nat) :
    natSqrt k * natSqrt k ≤ k ∧ k < (natSqrt k + 1) * (natSqrt k + 1) := by
  refine ⟨natSqrtAux_sq_le k k, lt_succ_natSqrtAux_sq k k ?_⟩
  have h1 : k + 1 ≤ (k + 1) * (k + 1) := Nat.le_mul_of_pos_right (k + 1) (Nat.succ_pos k)
  omega

/-- Corollary 3 (Instantiated sqrt-k Yao bound): setting T = ⌊√k⌋ + 1 >= 2 yields
    an explicit O(M * sqrt(k)) lower bound on the sum of online TEL across T branches. -/
theorem corollary3_yao_sqrt
    (M k : Nat) (hM : 4 ≤ M) (hk : 1 ≤ k) (A : CausalScheduler M) :
    let T := natSqrt k + 1
    Nat.min (2 * k * (M - M / 2)) (T * (2 * (M + k) + (T - 1) * (M / 2))) ≤
      2 * sumNat ((List.range T).map (fun i => tel (yaoInst M k i) (A.sched (yaoInst M k i)))) := by
  have hT : 2 ≤ natSqrt k + 1 := by
    have hlt := (natSqrt_spec k).2
    cases hsq : natSqrt k with
    | zero => rw [hsq] at hlt; omega
    | succ _ => omega
  exact (theorem3_yao_randomized_lower_bound M k (natSqrt k + 1) hM hT A).2

end KVCache

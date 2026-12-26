/-
  KVCache/Theorem1.lean
  1. Staggered Wide-Short family, exact blocking & comparator feasibility.
  2. Theorem 1: Two-parameter fixed-memory deterministic lower bound R_det(n, M)
     for ALL n >= 2 and ALL M >= 3.
  3. Corollary 1A: 6x worst-memory tightening R_det(n) >= (n+1)/2 * D/(D+1) for all D >= 1.
  4. Corollary 1B: Fixed-memory asymptotic R_det(n, M) >= (M-1)/2 * D/(D+1) for fixed M >= 3.
  Pure Lean 4 Core (v4.14.0), zero Mathlib dependency.
-/

import KVCache.Model

namespace KVCache

/-- The memory-filling long request L = (0, 0, 1, M - 1). -/
def longReq (M : Nat) : Request :=
  ⟨0, 0, 1, M - 1⟩

/-- The j-th wide unit-output short request arriving at r + j with prompt M - 1. -/
def shortReq1 (M r j : Nat) : Request :=
  ⟨j + 1, r + j, M - 1, 1⟩

/-- The (k + 1)-request staggered wide-short instance at memory M with release offset r. -/
def instStaggered (M k r : Nat) : Instance :=
  longReq M :: (List.range k).map (shortReq1 M r)

theorem instStaggered_length (M k r : Nat) :
    (instStaggered M k r).length = k + 1 := by
  simp [instStaggered]

theorem longReq_valid {M : Nat} (hM : 2 ≤ M) : (longReq M).valid M := by
  refine ⟨Nat.le_refl 1, ?_, ?_⟩ <;> dsimp [longReq] <;> omega

theorem instStaggered_valid {M : Nat} (hM : 2 ≤ M) (k r : Nat) :
    ValidInstance M (instStaggered M k r) := by
  constructor
  · intro q hq
    simp only [instStaggered, List.mem_cons, List.mem_map, List.mem_range] at hq
    rcases hq with rfl | ⟨j, _, rfl⟩
    · exact longReq_valid hM
    · refine ⟨?_, Nat.le_refl 1, ?_⟩ <;> dsimp [shortReq1] <;> omega
  · simp only [instStaggered, List.map_cons, List.map_map, longReq, List.nodup_cons]
    constructor
    · intro hmem
      simp only [List.mem_map, List.mem_range, Function.comp_apply, shortReq1] at hmem
      rcases hmem with ⟨j, _, hj⟩
      omega
    · rw [List.Nodup, List.pairwise_map]
      exact List.Pairwise.imp (fun {x y} hne h => hne (by dsimp [shortReq1] at h; omega)) (List.nodup_range k)

theorem revealedThrough_instStaggered {M k r t : Nat} (ht : t < r) :
    revealedThrough t (instStaggered M k r) = [longReq M] := by
  unfold revealedThrough instStaggered
  simp only [List.filter_cons, longReq, Nat.zero_le, decide_True, ↓reduceIte]
  suffices h : ((List.range k).map (shortReq1 M r)).filter (fun q => decide (q.arrival ≤ t)) = [] by
    rw [h]
  rw [List.filter_eq_nil_iff]
  intro q hq
  simp only [List.mem_map, List.mem_range] at hq
  rcases hq with ⟨j, _, rfl⟩
  simp only [shortReq1, decide_eq_true_eq]
  omega

/-- Helper: totalMem of instStaggered splits into longReq + shorts. -/
theorem totalMem_instStaggered (M k r : Nat) (sched : Nat → Nat) (t : Nat) :
    totalMem (instStaggered M k r) sched t =
      roundMem (longReq M) (sched 0) t +
      sumNat (((List.range k).map (shortReq1 M r)).map (fun q => roundMem q (sched q.reqId) t)) := by
  rfl

/-- Blocking lemma: if L starts at b with b < r, no short can start before b + M - 1. -/
theorem staggered_short_ge_finish {M k r b : Nat} (hM : 2 ≤ M)
    {sched : Nat → Nat} (hF : Feasible M (instStaggered M k r) sched)
    (hL : sched 0 = b) (hbr : b < r) {j : Nat} (hj : j < k) :
    b + M - 1 ≤ sched (j + 1) := by
  have hmem_j : shortReq1 M r j ∈ instStaggered M k r := by
    simp only [instStaggered, List.mem_cons, List.mem_map, List.mem_range]
    exact Or.inr ⟨j, hj, rfl⟩
  have harr : r + j ≤ sched (j + 1) := hF.1 (shortReq1 M r j) hmem_j
  by_cases hge : b + M - 1 ≤ sched (j + 1)
  · exact hge
  · exfalso
    let t := sched (j + 1)
    have htot : totalMem (instStaggered M k r) sched t ≤ M := hF.2 t
    rw [totalMem_instStaggered] at htot
    have hL_mem : roundMem (longReq M) (sched 0) t ≥ 2 := by
      unfold roundMem longReq
      rw [hL]
      have hcond : b ≤ t ∧ t < b + (M - 1) := by omega
      simp only [hcond, and_self, ↓reduceIte]
      omega
    have hS_mem : roundMem (shortReq1 M r j) (sched (j + 1)) t = M := by
      unfold roundMem shortReq1
      have hcond : t ≤ t ∧ t < t + 1 := by omega
      simp only [hcond, and_self, ↓reduceIte]
      omega
    have hS_le : roundMem (shortReq1 M r j) (sched (j + 1)) t ≤
        sumNat (((List.range k).map (shortReq1 M r)).map (fun q => roundMem q (sched q.reqId) t)) := by
      have hmem_short : shortReq1 M r j ∈ (List.range k).map (shortReq1 M r) := by
        rw [List.mem_map]
        exact ⟨j, List.mem_range.mpr hj, rfl⟩
      exact mem_le_sumNat ((List.range k).map (shortReq1 M r))
        (fun q => roundMem q (sched q.reqId) t) hmem_short
    omega

/-- Mutual exclusion of shorts: at most 1 short request can start in any round t. -/
theorem staggered_short_count_le_one {M k r : Nat} (hM : 2 ≤ M)
    {sched : Nat → Nat} (hF : Feasible M (instStaggered M k r) sched) (t : Nat) :
    ((List.range k).map (fun j => sched (j + 1))).count t ≤ 1 := by
  have htot : sumNat ((List.range k).map (fun j => roundMem (shortReq1 M r j) (sched (j + 1)) t)) ≤ M := by
    have h1 := hF.2 t
    rw [totalMem_instStaggered] at h1
    rw [List.map_map] at h1
    have hfn : (fun q => roundMem q (sched q.reqId) t) ∘ shortReq1 M r =
        (fun j => roundMem (shortReq1 M r j) (sched (j + 1)) t) := rfl
    rw [hfn] at h1
    omega
  have hcnt := count_active_le_of_totalMem (List.range k)
    (fun j => roundMem (shortReq1 M r j) (sched (j + 1)) t) M M htot
  have hfilt_eq : (List.range k).filter (fun j => decide (M ≤ roundMem (shortReq1 M r j) (sched (j + 1)) t)) =
      (List.range k).filter (fun j => sched (j + 1) == t) := by
    congr 1
    funext j
    unfold roundMem shortReq1
    by_cases h : sched (j + 1) = t
    · subst h
      have hcond : sched (j + 1) ≤ sched (j + 1) ∧ sched (j + 1) < sched (j + 1) + 1 := by omega
      have hMle : M ≤ M - 1 + 1 := by omega
      simp [hcond, hMle]
    · have hcond : ¬ (sched (j + 1) ≤ t ∧ t < sched (j + 1) + 1) := by omega
      have hne : (sched (j + 1) == t) = false := beq_false_of_ne h
      simp [hcond, hne, show ¬ (M ≤ 0) by omega]
  rw [hfilt_eq, ← count_map_eq_length_filter] at hcnt
  by_cases hle : ((List.range k).map (fun j => sched (j + 1))).count t ≤ 1
  · exact hle
  · exfalso
    have h2 : 2 ≤ ((List.range k).map (fun j => sched (j + 1))).count t := by omega
    have hmul : 2 * M ≤ ((List.range k).map (fun j => sched (j + 1))).count t * M :=
      Nat.mul_le_mul_right M h2
    omega

/-- Core staggered TEL lower bound: if L starts at b with b < r and r <= b + M,
    then TEL(instStaggered M k r, sched) >= (b + M - 1) + k * (b + M - r). -/
theorem staggered_tel_lower_bound {M k r b : Nat} (hM : 2 ≤ M)
    {sched : Nat → Nat} (hF : Feasible M (instStaggered M k r) sched)
    (hL : sched 0 = b) (hbr : b < r) (hrb : r ≤ b + M) :
    (b + M - 1) + k * (b + M - r) ≤ tel (instStaggered M k r) sched := by
  unfold tel instStaggered
  simp only [List.map_cons, sumNat_cons, longReq, hL, Nat.sub_zero]
  rw [List.map_map]
  have hfn : (fun q => (sched q.reqId + q.output) - q.arrival) ∘ shortReq1 M r =
      (fun j => (sched (j + 1) + 1) - (r + j)) := rfl
  rw [hfn]
  let starts := (List.range k).map (fun j => sched (j + 1))
  have hge_all : ∀ x ∈ starts, b + M - 1 ≤ x := by
    intro x hx
    simp only [starts, List.mem_map, List.mem_range] at hx
    rcases hx with ⟨j, hj, rfl⟩
    exact staggered_short_ge_finish hM hF hL hbr hj
  have hcnt_all : ∀ t, starts.count t ≤ 1 := staggered_short_count_le_one hM hF
  have hlen : k * 1 ≤ starts.length := by simp [starts]
  have hsum_starts := sumNat_ge_of_count_le 1 k (b + M - 1) starts hge_all hcnt_all hlen
  have hstarts_len : starts.length = k := by simp [starts]
  rw [hstarts_len, Nat.one_mul] at hsum_starts
  have hsub_add : sumNat ((List.range k).map (fun j => (sched (j + 1) + 1) - (r + j))) +
      sumNat ((List.range k).map (fun j => r + j)) =
      sumNat ((List.range k).map (fun j => sched (j + 1) + 1)) := by
    apply sumNat_map_sub_add
    intro j hj
    have hj' : j < k := List.mem_range.mp hj
    have hmem_j : shortReq1 M r j ∈ instStaggered M k r := by
      simp only [instStaggered, List.mem_cons, List.mem_map, List.mem_range]
      exact Or.inr ⟨j, hj', rfl⟩
    have harr : r + j ≤ sched (j + 1) := hF.1 (shortReq1 M r j) hmem_j
    omega
  have hsum_arr : sumNat ((List.range k).map (fun j => r + j)) =
      k * r + sumNat (List.range k) := by
    have h1 := sumNat_map_add (List.range k) (fun _ => r) (fun j => j)
    rw [sumNat_const, List.length_range] at h1
    have hid : (List.range k).map (fun j => j) = List.range k := List.map_id (List.range k)
    rw [hid] at h1
    exact h1
  have hsum_comp : sumNat ((List.range k).map (fun j => sched (j + 1) + 1)) =
      sumNat starts + k := by
    have h1 := sumNat_map_add (List.range k) (fun j => sched (j + 1)) (fun _ => 1)
    rw [sumNat_const, List.length_range, Nat.mul_one] at h1
    exact h1
  have hrange := two_mul_sumNat_range k
  have hmul1 : 2 * k * (b + M - 1) + 2 * k = 2 * k * (b + M) := by
    calc 2 * k * (b + M - 1) + 2 * k
        = 2 * k * (b + M - 1) + 2 * k * 1 := by rw [Nat.mul_one]
      _ = 2 * k * ((b + M - 1) + 1) := by rw [← Nat.mul_add]
      _ = 2 * k * (b + M) := by congr 1; omega
  have hmul2 : 2 * k * (b + M) = 2 * (k * r) + 2 * (k * (b + M - r)) := by
    calc 2 * k * (b + M)
        = 2 * k * (r + (b + M - r)) := by congr 1; omega
      _ = 2 * k * r + 2 * k * (b + M - r) := by rw [Nat.mul_add]
      _ = 2 * (k * r) + 2 * (k * (b + M - r)) := by rw [Nat.mul_assoc, Nat.mul_assoc]
  omega

/-- Comparator schedule 1 (Late release, r >= M - 1): L at 0, S_j at r + j. -/
def compLate1 (r : Nat) (id : Nat) : Nat :=
  match id with
  | 0 => 0
  | j + 1 => r + j

/-- Comparator schedule 2 (Early release, r < M - 1): S_j at r + j, L at r + k. -/
def compEarly1 (k r : Nat) (id : Nat) : Nat :=
  match id with
  | 0 => r + k
  | j + 1 => r + j

/-- Helper: memory sum of staggered shorts when S_j starts at r + j is <= M (at most 1 active). -/
theorem shorts_comp_mem_le (M k r t : Nat) (hM : 2 ≤ M) :
    sumNat (((List.range k).map (shortReq1 M r)).map (fun q => roundMem q (r + (q.reqId - 1)) t)) ≤
      if r ≤ t ∧ t < r + k then M else 0 := by
  rw [List.map_map]
  have hfn : (fun q => roundMem q (r + (q.reqId - 1)) t) ∘ shortReq1 M r =
      (fun j => if t = r + j then M else 0) := by
    funext j
    simp only [Function.comp_apply, shortReq1, roundMem, Nat.add_sub_cancel]
    by_cases h : t = r + j
    · subst h
      have hc : r + j ≤ r + j ∧ r + j < r + j + 1 := by omega
      have hMeq : M - 1 + 1 = M := by omega
      simp [hc, hMeq]
    · have hc : ¬ (r + j ≤ t ∧ t < r + j + 1) := by omega
      simp [hc, h]
  rw [hfn]
  induction k with
  | zero => simp [sumNat]
  | succ k ih =>
    rw [List.range_succ, List.map_append, sumNat_append]
    simp only [List.map_cons, List.map_nil, sumNat_cons, sumNat_nil, Nat.add_zero]
    split <;> split at ih <;> split <;> omega

theorem compLate1_feasible {M k r : Nat} (hM : 2 ≤ M) (hr : M - 1 ≤ r) :
    Feasible M (instStaggered M k r) (compLate1 r) := by
  constructor
  · intro q hq
    simp only [instStaggered, List.mem_cons, List.mem_map, List.mem_range] at hq
    rcases hq with rfl | ⟨j, _, rfl⟩
    · simp [longReq, compLate1]
    · simp [shortReq1, compLate1]
  · intro t
    rw [totalMem_instStaggered]
    have hS : sumNat (((List.range k).map (shortReq1 M r)).map
        (fun q => roundMem q (compLate1 r q.reqId) t)) ≤
        if r ≤ t ∧ t < r + k then M else 0 := by
      have hsub : (((List.range k).map (shortReq1 M r)).map
          (fun q => roundMem q (compLate1 r q.reqId) t)) =
          (((List.range k).map (shortReq1 M r)).map
          (fun q => roundMem q (r + (q.reqId - 1)) t)) := by
        rw [List.map_map, List.map_map]
        congr 1
      rw [hsub]
      exact shorts_comp_mem_le M k r t hM
    have hL : roundMem (longReq M) (compLate1 r 0) t ≤ if t < M - 1 then M else 0 := by
      unfold roundMem longReq compLate1
      by_cases hLt : 0 ≤ t ∧ t < 0 + (M - 1)
      · simp only [hLt, and_self, ↓reduceIte]
        have hlt : t < M - 1 := by omega
        simp only [hlt, ↓reduceIte]
        omega
      · simp only [hLt, ↓reduceIte]
        omega
    by_cases hlt : t < M - 1
    · have hnotS : ¬ (r ≤ t ∧ t < r + k) := by omega
      simp only [hlt, ↓reduceIte] at hL
      simp only [hnotS, ↓reduceIte] at hS
      omega
    · simp only [hlt, ↓reduceIte] at hL
      split at hS <;> omega

theorem compLate1_tel {M k r : Nat} :
    tel (instStaggered M k r) (compLate1 r) = (M - 1) + k := by
  unfold tel instStaggered
  simp only [List.map_cons, sumNat_cons, longReq, Nat.zero_add, Nat.sub_zero]
  have h0 : compLate1 r 0 = 0 := rfl
  rw [h0, Nat.zero_add, List.map_map]
  have hmap : (List.range k).map ((fun q => (compLate1 r q.reqId + q.output) - q.arrival) ∘ shortReq1 M r) =
      (List.range k).map (fun _ => 1) := by
    congr 1
    funext j
    simp only [Function.comp_apply, shortReq1, compLate1]
    omega
  rw [hmap, sumNat_const, List.length_range, Nat.mul_one]

theorem compEarly1_feasible {M k r : Nat} (hM : 2 ≤ M) :
    Feasible M (instStaggered M k r) (compEarly1 k r) := by
  constructor
  · intro q hq
    simp only [instStaggered, List.mem_cons, List.mem_map, List.mem_range] at hq
    rcases hq with rfl | ⟨j, _, rfl⟩
    · simp [longReq, compEarly1]
    · simp [shortReq1, compEarly1]
  · intro t
    rw [totalMem_instStaggered]
    have hS : sumNat (((List.range k).map (shortReq1 M r)).map
        (fun q => roundMem q (compEarly1 k r q.reqId) t)) ≤
        if r ≤ t ∧ t < r + k then M else 0 := by
      have hsub : (((List.range k).map (shortReq1 M r)).map
          (fun q => roundMem q (compEarly1 k r q.reqId) t)) =
          (((List.range k).map (shortReq1 M r)).map
          (fun q => roundMem q (r + (q.reqId - 1)) t)) := by
        rw [List.map_map, List.map_map]
        congr 1
      rw [hsub]
      exact shorts_comp_mem_le M k r t hM
    have hL : roundMem (longReq M) (compEarly1 k r 0) t ≤
        if r + k ≤ t ∧ t < r + k + (M - 1) then M else 0 := by
      unfold roundMem longReq compEarly1
      by_cases hLt : r + k ≤ t ∧ t < r + k + (M - 1)
      · simp only [hLt, and_self, ↓reduceIte]; omega
      · simp only [hLt, ↓reduceIte]; omega
    by_cases hLt : r + k ≤ t ∧ t < r + k + (M - 1)
    · have hnotS : ¬ (r ≤ t ∧ t < r + k) := by omega
      simp only [hLt, and_self, ↓reduceIte] at hL
      simp only [hnotS, ↓reduceIte] at hS
      omega
    · simp only [hLt, ↓reduceIte] at hL
      split at hS <;> omega

theorem compEarly1_tel {M k r : Nat} :
    tel (instStaggered M k r) (compEarly1 k r) = r + 2 * k + (M - 1) := by
  unfold tel instStaggered
  simp only [List.map_cons, sumNat_cons, longReq, Nat.sub_zero]
  have h0 : compEarly1 k r 0 = r + k := rfl
  rw [h0, List.map_map]
  have hmap : (List.range k).map ((fun q => (compEarly1 k r q.reqId + q.output) - q.arrival) ∘ shortReq1 M r) =
      (List.range k).map (fun _ => 1) := by
    congr 1
    funext j
    simp only [Function.comp_apply, shortReq1, compEarly1]
    omega
  rw [hmap, sumNat_const, List.length_range, Nat.mul_one]
  omega

/-- THEOREM 1 (Two-Parameter Fixed-Memory Deterministic Lower Bound):
    For EVERY fixed memory M >= 3, EVERY request count n = k + 1 >= 2,
    and EVERY deterministic causal scheduler A at memory M, there exists a valid
    n-request instance I at memory M and a feasible offline schedule opt with
    0 < tel I opt such that:
      ((k + 1) * (M - 1) + (M - 3)) * tel I opt <= (2 * (k + 1) + 2 * M - 5) * tel I (A.sched I).
    Equivalently, R_det(n, M) >= (n*(M - 1) + (M - 3)) / (2*n + 2*M - 5). -/
theorem theorem1_fixed_memory_deterministic_lower_bound
    (M k : Nat) (hM : 3 ≤ M) (hk : 1 ≤ k) (A : CausalScheduler M) :
    ∃ (I : Instance) (opt : Nat → Nat),
      I.length = k + 1 ∧
      ValidInstance M I ∧
      Feasible M I opt ∧
      0 < tel I opt ∧
      ((k + 1) * (M - 1) + (M - 3)) * tel I opt ≤
        (2 * (k + 1) + 2 * M - 5) * tel I (A.sched I) := by
  let b := A.sched [longReq M] 0
  let r := b + 1
  let I := instStaggered M k r
  have hV_sing : ValidInstance M [longReq M] := by
    constructor
    · intro q hq
      simp only [List.mem_singleton] at hq
      subst hq
      exact longReq_valid (by omega)
    · simp
  have hV_I : ValidInstance M I := instStaggered_valid (by omega) k r
  have hrev : revealedThrough b [longReq M] = revealedThrough b I := by
    have h1 : revealedThrough b [longReq M] = [longReq M] := by
      unfold revealedThrough longReq
      simp
    have h2 : revealedThrough b I = [longReq M] :=
      revealedThrough_instStaggered (by omega)
    rw [h1, h2]
  have hL_eq : A.sched I 0 = b :=
    causal_start_eq A hV_sing hV_I (List.mem_cons_self _ _) (Nat.zero_le _) hrev
  have hF_A : Feasible M I (A.sched I) := A.feasible I hV_I
  have htel_A : b + (k + 1) * (M - 1) ≤ tel I (A.sched I) := by
    have h1 : (b + M - 1) + k * (b + M - r) ≤ tel I (A.sched I) :=
      staggered_tel_lower_bound (by omega) hF_A hL_eq (by omega : b < r) (by omega : r ≤ b + M)
    have h2 : b + M - r = M - 1 := by omega
    rw [h2] at h1
    have h3 : (k + 1) * (M - 1) = k * (M - 1) + (M - 1) := Nat.succ_mul k (M - 1)
    omega
  by_cases hlate : M - 2 ≤ b
  · refine ⟨I, compLate1 r, instStaggered_length M k r, hV_I,
      compLate1_feasible (by omega) (by omega), ?_, ?_⟩
    · rw [compLate1_tel]; omega
    · rw [compLate1_tel]
      have h1 : (k + 1) * (M - 1) + (M - 3) ≤ tel I (A.sched I) := by omega
      have h2 : (M - 1) + k ≤ 2 * (k + 1) + 2 * M - 5 := by omega
      calc ((k + 1) * (M - 1) + (M - 3)) * ((M - 1) + k)
          = ((M - 1) + k) * ((k + 1) * (M - 1) + (M - 3)) := Nat.mul_comm _ _
        _ ≤ (2 * (k + 1) + 2 * M - 5) * tel I (A.sched I) := Nat.mul_le_mul h2 h1
  · refine ⟨I, compEarly1 k r, instStaggered_length M k r, hV_I,
      compEarly1_feasible (by omega), ?_, ?_⟩
    · rw [compEarly1_tel]; omega
    · rw [compEarly1_tel]
      let d := (M - 3) - b
      let A0 := b + (k + 1) * (M - 1)
      let B0 := r + 2 * k + (M - 1)
      have hB_eq : 2 * (k + 1) + 2 * M - 5 = B0 + d := by dsimp [B0, d, r]; omega
      have hA_eq : (k + 1) * (M - 1) + (M - 3) = A0 + d := by dsimp [A0, d]; omega
      have hmul_A : (2 * (k + 1) + 2 * M - 5) * A0 ≤
          (2 * (k + 1) + 2 * M - 5) * tel I (A.sched I) :=
        Nat.mul_le_mul_left _ htel_A
      suffices hcore : (A0 + d) * B0 ≤ (B0 + d) * A0 by
        rw [hA_eq, hB_eq]
        exact Nat.le_trans hcore (by rw [← hB_eq]; exact hmul_A)
      have hd_le : d * B0 ≤ d * A0 := by
        by_cases hM3 : M = 3
        · have hd0 : d = 0 := by dsimp [d]; omega
          simp [hd0]
        · have hM4 : 4 ≤ M := by omega
          have hkM : 4 * k ≤ k * M := by
            rw [Nat.mul_comm 4 k]
            exact Nat.mul_le_mul_left k hM4
          have hkm : k * (M - 1) + k = k * M := by
            calc k * (M - 1) + k = k * (M - 1) + k * 1 := by rw [Nat.mul_one]
              _ = k * ((M - 1) + 1) := by rw [← Nat.mul_add]
              _ = k * M := by congr 1; omega
          have hkp : (k + 1) * (M - 1) = k * (M - 1) + (M - 1) := Nat.succ_mul k (M - 1)
          have hcmp : B0 ≤ A0 := by dsimp [A0, B0, r]; omega
          exact Nat.mul_le_mul_left d hcmp
      calc (A0 + d) * B0 = A0 * B0 + d * B0 := Nat.add_mul A0 d B0
        _ ≤ A0 * B0 + d * A0 := Nat.add_le_add_left hd_le _
        _ = B0 * A0 + d * A0 := by rw [Nat.mul_comm A0 B0]
        _ = (B0 + d) * A0 := (Nat.add_mul B0 d A0).symm

/-- Cross-multiplication helper: if N * x <= Den * y, 0 < Den, and P * Den <= Q * N, then P * x <= Q * y. -/
theorem ratio_trans {N Den P Q x y : Nat} (hDen : 0 < Den)
    (h1 : N * x ≤ Den * y) (h2 : P * Den ≤ Q * N) : P * x ≤ Q * y := by
  have hstep1 : P * (Den * x) ≤ Q * (N * x) := by
    calc P * (Den * x) = (P * Den) * x := (Nat.mul_assoc P Den x).symm
      _ ≤ (Q * N) * x := Nat.mul_le_mul_right x h2
      _ = Q * (N * x) := Nat.mul_assoc Q N x
  have hstep2 : Q * (N * x) ≤ Q * (Den * y) := Nat.mul_le_mul_left Q h1
  have hstep3 : Den * (P * x) ≤ Den * (Q * y) := by
    rw [Nat.mul_left_comm Den P x, Nat.mul_left_comm Den Q y]
    exact Nat.le_trans hstep1 hstep2
  exact Nat.le_of_mul_le_mul_left hstep3 hDen

/-- COROLLARY 1A (6x Tightening of Worst-Over-Memory Ratio):
    For every n = k + 1 >= 2 and every D >= 1, fixing M = (k + 1) * D + 3 yields:
      ((k + 2) * D) * tel I opt <= (2 * (D + 1)) * tel I (A.sched I).
    Hence R_det(n) >= sup_{D >= 1} ((n + 1)/2) * (D / (D + 1)) = (n + 1) / 2. -/
theorem corollary1a_worst_memory_half_n_plus_1
    (k D : Nat) (hk : 1 ≤ k) (hD : 1 ≤ D)
    (A : CausalScheduler ((k + 1) * D + 3)) :
    ∃ (I : Instance) (opt : Nat → Nat),
      I.length = k + 1 ∧
      ValidInstance ((k + 1) * D + 3) I ∧
      Feasible ((k + 1) * D + 3) I opt ∧
      0 < tel I opt ∧
      ((k + 2) * D) * tel I opt ≤ (2 * (D + 1)) * tel I (A.sched I) := by
  let M := (k + 1) * D + 3
  have hM : 3 ≤ M := by omega
  rcases theorem1_fixed_memory_deterministic_lower_bound M k hM hk A with
    ⟨I, opt, hlen, hV, hF, hpos, hbound⟩
  refine ⟨I, opt, hlen, hV, hF, hpos, ?_⟩
  let N := (k + 1) * (M - 1) + (M - 3)
  let Den := 2 * (k + 1) + 2 * M - 5
  have hDen_pos : 0 < Den := by dsimp [Den, M]; omega
  have hN_eq : N = (k + 2) * ((k + 1) * D) + 2 * (k + 1) := by
    have hM1 : M - 1 = (k + 1) * D + 2 := by dsimp [M]
    have hM3 : M - 3 = (k + 1) * D := by dsimp [M]; omega
    calc N = (k + 1) * (M - 1) + (M - 3) := rfl
      _ = (k + 1) * ((k + 1) * D + 2) + (k + 1) * D := by rw [hM1, hM3]
      _ = (k + 1) * ((k + 1) * D) + (k + 1) * 2 + (k + 1) * D := by rw [Nat.mul_add]
      _ = ((k + 1) * ((k + 1) * D) + (k + 1) * D) + 2 * (k + 1) := by rw [Nat.mul_comm (k + 1) 2]; omega
      _ = (k + 2) * ((k + 1) * D) + 2 * (k + 1) := by rw [← Nat.succ_mul (k + 1) ((k + 1) * D)]
  have hDen_eq : Den = 2 * (k + 1) * (D + 1) + 1 := by
    have h2M : 2 * M = 2 * ((k + 1) * D) + 6 := by dsimp [M]; rw [Nat.mul_add]
    have hR : 2 * (k + 1) * (D + 1) = 2 * ((k + 1) * D) + 2 * (k + 1) := by
      rw [Nat.mul_add, Nat.mul_one, Nat.mul_assoc]
    dsimp [Den]
    omega
  have hcross : ((k + 2) * D) * Den ≤ (2 * (D + 1)) * N := by
    rw [hDen_eq, hN_eq]
    rw [Nat.mul_add ((k + 2) * D) (2 * (k + 1) * (D + 1)) 1, Nat.mul_one,
        Nat.mul_add (2 * (D + 1)) ((k + 2) * ((k + 1) * D)) (2 * (k + 1))]
    have hmain : ((k + 2) * D) * (2 * (k + 1) * (D + 1)) =
        (2 * (D + 1)) * ((k + 2) * ((k + 1) * D)) := by
      calc ((k + 2) * D) * (2 * (k + 1) * (D + 1))
          = (k + 2) * (D * (2 * (k + 1) * (D + 1))) := Nat.mul_assoc _ _ _
        _ = (k + 2) * ((2 * (D + 1)) * ((k + 1) * D)) := by
            congr 1
            calc D * (2 * (k + 1) * (D + 1))
                = D * (2 * ((k + 1) * (D + 1))) := by rw [Nat.mul_assoc 2 (k + 1) (D + 1)]
              _ = D * (2 * ((D + 1) * (k + 1))) := by rw [Nat.mul_comm (k + 1) (D + 1)]
              _ = D * ((2 * (D + 1)) * (k + 1)) := by rw [← Nat.mul_assoc 2 (D + 1) (k + 1)]
              _ = (2 * (D + 1)) * (D * (k + 1)) := Nat.mul_left_comm _ _ _
              _ = (2 * (D + 1)) * ((k + 1) * D) := by rw [Nat.mul_comm D (k + 1)]
        _ = (2 * (D + 1)) * ((k + 2) * ((k + 1) * D)) := Nat.mul_left_comm _ _ _
    have hrem : (k + 2) * D ≤ (2 * (D + 1)) * (2 * (k + 1)) := by
      have h1 : k + 2 ≤ 2 * (k + 1) := by omega
      have h2 : D ≤ 2 * (D + 1) := by omega
      calc (k + 2) * D ≤ (2 * (k + 1)) * (2 * (D + 1)) := Nat.mul_le_mul h1 h2
        _ = (2 * (D + 1)) * (2 * (k + 1)) := Nat.mul_comm _ _
    rw [hmain]
    exact Nat.add_le_add_left hrem _
  exact ratio_trans hDen_pos hbound hcross

/-- COROLLARY 1B (Fixed-Memory Asymptotic Lower Bound):
    For every fixed M >= 3 and every D >= 1, choosing n = (M - 1) * D + 1 yields:
      ((M - 1) * D) * tel I opt <= (2 * (D + 1)) * tel I (A.sched I).
    Hence liminf_{n -> infinity} R_det(n, M) >= (M - 1) / 2 for every fixed M >= 3. -/
theorem corollary1b_fixed_memory_asymptotic
    (M D : Nat) (hM : 3 ≤ M) (hD : 1 ≤ D) (A : CausalScheduler M) :
    ∃ (I : Instance) (opt : Nat → Nat),
      I.length = (M - 1) * D + 1 ∧
      ValidInstance M I ∧
      Feasible M I opt ∧
      0 < tel I opt ∧
      ((M - 1) * D) * tel I opt ≤ (2 * (D + 1)) * tel I (A.sched I) := by
  let k := (M - 1) * D
  have hk : 1 ≤ k := by
    have hM1 : 1 ≤ M - 1 := by omega
    exact Nat.mul_pos hM1 hD
  rcases theorem1_fixed_memory_deterministic_lower_bound M k hM hk A with
    ⟨I, opt, hlen, hV, hF, hpos, hbound⟩
  refine ⟨I, opt, hlen, hV, hF, hpos, ?_⟩
  let N := (k + 1) * (M - 1) + (M - 3)
  let Den := 2 * (k + 1) + 2 * M - 5
  have hDen_pos : 0 < Den := by dsimp [Den]; omega
  have hDen_le : Den ≤ 2 * (M - 1) * (D + 1) := by
    have hR : 2 * (M - 1) * (D + 1) = 2 * ((M - 1) * D) + 2 * (M - 1) := by
      rw [Nat.mul_add, Nat.mul_one, Nat.mul_assoc]
    dsimp [Den, k]
    omega
  have hN_ge : (M - 1) * ((M - 1) * D) ≤ N := by
    dsimp [N, k]
    rw [Nat.succ_mul, Nat.mul_comm ((M - 1) * D) (M - 1)]
    omega
  have hcross : ((M - 1) * D) * Den ≤ (2 * (D + 1)) * N := by
    calc ((M - 1) * D) * Den
        ≤ ((M - 1) * D) * (2 * (M - 1) * (D + 1)) := Nat.mul_le_mul_left _ hDen_le
      _ = (2 * (D + 1)) * ((M - 1) * ((M - 1) * D)) := by
          calc ((M - 1) * D) * (2 * (M - 1) * (D + 1))
              = ((M - 1) * D) * ((2 * (D + 1)) * (M - 1)) := by
                  congr 1
                  rw [Nat.mul_assoc, Nat.mul_comm (M - 1) (D + 1), ← Nat.mul_assoc]
            _ = (2 * (D + 1)) * (((M - 1) * D) * (M - 1)) := Nat.mul_left_comm _ _ _
            _ = (2 * (D + 1)) * ((M - 1) * ((M - 1) * D)) := by rw [Nat.mul_comm ((M - 1) * D) (M - 1)]
      _ ≤ (2 * (D + 1)) * N := Nat.mul_le_mul_left _ hN_ge
  exact ratio_trans hDen_pos hbound hcross

end KVCache

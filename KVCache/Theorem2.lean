/-
  KVCache/Theorem2.lean
  Theorem 2: Bounded-Prompt Deterministic Lower Bound (s_q <= floor(M / p) for any p >= 2).
  Directly answers D'Ambrosio (arXiv:2608.16944v1, Section 6): even when every request prompt
  is bounded by floor(M / p), linear Theta(n / p) hardness persists.
  Pure Lean 4 Core (v4.14.0), zero Mathlib dependency.
-/

import KVCache.Theorem1

namespace KVCache

/-- Helper: for p >= 2, M / p <= M / 2. -/
theorem div_le_div_two {M p : Nat} (hp : 2 ≤ p) : M / p ≤ M / 2 := by
  have h1 : 2 * (M / p) ≤ p * (M / p) := Nat.mul_le_mul_right (M / p) hp
  have h2 : p * (M / p) ≤ M := Nat.mul_div_le M p
  omega

/-- Short request in the bounded-prompt wave family: wave u = idx / (p - 1), prompt = M / p, output = 1. -/
def shortReq2 (M p r idx : Nat) : Request :=
  ⟨idx + 1, r + idx / (p - 1), M / p, 1⟩

/-- The (1 + m * (p - 1))-request bounded-prompt instance at memory M with release offset r. -/
def instBounded (M p m r : Nat) : Instance :=
  longReq M :: (List.range (m * (p - 1))).map (shortReq2 M p r)

theorem instBounded_length (M p m r : Nat) :
    (instBounded M p m r).length = m * (p - 1) + 1 := by
  simp [instBounded]

theorem instBounded_valid {M p : Nat} (hp : 2 ≤ p) (hM : 4 ≤ M) (hMp : p * (p - 1) ≤ M) (m r : Nat) :
    ValidInstance M (instBounded M p m r) := by
  have hs_ge : p - 1 ≤ M / p :=
    (Nat.le_div_iff_mul_le (by omega : 0 < p)).mpr (by rw [Nat.mul_comm]; exact hMp)
  have hs_le : M / p ≤ M / 2 := div_le_div_two hp
  constructor
  · intro q hq
    simp only [instBounded, List.mem_cons, List.mem_map, List.mem_range] at hq
    rcases hq with rfl | ⟨idx, _, rfl⟩
    · exact longReq_valid (by omega)
    · refine ⟨?_, Nat.le_refl 1, ?_⟩ <;> dsimp [shortReq2] <;> omega
  · simp only [instBounded, List.map_cons, List.map_map, longReq, List.nodup_cons]
    constructor
    · intro hmem
      simp only [List.mem_map, List.mem_range, Function.comp_apply, shortReq2] at hmem
      rcases hmem with ⟨idx, _, hidx⟩
      omega
    · rw [List.Nodup, List.pairwise_map]
      exact List.Pairwise.imp (fun {x y} hne h => hne (by dsimp [shortReq2] at h; omega)) (List.nodup_range (m * (p - 1)))

/-- Every request in instBounded satisfies prompt <= M / p. -/
theorem instBounded_prompt_le {M p : Nat} (hp : 2 ≤ p) (hMp : p * (p - 1) ≤ M) (m r : Nat) :
    ∀ q ∈ instBounded M p m r, q.prompt ≤ M / p := by
  have hs_ge : p - 1 ≤ M / p :=
    (Nat.le_div_iff_mul_le (by omega : 0 < p)).mpr (by rw [Nat.mul_comm]; exact hMp)
  intro q hq
  simp only [instBounded, List.mem_cons, List.mem_map, List.mem_range] at hq
  rcases hq with rfl | ⟨idx, _, rfl⟩
  · dsimp [longReq]; omega
  · dsimp [shortReq2]; exact Nat.le_refl _

theorem revealedThrough_instBounded {M p m r t : Nat} (ht : t < r) :
    revealedThrough t (instBounded M p m r) = [longReq M] := by
  unfold revealedThrough instBounded
  simp only [List.filter_cons, longReq, Nat.zero_le, decide_True, ↓reduceIte]
  suffices h : ((List.range (m * (p - 1))).map (shortReq2 M p r)).filter
      (fun q => decide (q.arrival ≤ t)) = [] by
    rw [h]
  rw [List.filter_eq_nil_iff]
  intro q hq
  simp only [List.mem_map, List.mem_range] at hq
  rcases hq with ⟨idx, _, rfl⟩
  simp only [shortReq2, decide_eq_true_eq]
  have hge : r ≤ r + idx / (p - 1) := Nat.le_add_right r _
  omega

theorem totalMem_instBounded (M p m r : Nat) (sched : Nat → Nat) (t : Nat) :
    totalMem (instBounded M p m r) sched t =
      roundMem (longReq M) (sched 0) t +
      sumNat (((List.range (m * (p - 1))).map (shortReq2 M p r)).map
        (fun q => roundMem q (sched q.reqId) t)) := by
  rfl

/-- Blocking lemma for bounded-prompt family: when L starts at b and r = b + M - M/p,
    no short request can start before b + M - 1. -/
theorem bounded_short_ge_finish {M p m b : Nat} (hp : 2 ≤ p) (hM : 4 ≤ M) (hMp : p * (p - 1) ≤ M)
    {sched : Nat → Nat} (hF : Feasible M (instBounded M p m (b + M - M / p)) sched)
    (hL : sched 0 = b) {idx : Nat} (hidx : idx < m * (p - 1)) :
    b + M - 1 ≤ sched (idx + 1) := by
  have hs_ge : p - 1 ≤ M / p :=
    (Nat.le_div_iff_mul_le (by omega : 0 < p)).mpr (by rw [Nat.mul_comm]; exact hMp)
  have hs_le : M / p ≤ M / 2 := div_le_div_two hp
  have hmem : shortReq2 M p (b + M - M / p) idx ∈ instBounded M p m (b + M - M / p) := by
    simp only [instBounded, List.mem_cons, List.mem_map, List.mem_range]
    exact Or.inr ⟨idx, hidx, rfl⟩
  have harr : (b + M - M / p) + idx / (p - 1) ≤ sched (idx + 1) :=
    hF.1 (shortReq2 M p (b + M - M / p) idx) hmem
  have harr_ge : b + M - M / p ≤ sched (idx + 1) :=
    Nat.le_trans (Nat.le_add_right _ _) harr
  by_cases hge : b + M - 1 ≤ sched (idx + 1)
  · exact hge
  · exfalso
    let t := sched (idx + 1)
    have htot : totalMem (instBounded M p m (b + M - M / p)) sched t ≤ M := hF.2 t
    rw [totalMem_instBounded] at htot
    have hL_mem : roundMem (longReq M) (sched 0) t ≥ M - M / p + 2 := by
      unfold roundMem longReq
      rw [hL]
      have hcond : b ≤ t ∧ t < b + (M - 1) := by dsimp [t]; omega
      simp only [hcond, and_self, ↓reduceIte]
      dsimp [t]
      omega
    have hS_mem : roundMem (shortReq2 M p (b + M - M / p) idx) (sched (idx + 1)) t = M / p + 1 := by
      unfold roundMem shortReq2
      have hcond : t ≤ t ∧ t < t + 1 := by omega
      simp only [hcond, and_self, ↓reduceIte]
      omega
    have hS_le : roundMem (shortReq2 M p (b + M - M / p) idx) (sched (idx + 1)) t ≤
        sumNat (((List.range (m * (p - 1))).map (shortReq2 M p (b + M - M / p))).map
          (fun q => roundMem q (sched q.reqId) t)) := by
      have hmem_s : shortReq2 M p (b + M - M / p) idx ∈
          (List.range (m * (p - 1))).map (shortReq2 M p (b + M - M / p)) := by
        rw [List.mem_map]
        exact ⟨idx, List.mem_range.mpr hidx, rfl⟩
      exact mem_le_sumNat ((List.range (m * (p - 1))).map (shortReq2 M p (b + M - M / p)))
        (fun q => roundMem q (sched q.reqId) t) hmem_s
    omega

/-- Wave capacity bound: since p * (M / p + 1) > M, at most p - 1 short requests can start in round t. -/
theorem bounded_short_count_le {M p m r : Nat} (hp : 2 ≤ p)
    {sched : Nat → Nat} (hF : Feasible M (instBounded M p m r) sched) (t : Nat) :
    ((List.range (m * (p - 1))).map (fun idx => sched (idx + 1))).count t ≤ p - 1 := by
  have htot : sumNat ((List.range (m * (p - 1))).map
      (fun idx => roundMem (shortReq2 M p r idx) (sched (idx + 1)) t)) ≤ M := by
    have h1 := hF.2 t
    rw [totalMem_instBounded, List.map_map] at h1
    have hfn : (fun q => roundMem q (sched q.reqId) t) ∘ shortReq2 M p r =
        (fun idx => roundMem (shortReq2 M p r idx) (sched (idx + 1)) t) := rfl
    rw [hfn] at h1
    omega
  have hcnt := count_active_le_of_totalMem (List.range (m * (p - 1)))
    (fun idx => roundMem (shortReq2 M p r idx) (sched (idx + 1)) t) (M / p + 1) M htot
  have hfilt_eq : (List.range (m * (p - 1))).filter
      (fun idx => decide (M / p + 1 ≤ roundMem (shortReq2 M p r idx) (sched (idx + 1)) t)) =
      (List.range (m * (p - 1))).filter (fun idx => sched (idx + 1) == t) := by
    congr 1
    funext idx
    unfold roundMem shortReq2
    by_cases h : sched (idx + 1) = t
    · subst h
      have hcond : sched (idx + 1) ≤ sched (idx + 1) ∧ sched (idx + 1) < sched (idx + 1) + 1 := by omega
      simp [hcond]
    · have hcond : ¬ (sched (idx + 1) ≤ t ∧ t < sched (idx + 1) + 1) := by omega
      have hne : (sched (idx + 1) == t) = false := beq_false_of_ne h
      simp [hcond, hne]
  rw [hfilt_eq, ← count_map_eq_length_filter] at hcnt
  have hM_lt : M < p * (M / p + 1) := by
    have hdm : p * (M / p) + M % p = M := Nat.div_add_mod M p
    have hmlt : M % p < p := Nat.mod_lt M (by omega)
    rw [Nat.mul_add, Nat.mul_one]
    omega
  by_cases hle : ((List.range (m * (p - 1))).map (fun idx => sched (idx + 1))).count t ≤ p - 1
  · exact hle
  · exfalso
    have hge : p ≤ ((List.range (m * (p - 1))).map (fun idx => sched (idx + 1))).count t := by omega
    have hmul : p * (M / p + 1) ≤
        ((List.range (m * (p - 1))).map (fun idx => sched (idx + 1))).count t * (M / p + 1) :=
      Nat.mul_le_mul_right (M / p + 1) hge
    omega

/-- Helper: List.range (a + b) = List.range a ++ (List.range b).map (fun v => a + v). -/
theorem range_add_eq (a b : Nat) :
    List.range (a + b) = List.range a ++ (List.range b).map (fun v => a + v) := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [← Nat.add_assoc, List.range_succ, ih, List.range_succ, List.map_append, List.append_assoc]
    simp

/-- Helper: 2 * sum_{idx=0}^{m*w - 1} (idx / w) = w * m * (m - 1). -/
theorem two_mul_sumNat_div_wave (w m : Nat) (hw : 1 ≤ w) :
    2 * sumNat ((List.range (m * w)).map (fun idx => idx / w)) = w * m * (m - 1) := by
  induction m with
  | zero => simp [sumNat]
  | succ m ih =>
    have hsucc : (m + 1) * w = m * w + w := Nat.succ_mul m w
    rw [hsucc, range_add_eq, List.map_append, sumNat_append, List.map_map]
    have hwave : (List.range w).map ((fun idx => idx / w) ∘ (fun v => m * w + v)) =
        (List.range w).map (fun _ => m) := by
      apply List.map_congr_left
      intro v hv
      have hv' : v < w := List.mem_range.mp hv
      simp only [Function.comp_apply]
      rw [Nat.add_comm (m * w) v, Nat.add_mul_div_right v m (by omega : 0 < w)]
      have hv0 : v / w = 0 := Nat.div_eq_of_lt hv'
      omega
    rw [hwave, sumNat_const, List.length_range]
    have hsub : (m + 1) - 1 = m := Nat.add_sub_cancel m 1
    rw [hsub]
    cases m with
    | zero => simp [sumNat]
    | succ m' =>
      have ih' : 2 * sumNat ((List.range ((m' + 1) * w)).map (fun idx => idx / w)) =
          w * (m' + 1) * m' := by
        simpa [Nat.add_sub_cancel] using ih
      have halg : w * (m' + 1 + 1) * (m' + 1) = w * (m' + 1) * m' + 2 * (w * (m' + 1)) := by
        have s1 : w * (m' + 1 + 1) = w * (m' + 1) + w := Nat.mul_succ w (m' + 1)
        rw [s1, Nat.add_mul, Nat.mul_succ (w * (m' + 1)) m']
        omega
      omega

/-- Core TEL lower bound for bounded-prompt wave family. -/
theorem bounded_tel_lower_bound {M p m b : Nat} (hp : 2 ≤ p) (hM : 4 ≤ M) (hMp : p * (p - 1) ≤ M)
    {sched : Nat → Nat} (hF : Feasible M (instBounded M p m (b + M - M / p)) sched)
    (hL : sched 0 = b) :
    (b + M - 1) + m * (p - 1) * (M / p) ≤ tel (instBounded M p m (b + M - M / p)) sched := by
  have hs_le : M / p ≤ M / 2 := div_le_div_two hp
  unfold tel instBounded
  simp only [List.map_cons, sumNat_cons, longReq, hL, Nat.sub_zero]
  rw [List.map_map]
  have hfn : (fun q => (sched q.reqId + q.output) - q.arrival) ∘ shortReq2 M p (b + M - M / p) =
      (fun idx => (sched (idx + 1) + 1) - ((b + M - M / p) + idx / (p - 1))) := rfl
  rw [hfn]
  let starts := (List.range (m * (p - 1))).map (fun idx => sched (idx + 1))
  have hge_all : ∀ x ∈ starts, b + M - 1 ≤ x := by
    intro x hx
    simp only [starts, List.mem_map, List.mem_range] at hx
    rcases hx with ⟨idx, hidx, rfl⟩
    exact bounded_short_ge_finish hp hM hMp hF hL hidx
  have hcnt_all : ∀ t, starts.count t ≤ p - 1 := bounded_short_count_le hp hF
  have hlen : m * (p - 1) ≤ starts.length := by simp [starts]
  have hsum_starts := sumNat_ge_of_count_le (p - 1) m (b + M - 1) starts hge_all hcnt_all hlen
  have hstarts_len : starts.length = m * (p - 1) := by simp [starts]
  rw [hstarts_len] at hsum_starts
  have hsub_add : sumNat ((List.range (m * (p - 1))).map
      (fun idx => (sched (idx + 1) + 1) - ((b + M - M / p) + idx / (p - 1)))) +
      sumNat ((List.range (m * (p - 1))).map (fun idx => (b + M - M / p) + idx / (p - 1))) =
      sumNat ((List.range (m * (p - 1))).map (fun idx => sched (idx + 1) + 1)) := by
    apply sumNat_map_sub_add
    intro idx hidx
    have hidx' : idx < m * (p - 1) := List.mem_range.mp hidx
    have hmem : shortReq2 M p (b + M - M / p) idx ∈ instBounded M p m (b + M - M / p) := by
      simp only [instBounded, List.mem_cons, List.mem_map, List.mem_range]
      exact Or.inr ⟨idx, hidx', rfl⟩
    have harr : (b + M - M / p) + idx / (p - 1) ≤ sched (idx + 1) :=
      hF.1 (shortReq2 M p (b + M - M / p) idx) hmem
    omega
  have hsum_arr : sumNat ((List.range (m * (p - 1))).map (fun idx => (b + M - M / p) + idx / (p - 1))) =
      (m * (p - 1)) * (b + M - M / p) + sumNat ((List.range (m * (p - 1))).map (fun idx => idx / (p - 1))) := by
    have h1 := sumNat_map_add (List.range (m * (p - 1))) (fun _ => b + M - M / p) (fun idx => idx / (p - 1))
    rw [sumNat_const, List.length_range] at h1
    exact h1
  have hsum_comp : sumNat ((List.range (m * (p - 1))).map (fun idx => sched (idx + 1) + 1)) =
      sumNat starts + m * (p - 1) := by
    have h1 := sumNat_map_add (List.range (m * (p - 1))) (fun idx => sched (idx + 1)) (fun _ => 1)
    rw [sumNat_const, List.length_range, Nat.mul_one] at h1
    exact h1
  have hwave := two_mul_sumNat_div_wave (p - 1) m (by omega)
  have hmul1 : 2 * (m * (p - 1)) * (b + M - 1) + 2 * (m * (p - 1)) = 2 * (m * (p - 1)) * (b + M) := by
    calc 2 * (m * (p - 1)) * (b + M - 1) + 2 * (m * (p - 1))
        = 2 * (m * (p - 1)) * (b + M - 1) + 2 * (m * (p - 1)) * 1 := by rw [Nat.mul_one]
      _ = 2 * (m * (p - 1)) * ((b + M - 1) + 1) := by rw [← Nat.mul_add]
      _ = 2 * (m * (p - 1)) * (b + M) := by congr 1; omega
  have hmul2 : 2 * (m * (p - 1)) * (b + M) =
      2 * ((m * (p - 1)) * (b + M - M / p)) + 2 * ((m * (p - 1)) * (M / p)) := by
    calc 2 * (m * (p - 1)) * (b + M)
        = 2 * (m * (p - 1)) * ((b + M - M / p) + M / p) := by congr 1; omega
      _ = 2 * (m * (p - 1)) * (b + M - M / p) + 2 * (m * (p - 1)) * (M / p) := by rw [Nat.mul_add]
      _ = 2 * ((m * (p - 1)) * (b + M - M / p)) + 2 * ((m * (p - 1)) * (M / p)) := by
          rw [Nat.mul_assoc 2 (m * (p - 1)) (b + M - M / p),
              Nat.mul_assoc 2 (m * (p - 1)) (M / p)]
  omega

/-- Comparator 1 (Late): L at 0, wave u at r + u. -/
def compLate2 (p r : Nat) (id : Nat) : Nat :=
  match id with
  | 0 => 0
  | idx + 1 => r + idx / (p - 1)

/-- Comparator 2 (Early): wave u at r + u, L at r + m. -/
def compEarly2 (p m r : Nat) (id : Nat) : Nat :=
  match id with
  | 0 => r + m
  | idx + 1 => r + idx / (p - 1)

/-- Helper: memory sum of bounded-prompt waves when idx starts at r + idx / (p - 1). -/
theorem bounded_waves_mem_le (M p m r t : Nat) (hp : 2 ≤ p) (hMp : p * (p - 1) ≤ M) :
    sumNat (((List.range (m * (p - 1))).map (shortReq2 M p r)).map
      (fun q => roundMem q (r + (q.reqId - 1) / (p - 1)) t)) ≤
      if r ≤ t ∧ t < r + m then M else 0 := by
  have hcap : (p - 1) * (M / p + 1) ≤ M := by
    have hs_ge : p - 1 ≤ M / p :=
      (Nat.le_div_iff_mul_le (by omega : 0 < p)).mpr (by rw [Nat.mul_comm]; exact hMp)
    have hps : p * (M / p) ≤ M := Nat.mul_div_le M p
    have h1 : (p - 1) * (M / p + 1) + (M / p) = p * (M / p) + (p - 1) := by
      have s1 : p * (M / p) = (p - 1) * (M / p) + M / p := by
        have s0 : p = (p - 1) + 1 := by omega
        calc p * (M / p) = ((p - 1) + 1) * (M / p) := by rw [← s0]
          _ = (p - 1) * (M / p) + M / p := Nat.succ_mul (p - 1) (M / p)
      rw [Nat.mul_add, Nat.mul_one, s1]
      omega
    omega
  rw [List.map_map]
  have hfn : (fun q => roundMem q (r + (q.reqId - 1) / (p - 1)) t) ∘ shortReq2 M p r =
      (fun idx => if t = r + idx / (p - 1) then M / p + 1 else 0) := by
    funext idx
    simp only [Function.comp_apply, shortReq2, roundMem, Nat.add_sub_cancel]
    by_cases h : t = r + idx / (p - 1)
    · subst h
      have hc : r + idx / (p - 1) ≤ r + idx / (p - 1) ∧ r + idx / (p - 1) < r + idx / (p - 1) + 1 := by omega
      simp [hc]
    · have hc : ¬ (r + idx / (p - 1) ≤ t ∧ t < r + idx / (p - 1) + 1) := by omega
      simp [hc, h]
  rw [hfn]
  have hsum_le : sumNat ((List.range (m * (p - 1))).map
      (fun idx => if t = r + idx / (p - 1) then M / p + 1 else 0)) ≤
      if r ≤ t ∧ t < r + m then (p - 1) * (M / p + 1) else 0 := by
    induction m with
    | zero => simp [sumNat]
    | succ m ih =>
      have hsucc : (m + 1) * (p - 1) = m * (p - 1) + (p - 1) := Nat.succ_mul m (p - 1)
      rw [hsucc, range_add_eq, List.map_append, sumNat_append, List.map_map]
      have hwave : (List.range (p - 1)).map
          ((fun idx => if t = r + idx / (p - 1) then M / p + 1 else 0) ∘ (fun v => m * (p - 1) + v)) =
          (List.range (p - 1)).map (fun _ => if t = r + m then M / p + 1 else 0) := by
        apply List.map_congr_left
        intro v hv
        have hv' : v < p - 1 := List.mem_range.mp hv
        simp only [Function.comp_apply]
        have hdiv : (m * (p - 1) + v) / (p - 1) = m := by
          rw [Nat.add_comm (m * (p - 1)) v, Nat.add_mul_div_right v m (by omega : 0 < p - 1)]
          have hv0 : v / (p - 1) = 0 := Nat.div_eq_of_lt hv'
          omega
        rw [hdiv]
      rw [hwave, sumNat_const, List.length_range]
      by_cases ht : t = r + m
      · have hnot : ¬ (r ≤ t ∧ t < r + m) := by omega
        have hyes : r ≤ t ∧ t < r + (m + 1) := by omega
        rw [if_pos ht, if_pos hyes]
        rw [if_neg hnot] at ih
        omega
      · rw [if_neg ht, Nat.mul_zero, Nat.add_zero]
        by_cases hlt : r ≤ t ∧ t < r + m
        · have hyes : r ≤ t ∧ t < r + (m + 1) := by omega
          rw [if_pos hlt] at ih
          rw [if_pos hyes]
          exact ih
        · have hno : ¬ (r ≤ t ∧ t < r + (m + 1)) := by omega
          rw [if_neg hlt] at ih
          rw [if_neg hno]
          exact ih
  by_cases hrt : r ≤ t ∧ t < r + m
  · simp only [hrt, and_self, ↓reduceIte] at hsum_le ⊢
    exact Nat.le_trans hsum_le hcap
  · simp only [hrt, ↓reduceIte] at hsum_le ⊢
    exact hsum_le

theorem compLate2_feasible {M p m r : Nat} (hp : 2 ≤ p) (hM : 4 ≤ M) (hMp : p * (p - 1) ≤ M)
    (hr : M - 1 ≤ r) : Feasible M (instBounded M p m r) (compLate2 p r) := by
  constructor
  · intro q hq
    simp only [instBounded, List.mem_cons, List.mem_map, List.mem_range] at hq
    rcases hq with rfl | ⟨idx, _, rfl⟩
    · simp [longReq, compLate2]
    · simp [shortReq2, compLate2]
  · intro t
    rw [totalMem_instBounded]
    have hS : sumNat (((List.range (m * (p - 1))).map (shortReq2 M p r)).map
        (fun q => roundMem q (compLate2 p r q.reqId) t)) ≤
        if r ≤ t ∧ t < r + m then M else 0 := by
      have hsub : (((List.range (m * (p - 1))).map (shortReq2 M p r)).map
          (fun q => roundMem q (compLate2 p r q.reqId) t)) =
          (((List.range (m * (p - 1))).map (shortReq2 M p r)).map
          (fun q => roundMem q (r + (q.reqId - 1) / (p - 1)) t)) := by
        rw [List.map_map, List.map_map]
        congr 1
      rw [hsub]
      exact bounded_waves_mem_le M p m r t hp hMp
    have hL : roundMem (longReq M) (compLate2 p r 0) t ≤ if t < M - 1 then M else 0 := by
      unfold roundMem longReq compLate2
      by_cases hLt : 0 ≤ t ∧ t < 0 + (M - 1)
      · simp only [hLt, and_self, ↓reduceIte]
        have hlt : t < M - 1 := by omega
        simp only [hlt, ↓reduceIte]; omega
      · simp only [hLt, ↓reduceIte]; omega
    by_cases hlt : t < M - 1
    · have hnotS : ¬ (r ≤ t ∧ t < r + m) := by omega
      simp only [hlt, ↓reduceIte] at hL
      simp only [hnotS, ↓reduceIte] at hS
      omega
    · simp only [hlt, ↓reduceIte] at hL
      split at hS <;> omega

theorem compLate2_tel {M p m r : Nat} :
    tel (instBounded M p m r) (compLate2 p r) = (M - 1) + m * (p - 1) := by
  unfold tel instBounded
  simp only [List.map_cons, sumNat_cons, longReq, Nat.sub_zero]
  have h0 : compLate2 p r 0 = 0 := rfl
  rw [h0, Nat.zero_add, List.map_map]
  have hmap : (List.range (m * (p - 1))).map
      ((fun q => (compLate2 p r q.reqId + q.output) - q.arrival) ∘ shortReq2 M p r) =
      (List.range (m * (p - 1))).map (fun _ => 1) := by
    congr 1
    funext idx
    simp only [Function.comp_apply, shortReq2, compLate2]
    omega
  rw [hmap, sumNat_const, List.length_range, Nat.mul_one]

theorem compEarly2_feasible {M p m r : Nat} (hp : 2 ≤ p) (hM : 4 ≤ M) (hMp : p * (p - 1) ≤ M) :
    Feasible M (instBounded M p m r) (compEarly2 p m r) := by
  constructor
  · intro q hq
    simp only [instBounded, List.mem_cons, List.mem_map, List.mem_range] at hq
    rcases hq with rfl | ⟨idx, _, rfl⟩
    · simp [longReq, compEarly2]
    · simp [shortReq2, compEarly2]
  · intro t
    rw [totalMem_instBounded]
    have hS : sumNat (((List.range (m * (p - 1))).map (shortReq2 M p r)).map
        (fun q => roundMem q (compEarly2 p m r q.reqId) t)) ≤
        if r ≤ t ∧ t < r + m then M else 0 := by
      have hsub : (((List.range (m * (p - 1))).map (shortReq2 M p r)).map
          (fun q => roundMem q (compEarly2 p m r q.reqId) t)) =
          (((List.range (m * (p - 1))).map (shortReq2 M p r)).map
          (fun q => roundMem q (r + (q.reqId - 1) / (p - 1)) t)) := by
        rw [List.map_map, List.map_map]
        congr 1
      rw [hsub]
      exact bounded_waves_mem_le M p m r t hp hMp
    have hL : roundMem (longReq M) (compEarly2 p m r 0) t ≤
        if r + m ≤ t ∧ t < r + m + (M - 1) then M else 0 := by
      unfold roundMem longReq compEarly2
      by_cases hLt : r + m ≤ t ∧ t < r + m + (M - 1)
      · simp only [hLt, and_self, ↓reduceIte]; omega
      · simp only [hLt, ↓reduceIte]; omega
    by_cases hLt : r + m ≤ t ∧ t < r + m + (M - 1)
    · have hnotS : ¬ (r ≤ t ∧ t < r + m) := by omega
      simp only [hLt, and_self, ↓reduceIte] at hL
      simp only [hnotS, ↓reduceIte] at hS
      omega
    · simp only [hLt, ↓reduceIte] at hL
      split at hS <;> omega

theorem compEarly2_tel {M p m r : Nat} :
    tel (instBounded M p m r) (compEarly2 p m r) = r + m + (M - 1) + m * (p - 1) := by
  unfold tel instBounded
  simp only [List.map_cons, sumNat_cons, longReq, Nat.sub_zero]
  have h0 : compEarly2 p m r 0 = r + m := rfl
  rw [h0, List.map_map]
  have hmap : (List.range (m * (p - 1))).map
      ((fun q => (compEarly2 p m r q.reqId + q.output) - q.arrival) ∘ shortReq2 M p r) =
      (List.range (m * (p - 1))).map (fun _ => 1) := by
    congr 1
    funext idx
    simp only [Function.comp_apply, shortReq2, compEarly2]
    omega
  rw [hmap, sumNat_const, List.length_range, Nat.mul_one]

/-- THEOREM 2 (Bounded-Prompt Regime):
    For every p >= 2, every fixed memory M >= max 4 (p * (p - 1)), every m >= 1,
    and every deterministic causal scheduler A at memory M, there exists a valid
    (1 + m*(p - 1))-request instance I where EVERY request has prompt <= M / p,
    and a feasible offline schedule opt with 0 < tel I opt such that:
      ((M - 1) + m * (p - 1) * (M / p)) * tel I opt
        <= (2 * (M - 1) + 2 * (m * (p - 1))) * tel I (A.sched I). -/
theorem theorem2_bounded_prompt_lower_bound
    (M p m : Nat) (hp : 2 ≤ p) (hM : 4 ≤ M) (hMp : p * (p - 1) ≤ M) (A : CausalScheduler M) :
    ∃ (I : Instance) (opt : Nat → Nat),
      I.length = m * (p - 1) + 1 ∧
      ValidInstance M I ∧
      (∀ q ∈ I, q.prompt ≤ M / p) ∧
      Feasible M I opt ∧
      0 < tel I opt ∧
      ((M - 1) + m * (p - 1) * (M / p)) * tel I opt ≤
        (2 * (M - 1) + 2 * (m * (p - 1))) * tel I (A.sched I) := by
  let b := A.sched [longReq M] 0
  let r := b + M - M / p
  let I := instBounded M p m r
  have hs_le : M / p ≤ M / 2 := div_le_div_two hp
  have hV_sing : ValidInstance M [longReq M] := by
    constructor
    · intro q hq
      simp only [List.mem_singleton] at hq
      subst hq
      exact longReq_valid (by omega)
    · simp
  have hV_I : ValidInstance M I := instBounded_valid hp hM hMp m r
  have hP_I : ∀ q ∈ I, q.prompt ≤ M / p := instBounded_prompt_le hp hMp m r
  have hrev : revealedThrough b [longReq M] = revealedThrough b I := by
    have h1 : revealedThrough b [longReq M] = [longReq M] := by
      unfold revealedThrough longReq; simp
    have h2 : revealedThrough b I = [longReq M] :=
      revealedThrough_instBounded (by dsimp [r]; omega)
    rw [h1, h2]
  have hL_eq : A.sched I 0 = b :=
    causal_start_eq A hV_sing hV_I (List.mem_cons_self _ _) (Nat.zero_le _) hrev
  have hF_A : Feasible M I (A.sched I) := A.feasible I hV_I
  have htel_A : (M - 1) + m * (p - 1) * (M / p) ≤ tel I (A.sched I) := by
    have h1 : (b + M - 1) + m * (p - 1) * (M / p) ≤ tel I (A.sched I) :=
      bounded_tel_lower_bound hp hM hMp hF_A hL_eq
    omega
  by_cases hlate : M - 1 ≤ r
  · refine ⟨I, compLate2 p r, instBounded_length M p m r, hV_I, hP_I,
      compLate2_feasible hp hM hMp hlate, ?_, ?_⟩
    · rw [compLate2_tel]; omega
    · rw [compLate2_tel]
      have h2 : (M - 1) + m * (p - 1) ≤ 2 * (M - 1) + 2 * (m * (p - 1)) := by omega
      calc ((M - 1) + m * (p - 1) * (M / p)) * ((M - 1) + m * (p - 1))
          = ((M - 1) + m * (p - 1)) * ((M - 1) + m * (p - 1) * (M / p)) := Nat.mul_comm _ _
        _ ≤ (2 * (M - 1) + 2 * (m * (p - 1))) * tel I (A.sched I) := Nat.mul_le_mul h2 htel_A
  · refine ⟨I, compEarly2 p m r, instBounded_length M p m r, hV_I, hP_I,
      compEarly2_feasible hp hM hMp, ?_, ?_⟩
    · rw [compEarly2_tel]; omega
    · rw [compEarly2_tel]
      have hm_le : m ≤ m * (p - 1) := by
        have h1 : 1 ≤ p - 1 := by omega
        calc m = m * 1 := (Nat.mul_one m).symm
          _ ≤ m * (p - 1) := Nat.mul_le_mul_left m h1
      have h2 : r + m + (M - 1) + m * (p - 1) ≤ 2 * (M - 1) + 2 * (m * (p - 1)) := by omega
      calc ((M - 1) + m * (p - 1) * (M / p)) * (r + m + (M - 1) + m * (p - 1))
          = (r + m + (M - 1) + m * (p - 1)) * ((M - 1) + m * (p - 1) * (M / p)) := Nat.mul_comm _ _
        _ ≤ (2 * (M - 1) + 2 * (m * (p - 1))) * tel I (A.sched I) := Nat.mul_le_mul h2 htel_A

end KVCache

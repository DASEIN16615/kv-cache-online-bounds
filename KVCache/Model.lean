/-
  KVCache/Model.lean
  Exact discrete model for Fully Online Nonpreemptive KV-Cache Scheduling
  (matching Jaillet et al. 2025 and D'Ambrosio, arXiv:2608.16944v1, 2026).
  Pure Lean 4 Core (v4.14.0), zero Mathlib dependency.
-/

namespace KVCache

/-- A labeled LLM inference request q = (reqId, arrival, prompt, output). -/
structure Request where
  reqId   : Nat
  arrival : Nat
  prompt  : Nat
  output  : Nat
  deriving DecidableEq, Repr

/-- Individual feasibility at memory capacity M: s_q >= 1, o_q >= 1, s_q + o_q <= M. -/
def Request.valid (M : Nat) (q : Request) : Prop :=
  1 ≤ q.prompt ∧ 1 ≤ q.output ∧ q.prompt + q.output ≤ M

/-- A finite instance is a list of labeled requests. -/
abbrev Instance := List Request

/-- Every request in the instance is individually feasible at memory M and has a unique reqId. -/
def ValidInstance (M : Nat) (I : Instance) : Prop :=
  (∀ q ∈ I, q.valid M) ∧ (I.map Request.reqId).Nodup

/-- Exact start-of-round KV-cache memory usage of request q at round t given start time b. -/
def roundMem (q : Request) (b t : Nat) : Nat :=
  if b ≤ t ∧ t < b + q.output then q.prompt + (t - b) + 1 else 0

/-- Sum of a list of natural numbers (explicit helper for clean induction). -/
def sumNat : List Nat → Nat
  | [] => 0
  | x :: xs => x + sumNat xs

theorem sumNat_nil : sumNat [] = 0 := rfl
theorem sumNat_cons (x : Nat) (xs : List Nat) : sumNat (x :: xs) = x + sumNat xs := rfl

theorem sumNat_append (xs ys : List Nat) : sumNat (xs ++ ys) = sumNat xs + sumNat ys := by
  induction xs with
  | nil => simp [sumNat]
  | cons x xs ih =>
    simp [sumNat, ih, Nat.add_assoc]

theorem sumNat_le_sumNat {α : Type} (l : List α) (f g : α → Nat)
    (h : ∀ x ∈ l, f x ≤ g x) : sumNat (l.map f) ≤ sumNat (l.map g) := by
  induction l with
  | nil => simp [sumNat]
  | cons a tl ih =>
    simp only [List.map_cons, sumNat_cons]
    have h1 : f a ≤ g a := h a (List.mem_cons_self a tl)
    have h2 : sumNat (tl.map f) ≤ sumNat (tl.map g) :=
      ih (fun x hx => h x (List.mem_cons_of_mem a hx))
    omega

theorem sumNat_const {α : Type} (l : List α) (c : Nat) :
    sumNat (l.map (fun _ => c)) = l.length * c := by
  induction l with
  | nil => simp [sumNat]
  | cons a tl ih =>
    simp [sumNat, ih, Nat.succ_mul, Nat.add_comm]

theorem sumNat_ge_mul_of_le (l : List Nat) (c : Nat) (h : ∀ x ∈ l, c ≤ x) :
    l.length * c ≤ sumNat l := by
  induction l with
  | nil => simp [sumNat]
  | cons a tl ih =>
    simp only [List.length_cons, sumNat_cons]
    have h1 : c ≤ a := h a (List.mem_cons_self a tl)
    have h2 : tl.length * c ≤ sumNat tl := ih (fun x hx => h x (List.mem_cons_of_mem a hx))
    have h3 : (tl.length + 1) * c = tl.length * c + c := Nat.succ_mul tl.length c
    omega

theorem sumNat_map_add {α : Type} (l : List α) (f g : α → Nat) :
    sumNat (l.map (fun x => f x + g x)) = sumNat (l.map f) + sumNat (l.map g) := by
  induction l with
  | nil => simp [sumNat]
  | cons a tl ih =>
    simp only [List.map_cons, sumNat_cons, ih]
    omega

theorem sumNat_map_sub_add {α : Type} (l : List α) (f g : α → Nat)
    (h : ∀ x ∈ l, g x ≤ f x) :
    sumNat (l.map (fun x => f x - g x)) + sumNat (l.map g) = sumNat (l.map f) := by
  induction l with
  | nil => simp [sumNat]
  | cons a tl ih =>
    simp only [List.map_cons, sumNat_cons]
    have h1 : g a ≤ f a := h a (List.mem_cons_self a tl)
    have h2 := ih (fun x hx => h x (List.mem_cons_of_mem a hx))
    omega

theorem mem_le_sumNat {α : Type} (l : List α) (f : α → Nat) {x : α} (hx : x ∈ l) :
    f x ≤ sumNat (l.map f) := by
  induction l with
  | nil => cases hx
  | cons a tl ih =>
    simp only [List.map_cons, sumNat_cons]
    cases hx with
    | head => omega
    | tail _ hmem =>
      have := ih hmem
      omega

theorem sumNat_filter_add (l : List Nat) (p : Nat → Bool) :
    sumNat (l.filter p) + sumNat (l.filter (fun x => !p x)) = sumNat l := by
  induction l with
  | nil => simp [sumNat]
  | cons a tl ih =>
    cases hp : p a <;> simp [List.filter_cons, hp, sumNat] <;> omega

theorem length_filter_add (l : List Nat) (p : Nat → Bool) :
    (l.filter p).length + (l.filter (fun x => !p x)).length = l.length := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    cases hp : p a <;> simp [List.filter_cons, hp] <;> omega

theorem count_filter_le (l : List Nat) (p : Nat → Bool) (t : Nat) :
    (l.filter p).count t ≤ l.count t := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    cases hp : p a <;> simp [List.filter_cons, hp, List.count_cons] <;> omega

theorem length_filter_beq (l : List Nat) (t : Nat) :
    (l.filter (fun x => x == t)).length = l.count t := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    by_cases h : a = t
    · subst h; simp [List.filter_cons, List.count_cons, ih]
    · have hne : (a == t) = false := beq_false_of_ne h
      simp [List.filter_cons, hne, List.count_cons, ih]

/-- Counting bound: if every element of l is >= T0 and no value occurs more than w times,
    and m * w <= l.length, then 2 * sumNat l >= 2 * l.length * T0 + w * m * (m - 1).
    Unifies Theorem 1 (w=1), Theorem 2 (w=p-1), and Theorem 3 (w=1) for arbitrary reorderings. -/
theorem sumNat_ge_of_count_le (w : Nat) :
    ∀ (m T₀ : Nat) (l : List Nat),
      (∀ x ∈ l, T₀ ≤ x) →
      (∀ t, l.count t ≤ w) →
      m * w ≤ l.length →
      2 * l.length * T₀ + w * m * (m - 1) ≤ 2 * sumNat l := by
  intro m
  induction m with
  | zero =>
    intro T₀ l hge _ _
    have h1 := sumNat_ge_mul_of_le l T₀ hge
    simp only [Nat.mul_zero, Nat.zero_mul, Nat.add_zero]
    have h2 : 2 * l.length * T₀ = 2 * (l.length * T₀) := by rw [Nat.mul_assoc]
    omega
  | succ m ih =>
    intro T₀ l hge hcnt hlen
    let p : Nat → Bool := fun x => x == T₀
    let l_eq := l.filter p
    let l_gt := l.filter (fun x => !p x)
    have hsum : sumNat l_eq + sumNat l_gt = sumNat l := sumNat_filter_add l p
    have hlen_split : l_eq.length + l_gt.length = l.length := length_filter_add l p
    have h_eq_len : l_eq.length ≤ w := by
      have : l_eq.length = l.count T₀ := length_filter_beq l T₀
      rw [this]
      exact hcnt T₀
    have h_gt_ge : ∀ x ∈ l_gt, T₀ + 1 ≤ x := by
      intro x hx
      have hx' := List.mem_filter.mp hx
      have h1 : T₀ ≤ x := hge x hx'.1
      have hne : x ≠ T₀ := by
        intro heq
        subst heq
        simp [p] at hx'
      omega
    have h_gt_cnt : ∀ t, l_gt.count t ≤ w := fun t =>
      Nat.le_trans (count_filter_le l (fun x => !p x) t) (hcnt t)
    have h_gt_len : m * w ≤ l_gt.length := by
      have hmw : (m + 1) * w = m * w + w := Nat.succ_mul m w
      omega
    have h_ih := ih (T₀ + 1) l_gt h_gt_ge h_gt_cnt h_gt_len
    have h_eq_sum : l_eq.length * T₀ ≤ sumNat l_eq := by
      apply sumNat_ge_mul_of_le
      intro x hx
      exact hge x (List.mem_filter.mp hx).1
    have h_alg1 : 2 * l_gt.length * (T₀ + 1) = 2 * l_gt.length * T₀ + 2 * l_gt.length := by
      rw [Nat.mul_add, Nat.mul_one]
    have h_alg2 : 2 * l.length * T₀ = 2 * l_eq.length * T₀ + 2 * l_gt.length * T₀ := by
      rw [← hlen_split, Nat.mul_add, Nat.add_mul]
    have h_alg3 : w * (m + 1) * m = w * m * (m - 1) + 2 * (m * w) := by
      cases m with
      | zero => simp
      | succ m' =>
        have e1 : w * (m' + 1 + 1) * (m' + 1) = w * (m' + 1) * m' + 2 * ((m' + 1) * w) := by
          have s1 : w * (m' + 1 + 1) = w * (m' + 1) + w := Nat.mul_succ w (m' + 1)
          rw [s1, Nat.add_mul, Nat.mul_succ (w * (m' + 1)) m']
          have s2 : (m' + 1) * w = w * (m' + 1) := Nat.mul_comm (m' + 1) w
          rw [s2]
          omega
        simpa using e1
    have h_eq_mul : 2 * l_eq.length * T₀ = 2 * (l_eq.length * T₀) := Nat.mul_assoc 2 l_eq.length T₀
    have h_sub : (m + 1) - 1 = m := Nat.add_sub_cancel m 1
    rw [h_sub]
    omega

/-- Sum of `List.range k` multiplied by 2 equals `k * (k - 1)`. -/
theorem two_mul_sumNat_range (k : Nat) : 2 * sumNat (List.range k) = k * (k - 1) := by
  induction k with
  | zero => simp [sumNat]
  | succ k ih =>
    rw [List.range_succ, sumNat_append]
    simp only [sumNat_cons, sumNat_nil, Nat.add_zero]
    cases k with
    | zero => simp [sumNat]
    | succ k' =>
      have ih' : 2 * sumNat (List.range (k' + 1)) = (k' + 1) * k' := by
        simpa [Nat.add_sub_cancel] using ih
      have h1 : (k' + 1 + 1) * (k' + 1) = (k' + 1) * k' + 2 * (k' + 1) := by
        have s1 : (k' + 1 + 1) * (k' + 1) = (k' + 1) * (k' + 1) + (k' + 1) :=
          Nat.succ_mul (k' + 1) (k' + 1)
        rw [s1, Nat.mul_succ (k' + 1) k']
        omega
      have hsub : (k' + 1 + 1) - 1 = k' + 1 := Nat.add_sub_cancel (k' + 1) 1
      rw [hsub]
      omega

/-- Counting bound via memory capacity: if each item in l has value 0 or >= c_min,
    and sumNat (l.map f) <= M, then the number of items with f x >= c_min times c_min is <= M. -/
theorem count_active_le_of_totalMem {α : Type} (l : List α) (f : α → Nat) (c_min M : Nat)
    (hsum : sumNat (l.map f) ≤ M) :
    (l.filter (fun x => decide (c_min ≤ f x))).length * c_min ≤ M := by
  have h1 : (l.filter (fun x => decide (c_min ≤ f x))).length * c_min ≤ sumNat (l.map f) := by
    induction l with
    | nil => simp [sumNat]
    | cons a tl ih =>
      simp only [List.filter_cons, List.map_cons, sumNat_cons]
      have ihtl := ih (Nat.le_trans (Nat.le_add_left _ _) hsum)
      by_cases ha : c_min ≤ f a
      · simp only [ha, decide_True, ↓reduceIte, List.length_cons]
        have hm : ((tl.filter (fun x => decide (c_min ≤ f x))).length + 1) * c_min =
            (tl.filter (fun x => decide (c_min ≤ f x))).length * c_min + c_min :=
          Nat.succ_mul _ _
        omega
      · simp only [ha, decide_False, Bool.false_eq_true, ↓reduceIte]
        omega
  exact Nat.le_trans h1 hsum

/-- Helper relating filtered length on a list to `List.count` on its image under `g`. -/
theorem count_map_eq_length_filter {α : Type} (l : List α) (g : α → Nat) (t : Nat) :
    (l.map g).count t = (l.filter (fun x => g x == t)).length := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    by_cases h : g a = t
    · simp [List.map_cons, List.count_cons, List.filter_cons, h, ih]
    · have hne : (g a == t) = false := beq_false_of_ne h
      simp [List.map_cons, List.count_cons, List.filter_cons, hne, ih]

/-- Total memory used at round t under start-time assignment sched. -/
def totalMem (I : Instance) (sched : Nat → Nat) (t : Nat) : Nat :=
  sumNat (I.map (fun q => roundMem q (sched q.reqId) t))

/-- Feasibility of a schedule: release constraints and per-round memory capacity <= M. -/
def Feasible (M : Nat) (I : Instance) (sched : Nat → Nat) : Prop :=
  (∀ q ∈ I, q.arrival ≤ sched q.reqId) ∧ (∀ t : Nat, totalMem I sched t ≤ M)

/-- Total end-to-end latency TEL(I; sched) = sum_{q in I} ((b_q + o_q) - a_q). -/
def tel (I : Instance) (sched : Nat → Nat) : Nat :=
  sumNat (I.map (fun q => (sched q.reqId + q.output) - q.arrival))

/-- Requests revealed through round t (a_q <= t). -/
def revealedThrough (t : Nat) (I : Instance) : Instance :=
  I.filter (fun q => decide (q.arrival ≤ t))

/-- A deterministic causal online scheduler at fixed memory capacity M. -/
structure CausalScheduler (M : Nat) where
  sched : Instance → (Nat → Nat)
  feasible : ∀ I, ValidInstance M I → Feasible M I (sched I)
  causal : ∀ I₁ I₂ t, ValidInstance M I₁ → ValidInstance M I₂ →
    revealedThrough t I₁ = revealedThrough t I₂ →
    ∀ q ∈ revealedThrough t I₁, (sched I₁ q.reqId ≤ t ↔ sched I₂ q.reqId ≤ t)

/-- Monotonicity of revealedThrough prefix equality: if equal through t₂ and t₁ <= t₂, equal through t₁. -/
theorem revealedThrough_prefix {t₁ t₂ : Nat} (hle : t₁ ≤ t₂) {I₁ I₂ : Instance}
    (heq : revealedThrough t₂ I₁ = revealedThrough t₂ I₂) :
    revealedThrough t₁ I₁ = revealedThrough t₁ I₂ := by
  have hfilt : ∀ I : Instance,
      revealedThrough t₁ I = (revealedThrough t₂ I).filter (fun q => decide (q.arrival ≤ t₁)) := by
    intro I
    induction I with
    | nil => rfl
    | cons q qs ih =>
      unfold revealedThrough at ih ⊢
      simp only [List.filter_cons]
      by_cases h2 : q.arrival ≤ t₂
      · by_cases h1 : q.arrival ≤ t₁
        · simp [h1, h2, ih]
        · simp [h1, h2, ih]
      · have h1 : ¬ (q.arrival ≤ t₁) := by omega
        simp [h1, h2, ih]
  rw [hfilt I₁, hfilt I₂, heq]

/-- Causal commitment (Lemma 3 of D'Ambrosio 2026):
    If I₁ and I₂ reveal identical requests through b = A.sched I₁ q.reqId,
    and q arrives by b, then A starts q at the exact same round b in I₂. -/
theorem causal_start_eq {M : Nat} (A : CausalScheduler M)
    {I₁ I₂ : Instance} (hV₁ : ValidInstance M I₁) (hV₂ : ValidInstance M I₂)
    {q : Request} (hq : q ∈ I₁) (hq_arr : q.arrival ≤ A.sched I₁ q.reqId)
    (heq : revealedThrough (A.sched I₁ q.reqId) I₁ = revealedThrough (A.sched I₁ q.reqId) I₂) :
    A.sched I₂ q.reqId = A.sched I₁ q.reqId := by
  let b := A.sched I₁ q.reqId
  have hq_rev : q ∈ revealedThrough b I₁ := by
    unfold revealedThrough
    rw [List.mem_filter]
    exact ⟨hq, decide_eq_true hq_arr⟩
  have hle2 : A.sched I₂ q.reqId ≤ b :=
    (A.causal I₁ I₂ b hV₁ hV₂ heq q hq_rev).mp (Nat.le_refl b)
  by_cases hlt : A.sched I₂ q.reqId < b
  · let t := A.sched I₂ q.reqId
    have ht_le : t ≤ b := Nat.le_of_lt hlt
    have heq_t : revealedThrough t I₁ = revealedThrough t I₂ :=
      revealedThrough_prefix ht_le heq
    have hq_in_I2 : q ∈ I₂ := by
      have hq_rev2 : q ∈ revealedThrough b I₂ := heq ▸ hq_rev
      unfold revealedThrough at hq_rev2
      exact (List.mem_filter.mp hq_rev2).1
    have hq_arr_t : q.arrival ≤ t := (A.feasible I₂ hV₂).1 q hq_in_I2
    have hq_rev_t : q ∈ revealedThrough t I₁ := by
      unfold revealedThrough
      rw [List.mem_filter]
      exact ⟨hq, decide_eq_true hq_arr_t⟩
    have hle1 : A.sched I₁ q.reqId ≤ t :=
      (A.causal I₁ I₂ t hV₁ hV₂ heq_t q hq_rev_t).mpr (Nat.le_refl t)
    omega
  · omega

/-- Causal non-early-start: if I₁ and I₂ agree through every t < r, q ∈ I₁ has arrival 0,
    and A starts q at >= r in I₁, then A cannot start q before r in I₂. -/
theorem causal_start_ge {M : Nat} (A : CausalScheduler M)
    {I₁ I₂ : Instance} (hV₁ : ValidInstance M I₁) (hV₂ : ValidInstance M I₂)
    {q : Request} (hq : q ∈ I₁) (hq0 : q.arrival = 0) {r : Nat}
    (hge : r ≤ A.sched I₁ q.reqId)
    (heq : ∀ t < r, revealedThrough t I₁ = revealedThrough t I₂) :
    r ≤ A.sched I₂ q.reqId := by
  by_cases hlt : A.sched I₂ q.reqId < r
  · let t := A.sched I₂ q.reqId
    have heq_t : revealedThrough t I₁ = revealedThrough t I₂ := heq t hlt
    have hq_rev_t : q ∈ revealedThrough t I₁ := by
      unfold revealedThrough
      rw [List.mem_filter]
      exact ⟨hq, decide_eq_true (by omega)⟩
    have hle1 : A.sched I₁ q.reqId ≤ t :=
      (A.causal I₁ I₂ t hV₁ hV₂ heq_t q hq_rev_t).mpr (Nat.le_refl t)
    omega
  · omega


/-- Strict total order on requests by (arrival, reqId) for the canonical causal serial witness. -/
def reqLt (r q : Request) : Bool :=
  decide (r.arrival < q.arrival ∨ (r.arrival = q.arrival ∧ r.reqId < q.reqId))

/-- Canonical causal serial start time of a request q in instance I. -/
def serialStart (I : Instance) (q : Request) : Nat :=
  q.arrival + sumNat ((I.filter (fun r => reqLt r q)).map Request.output)

/-- Lookup-based canonical causal serial scheduler function. -/
def serialSched (I : Instance) (id : Nat) : Nat :=
  match I.find? (fun q => q.reqId == id) with
  | some q => serialStart I q
  | none => 0

private theorem find?_reqId_of_nodup :
    ∀ (I : Instance) (_hnd : (I.map Request.reqId).Nodup) {q : Request} (_hq : q ∈ I),
      I.find? (fun r => r.reqId == q.reqId) = some q
  | [], _, _, hq => nomatch hq
  | r :: rs, hnd, q, hq => by
    simp only [List.map_cons, List.nodup_cons] at hnd
    simp only [List.find?_cons]
    rcases List.mem_cons.mp hq with rfl | hq_rs
    · simp
    · have hne : r.reqId ≠ q.reqId := by
        intro heq
        exact hnd.1 (heq ▸ List.mem_map_of_mem Request.reqId hq_rs)
      have hbf : (r.reqId == q.reqId) = false := beq_false_of_ne hne
      simp only [hbf]
      exact find?_reqId_of_nodup rs hnd.2 hq_rs

private theorem serialSched_eq_of_mem {I : Instance} (hnd : (I.map Request.reqId).Nodup)
    {q : Request} (hq : q ∈ I) :
    serialSched I q.reqId = serialStart I q := by
  unfold serialSched
  rw [find?_reqId_of_nodup I hnd hq]

private theorem sumNat_filter_lt_le (I : Instance) {r q : Request}
    (hr : r ∈ I) (hlt : reqLt r q = true) :
    sumNat ((I.filter (fun x => reqLt x r)).map Request.output) + r.output ≤
      sumNat ((I.filter (fun x => reqLt x q)).map Request.output) := by
  induction I with
  | nil => cases hr
  | cons a tl ih =>
    simp only [List.filter_cons]
    rcases List.mem_cons.mp hr with rfl | hr_tl
    · have hself : reqLt r r = false := by
        unfold reqLt; simp
      have hmono : sumNat ((tl.filter (fun x => reqLt x r)).map Request.output) ≤
          sumNat ((tl.filter (fun x => reqLt x q)).map Request.output) := by
        clear hr ih hself
        induction tl with
        | nil => simp [sumNat]
        | cons b bs ihb =>
          simp only [List.filter_cons]
          by_cases hba : reqLt b r = true
          · have hbq : reqLt b q = true := by
              unfold reqLt at hba hlt ⊢
              simp only [decide_eq_true_eq] at hba hlt ⊢
              omega
            simp only [hba, hbq, ite_true, List.map_cons, sumNat_cons]
            omega
          · have hbaf : reqLt b r = false := Bool.eq_false_iff.mpr hba
            simp only [hbaf, Bool.false_eq_true, ite_false]
            by_cases hbq : reqLt b q = true
            · simp only [hbq, ite_true, List.map_cons, sumNat_cons]; omega
            · have hbqf : reqLt b q = false := Bool.eq_false_iff.mpr hbq
              simp only [hbqf, Bool.false_eq_true, ite_false]; exact ihb
      simp only [hself, hlt, Bool.false_eq_true, ite_false, ite_true, List.map_cons, sumNat_cons]
      omega
    · have ihtl := ih hr_tl
      by_cases har : reqLt a r = true
      · have haq : reqLt a q = true := by
          unfold reqLt at har hlt ⊢
          simp only [decide_eq_true_eq] at har hlt ⊢
          omega
        simp only [har, haq, ite_true, List.map_cons, sumNat_cons]
        omega
      · have harf : reqLt a r = false := Bool.eq_false_iff.mpr har
        simp only [harf, Bool.false_eq_true, ite_false]
        by_cases haq : reqLt a q = true
        · simp only [haq, ite_true, List.map_cons, sumNat_cons]; omega
        · have haqf : reqLt a q = false := Bool.eq_false_iff.mpr haq
          simp only [haqf, Bool.false_eq_true, ite_false]; exact ihtl

private theorem serialStart_disjoint {I : Instance} {r q : Request}
    (hr : r ∈ I) (hlt : reqLt r q = true) :
    serialStart I r + r.output ≤ serialStart I q := by
  have harr : r.arrival ≤ q.arrival := by
    unfold reqLt at hlt
    simp only [decide_eq_true_eq] at hlt
    omega
  have hsum := sumNat_filter_lt_le I hr hlt
  unfold serialStart
  omega

private theorem roundMem_le_M {M : Nat} {q : Request} (hq : q.valid M) (b t : Nat) :
    roundMem q b t ≤ M := by
  unfold roundMem
  split
  · rcases hq with ⟨_, _, hle⟩
    omega
  · exact Nat.zero_le M

private theorem sumNat_roundMem_zero_of_disjoint (L : List Request) (I : Instance)
    (hnd : (I.map Request.reqId).Nodup)
    (hsub : ∀ x ∈ L, x ∈ I) (t : Nat)
    (hact : ∀ x ∈ L, ¬ (serialStart I x ≤ t ∧ t < serialStart I x + x.output)) :
    sumNat (L.map (fun x => roundMem x (serialSched I x.reqId) t)) = 0 := by
  induction L with
  | nil => rfl
  | cons a tl ih =>
    simp only [List.map_cons, sumNat_cons]
    have haI : a ∈ I := hsub a (List.mem_cons_self a tl)
    rw [serialSched_eq_of_mem hnd haI]
    have hna := hact a (List.mem_cons_self a tl)
    have hrm : roundMem a (serialStart I a) t = 0 := by
      unfold roundMem; simp [hna]
    have htl := ih (fun x hx => hsub x (List.mem_cons_of_mem a hx))
      (fun x hx => hact x (List.mem_cons_of_mem a hx))
    omega

private theorem totalMem_serial_aux (L : List Request) (M : Nat) (I : Instance)
    (hV : ValidInstance M I)
    (hsub : ∀ x ∈ L, x ∈ I)
    (hndL : (L.map Request.reqId).Nodup) (t : Nat) :
    sumNat (L.map (fun x => roundMem x (serialSched I x.reqId) t)) ≤ M := by
  induction L with
  | nil => simp [sumNat]
  | cons a tl ih =>
    simp only [List.map_cons, List.nodup_cons] at hndL
    simp only [List.map_cons, sumNat_cons]
    have haI : a ∈ I := hsub a (List.mem_cons_self a tl)
    rw [serialSched_eq_of_mem hV.2 haI]
    by_cases hact : serialStart I a ≤ t ∧ t < serialStart I a + a.output
    · have htl_zero : sumNat (tl.map (fun x => roundMem x (serialSched I x.reqId) t)) = 0 := by
        apply sumNat_roundMem_zero_of_disjoint tl I hV.2 (fun x hx => hsub x (List.mem_cons_of_mem a hx)) t
        intro x hx hxact
        have hxI : x ∈ I := hsub x (List.mem_cons_of_mem a hx)
        have hne : a.reqId ≠ x.reqId := fun heq => hndL.1 (heq ▸ List.mem_map_of_mem Request.reqId hx)
        by_cases hlt : reqLt a x = true
        · have hdisj := serialStart_disjoint haI hlt; omega
        · have hlt' : reqLt x a = true := by
            unfold reqLt at hlt ⊢
            simp only [decide_eq_true_eq] at hlt ⊢
            omega
          have hdisj := serialStart_disjoint hxI hlt'; omega
      have ha_le : roundMem a (serialStart I a) t ≤ M := roundMem_le_M (hV.1 a haI) _ t
      omega
    · have hrm : roundMem a (serialStart I a) t = 0 := by
        unfold roundMem; simp [hact]
      have htl := ih (fun x hx => hsub x (List.mem_cons_of_mem a hx)) hndL.2
      omega

private theorem filter_reqLt_eq_revealedThrough (I : Instance) {q : Request} {t : Nat}
    (hqt : q.arrival ≤ t) :
    I.filter (fun r => reqLt r q) = (revealedThrough t I).filter (fun r => reqLt r q) := by
  unfold revealedThrough
  induction I with
  | nil => rfl
  | cons r rs ih =>
    simp only [List.filter_cons]
    by_cases hlt : reqLt r q = true
    · have hrt : r.arrival ≤ t := by
        unfold reqLt at hlt
        simp only [decide_eq_true_eq] at hlt
        omega
      simp [hlt, hrt, ih]
    · have hltf : reqLt r q = false := Bool.eq_false_iff.mpr hlt
      by_cases hrt : r.arrival ≤ t
      · simp [hltf, hrt, ih]
      · simp [hltf, hrt, ih]

/-- Explicit non-vacuous causal online scheduler witness (serial execution by (arrival, reqId)). -/
def serialScheduler (M : Nat) : CausalScheduler M where
  sched := serialSched
  feasible := by
    intro I hV
    constructor
    · intro q hq
      rw [serialSched_eq_of_mem hV.2 hq]
      exact Nat.le_add_right _ _
    · intro t
      exact totalMem_serial_aux I M I hV (fun _ hx => hx) hV.2 t
  causal := by
    intro I₁ I₂ t hV₁ hV₂ heq q hq
    have hq1 : q ∈ I₁ ∧ q.arrival ≤ t := by
      unfold revealedThrough at hq
      have h := List.mem_filter.mp hq
      exact ⟨h.1, of_decide_eq_true h.2⟩
    have hq2 : q ∈ I₂ := by
      have hq' : q ∈ revealedThrough t I₂ := heq ▸ hq
      unfold revealedThrough at hq'
      exact (List.mem_filter.mp hq').1
    have hstart : serialStart I₁ q = serialStart I₂ q := by
      unfold serialStart
      rw [filter_reqLt_eq_revealedThrough I₁ hq1.2,
          filter_reqLt_eq_revealedThrough I₂ hq1.2, heq]
    rw [serialSched_eq_of_mem hV₁.2 hq1.1, serialSched_eq_of_mem hV₂.2 hq2, hstart]

/-- Non-vacuity theorem: CausalScheduler M is inhabited for every memory capacity M. -/
theorem causalScheduler_nonempty (M : Nat) : Nonempty (CausalScheduler M) :=
  ⟨serialScheduler M⟩

end KVCache

/-
  Audit.lean
  Machine-checked kernel dependency report for kv_cache_online_bounds.
  Verifies all main theorems depend only on the standard Lean 4 foundations
  (propext, Classical.choice, Quot.sound).
-/
import KVCache

#print axioms KVCache.causal_start_eq
#print axioms KVCache.causal_start_ge
#print axioms KVCache.sumNat_ge_of_count_le
#print axioms KVCache.staggered_tel_lower_bound
#print axioms KVCache.theorem1_fixed_memory_deterministic_lower_bound
#print axioms KVCache.corollary1a_worst_memory_half_n_plus_1
#print axioms KVCache.corollary1b_fixed_memory_asymptotic
#print axioms KVCache.theorem2_bounded_prompt_lower_bound
#print axioms KVCache.theorem3_yao_randomized_lower_bound
#print axioms KVCache.serialScheduler
#print axioms KVCache.causalScheduler_nonempty
#print axioms KVCache.corollary3_yao_sqrt

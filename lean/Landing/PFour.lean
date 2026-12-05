import Landing.PFive

/-! A124056: 4 occurs infinitely often. Since 3 and 5 recur and both are primes, each outputs every integer
`≥ 3`; so every large prime occurs twice, and its second visit outputs 4. -/

namespace FactorCounting.Parent

open FactorCounting

theorem four_infinite : {n : ℕ | F n = 4}.Infinite := by
  have h5 : ∀ N, ∃ n > N, F n = 5 := fun N => by
    obtain ⟨n, hn, hNn⟩ := five_infinite.exists_gt N
    exact ⟨n, hNn, hn⟩
  have form5 : ∀ n, F n = 5 → F (n + 1) = 2 + occ n 5 := fun n h =>
    prime_succ (by norm_num) h (by have := index_ge_three (n := n) (by omega); omega)
  refine Set.infinite_of_forall_exists_gt fun N => ?_
  obtain ⟨p, hpN, hp⟩ := Nat.exists_infinite_primes (N + 10)
  obtain ⟨a, ha, ha'⟩ := emits three_rec form3 (show 2 + 1 ≤ p by omega)
  obtain ⟨c, hc, hc'⟩ := emits h5 form5 (show 2 + 1 ≤ p by omega)
  have hac : a + 1 ≠ c + 1 := by intro e; have : a = c := by omega
                                 subst this; omega
  have h2 := two_le_occ hac (M := a + c + 2) (by omega) (by omega) ha' hc'
  obtain ⟨m, -, hm, hocc⟩ := rank_le (v := p) (r := 2) (N := a + c + 2) (by omega) h2
  have hs := prime_succ hp hm (by have := hp.two_le; have := F_le m; omega)
  rw [hocc] at hs
  have := F_le m
  exact ⟨m + 1, by simp only [Set.mem_ofPred_eq]; omega, by omega⟩

end FactorCounting.Parent

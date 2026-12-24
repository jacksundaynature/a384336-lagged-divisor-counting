import Landing.P7Final

/-!
# The counts of 4 and 5 in A124056 (notes/09_seven_eight.md §§3–4: Lemmas 3 and 5)

Part of the Lean proof that 8 occurs infinitely often in A124056 (modules P8Fast, P8Layout, P8Emit,
P8Steady, P8Final): notes/09_seven_eight.md §§3–5 of the repository factor-counting-sequence and
Proposition C of `notes/20_eight_eleven_thirteen.md` here. It uses the lemmas of `Landing.P7Port`, which
are adapted from pull request lefttosolve2/open-math-agents#281431 by @Valdemar1703 (credits there).

`four_fast` (Lemma 3, unconditional): if `c n 3 ≥ 2^((u+10)t)` then `c n 4 ≥ 2^(ut)`.
`five_fast` (Lemma 5, if 8 occurs only finitely often): if `c n 3 ≥ 2^((u+20)t)` then
`c n 5 ≥ 2^(ut)`, for all large `t`.
Both use the first visits of `2q`, whose output is `4 + c(q) + c(2q)` (`double_out`).
-/
open Finset Filter

namespace A124056Seven

section Counts
variable {c : ℕ → ℕ → ℕ} (hc : ∀ n v, c n v = ((List.range n).map a).count v)
include hc

/-- The output of a visit of `2q`: `4 + c(q) + c(2q)`. -/
lemma double_out {q i : ℕ} (hq : Nat.Prime q) (h3 : 3 ≤ q) (he : a i = 2*q) :
    a (i+1) = 4 + c i q + c i (2*q) := by
  have hi := later_index (v := 2*q) (by omega) he
  have hne : (2:ℕ) ≠ q := by omega
  have h1 : 2*q ≠ q := by omega
  have h2 : 2*q ≠ 2 := by omega
  rw [outcome hc he, sum_prime_pair Nat.prime_two hq hne, ones hc (by omega), twos hc (by omega),
    add_visit hc i q, add_visit hc i (2*q), if_neg (fun h => h1 (he.symm.trans h)), if_pos he]
  omega

/-- Two different visits of `v` before `P` give `c P v ≥ 2`. -/
lemma two_before {v x y P : ℕ} (hx : a x = v) (hy : a y = v) (hxy : x ≠ y)
    (hxP : x < P) (hyP : y < P) : 2 ≤ c P v := by
  rcases lt_or_gt_of_ne hxy with h|h
  · have := after_visit hc hx h
    have := after_visit hc hy hyP
    omega
  · have := after_visit hc hy h
    have := after_visit hc hx hxP
    omega

/-- **Lemma 3** of note 09: the count of 4 is not much smaller than that of 3. -/
lemma four_fast {t u n : ℕ} (ht : 10 ≤ t) (hu : 2*u+30 ≤ t)
    (h3 : 2^((u+10)*t) ≤ c n 3) : 2^(u*t) ≤ c n 4 := by
  by_contra! hV
  have hc1 := at_most_three hc (v:=1) (by decide) (by decide) n
  by_cases hZ : 2^((u+4)*t) ≤ c n 5
  · have hg := common_gaps hc (r:=1) (v:=5) (y:=2^((u+4)*t)) (by decide) (by decide) hZ
      (fun d h1 h2 => by
        rw [show d = 3 by omega]
        exact (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (by omega))).trans h3)
    rw [show (5:ℕ).divisors.erase 5 = {1} by decide, sum_singleton] at hg
    simp only [Nat.reduceAdd] at hg
    have hpi := pi_scale (t:=t) (s:=u+3) (by omega) (by omega)
    have := scale_grow (by omega : 8 ≤ t) (show u < u+3 by omega)
    change (2^((u+4)*t)).primeCounting ≤ _ at hg
    rw [show u+3+1 = u+4 by omega] at hpi
    omega
  push Not at hZ
  have hh := two_charges hc (n:=n) (r:=1) (y:=2^((u+8)*t)) (b:=5) le_rfl (by decide : 0 < 2)
    {4,5} (by
      intro q hq5 hqy hq hcq
      have h2q : 2*q ≤ c n 3 + 1 := by
        have : 2*q ≤ 2^((u+8)*t+1) := by rw [pow_succ]; omega
        have := Nat.pow_le_pow_right (show 0 < 2 by decide) (show (u+8)*t+1 ≤ (u+10)*t by nlinarith)
        omega
      obtain ⟨j,hj,ej,ej'⟩ := list_hit hc (d:=3) le_rfl (by decide) (by omega) h2q
      have hpos : 0 < c n (2*q) := lt_of_le_of_lt (Nat.zero_le _) (after_visit hc ej' hj)
      obtain ⟨i,hi,ei,hr⟩ := visit hc hpos
      have hout := double_out hc hq (by omega) ei
      have := count_mono hc hi.le q
      refine ⟨i,hi,ei,?_⟩
      rw [hout, hr]
      simp only [mem_insert, mem_singleton]
      omega)
  rw [sum_insert (by decide), sum_singleton] at hh
  simp only [Nat.reduceAdd] at hh
  have hpi := pi_scale (t:=t) (s:=u+7) (by omega) (by omega)
  rw [show u+7+1 = u+8 by omega] at hpi
  have := scale_grow (by omega : 8 ≤ t) (show u+4 < u+7 by omega)
  have := scale_grow (by omega : 8 ≤ t) (show u < u+4 by omega)
  have : 256 ≤ 2^((u+4)*t) := le_trans (by decide : 256 ≤ 2^8)
    (Nat.pow_le_pow_right (by decide) (by nlinarith))
  omega

/-- The core of Lemma 5 of note 09: a large prime `q` with at most two visits, such that 3 and 4
have both delivered `2q`, makes some visit of `2q` output 5, 7 or 8. -/
lemma double_five_seven {q n : ℕ} (hq : Nat.Prime q) (h5 : 5 ≤ q)
    (h3 : 2*q ≤ c n 3 + 1) (h4 : 2*q ≤ c n 4 + 1) (hcq : c n q ≤ 2) :
    ∃ i < n, a i = 2*q ∧ (a (i+1) = 5 ∨ a (i+1) = 7 ∨ a (i+1) = 8) := by
  obtain ⟨j3,hj3,e3,e3'⟩ := list_hit hc (d:=3) le_rfl (by decide) (by omega) h3
  obtain ⟨j4,hj4,e4,e4'⟩ := list_hit hc (d:=4) (by decide) (by decide) (by omega) h4
  obtain ⟨k3,hk3,f3,f3'⟩ := earlier_in_list hc (by decide) (by decide) e3 e3' h5 (by omega)
  obtain ⟨k4,hk4,f4,f4'⟩ := earlier_in_list hc (by decide) (by decide) e4 e4' h5 (by omega)
  have hne : j3+1 ≠ j4+1 := fun h => by
    have : j3 = j4 := by omega
    subst this; rw [e3] at e4; omega
  have hne' : k3+1 ≠ k4+1 := fun h => by
    have : k3 = k4 := by omega
    subst this; rw [f3] at f4; omega
  -- P is the later of the two deliveries of 2q
  obtain ⟨P,Q,hP,hQ,hPn,hQP,hqP⟩ : ∃ P Q, a P = 2*q ∧ a Q = 2*q ∧ P < n ∧ Q < P ∧ 2 ≤ c P q := by
    rcases lt_or_gt_of_ne hne with h|h
    · exact ⟨j4+1,j3+1,e4',e3',hj4,h,two_before hc f3' f4' hne' (by omega) (by omega)⟩
    · exact ⟨j3+1,j4+1,e3',e4',hj3,h,two_before hc f3' f4' hne' (by omega) (by omega)⟩
  have hqP2 : c P q = 2 := le_antisymm ((count_mono hc hPn.le q).trans hcq) hqP
  have hrank := after_visit hc hQ hQP
  have houtP := double_out hc hq (by omega) hP
  by_cases h1 : c P (2*q) = 1
  · exact ⟨P,hPn,hP,Or.inr (Or.inl (by omega))⟩
  have h2 : 2 < c (P+1) (2*q) := by rw [add_visit hc, if_pos hP]; omega
  obtain ⟨i1,hi1,ei1,r1⟩ := visit hc (show 1 < c (P+1) (2*q) by omega)
  obtain ⟨i2,hi2,ei2,r2⟩ := visit hc h2
  have hi12 : i1 < i2 := by
    by_contra! h
    rcases h.lt_or_eq with h|h
    · have := after_visit hc ei2 h; omega
    · subst h; omega
  have o1 := double_out hc hq (by omega) ei1
  have o2 := double_out hc hq (by omega) ei2
  have m12 := count_mono hc hi12.le q
  have m2P := count_mono hc (show i2 ≤ P by omega) q
  by_cases hc1 : c i1 q = 1
  · exact ⟨i2,by omega,ei2,Or.inr (by omega)⟩
  · exact ⟨i1,by omega,ei1,by omega⟩

/-- **Lemma 5** of note 09: if 8 occurs only finitely often, the count of 5 is not much smaller
than that of 3. -/
lemma five_fast (h8 : {i : ℕ | a i = 8}.Finite) :
    ∀ᶠ t : ℕ in atTop, ∀ u n, 2*u+50 ≤ t → 2^((u+20)*t) ≤ c n 3 → 2^(u*t) ≤ c n 5 := by
  obtain ⟨B,hB⟩ := eventually_atTop.1 (after_last h8)
  filter_upwards [eventually_ge_atTop (B+20)] with t ht u n hu h3
  have hV := four_fast hc (t:=t) (n:=n) (u:=u+10) (by omega) (by omega)
    (by rw [show u+10+10 = u+20 by omega]; exact h3)
  by_contra! hZ
  have hc1 := at_most_three hc (v:=1) (by decide) (by decide) n
  by_cases h7 : 2^((u+4)*t) ≤ c n 7
  · have hg := common_gaps hc (r:=2) (v:=7) (y:=2^((u+4)*t)) (by decide) (by decide) h7
      (fun d h1 h2 => by
        rcases (show d = 3 ∨ d = 4 by omega) with rfl|rfl
        · exact (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (by omega))).trans h3
        · exact (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (by omega))).trans hV)
    rw [show (7:ℕ).divisors.erase 7 = {1} by decide, sum_singleton] at hg
    simp only [Nat.reduceAdd] at hg
    have hpi := pi_scale (t:=t) (s:=u+3) (by omega) (by omega)
    have := scale_grow (by omega : 8 ≤ t) (show u < u+3 by omega)
    change (2^((u+4)*t)).primeCounting ≤ _ at hg
    rw [show u+3+1 = u+4 by omega] at hpi
    omega
  push Not at h7
  have hh := two_charges hc (n:=n) (r:=2) (y:=2^((u+8)*t)) (b:=B+5) (by omega) (by decide : 0 < 2)
    {5,7} (by
      intro q hqb hqy hq hcq
      have hb2 : 2*q ≤ 2^((u+10)*t) := by
        have : 2*q ≤ 2^((u+8)*t+1) := by rw [pow_succ]; omega
        have := Nat.pow_le_pow_right (show 0 < 2 by decide) (show (u+8)*t+1 ≤ (u+10)*t by nlinarith)
        omega
      have hb3 : 2^((u+10)*t) ≤ c n 3 :=
        (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (by omega))).trans h3
      obtain ⟨i,hi,ei,ho⟩ := double_five_seven hc hq (by omega) (by omega) (by omega) hcq
      have h8' := hB (2*q) (by omega) i ei
      exact ⟨i,hi,ei,by simp only [mem_insert, mem_singleton]; omega⟩)
  rw [sum_insert (by decide), sum_singleton] at hh
  simp only [Nat.reduceAdd] at hh
  have hpi := pi_scale (t:=t) (s:=u+7) (by omega) (by omega)
  rw [show u+7+1 = u+8 by omega] at hpi
  have := scale_grow (by omega : 8 ≤ t) (show u+4 < u+7 by omega)
  have := scale_grow (by omega : 8 ≤ t) (show u < u+4 by omega)
  have hBt : B+7 ≤ 2^((u+4)*t) := le_trans (by have := Nat.lt_two_pow_self (n := t); omega)
    (Nat.pow_le_pow_right (by decide) (show t ≤ (u+4)*t by nlinarith))
  omega

end Counts
end A124056Seven

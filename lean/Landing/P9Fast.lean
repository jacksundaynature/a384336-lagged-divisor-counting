import Landing.P8Final

/-!
# Lemma N1 of notes/11_nine.md: if 9 occurs only finitely often, the count of 5 keeps up

Part of the Lean proof that 9 occurs infinitely often in A124056 (modules P9Fast to P9Final): notes/11_nine.md
of the repository factor-counting-sequence. It uses the lemmas of `Landing.P7Port`, which are adapted from pull
request lefttosolve2/open-math-agents#281431 by @Valdemar1703 (credits there), and those of `Landing.P8Fast` to
`Landing.P8Final`. The comparison of time intervals with sizes of primes and the forced consecutive outputs of a
product of primes come from the argument of @Valdemar1703 for 7.

If 9 is finite, every large prime has at most six visits. Fix a large prime `p₀`; it has
`s ∈ {4, 5, 6}` visits in all (3, 4, 5 and 7 deliver it). For a large prime `q` with at most two
visits whose product `p₀q` 3 and 4 have delivered, one of the first two visits of `p₀q` outputs
7, 10 or 11. With Lemma 1 (`common_gaps`) for 7, 10 and 11 this gives `nine_fast`.
-/
open Finset Filter

namespace A124056Seven

/-- A monotone bounded sequence of natural numbers is eventually constant. -/
lemma stabilizes {f : ℕ → ℕ} (hm : Monotone f) {K : ℕ} (hb : ∀ n, f n ≤ K) :
    ∃ L, ∀ n ≥ L, f n = f L := by
  by_contra! h
  have hh : ∀ j, ∃ n, j ≤ f n := by
    intro j
    induction j with
    | zero => exact ⟨0, Nat.zero_le _⟩
    | succ j ih =>
      obtain ⟨n,hn⟩ := ih
      obtain ⟨m,hm',hne⟩ := h n
      have := hm hm'
      exact ⟨m, by omega⟩
  obtain ⟨n,hn⟩ := hh (K+1)
  have := hb n
  omega

section Counts
variable {c : ℕ → ℕ → ℕ} (hc : ∀ n v, c n v = ((List.range n).map a).count v)
include hc

/-- **Lemma N1** of note 11: if 9 occurs only finitely often (and 3, 4, 5, 7 infinitely often),
the count of 5 is not much smaller than that of 3. -/
lemma nine_fast (h35 : ∀ d, 3 ≤ d → d ≤ 5 → {i : ℕ | a i = d}.Infinite)
    (h7 : {i : ℕ | a i = 7}.Infinite) (h9 : {i : ℕ | a i = 9}.Finite) :
    ∀ᶠ t : ℕ in atTop, ∀ u n, 2*u+80 ≤ t → 2^((u+30)*t) ≤ c n 3 → 2^(u*t) ≤ c n 5 := by
  obtain ⟨B1,hB1⟩ := eventually_atTop.1 (prime_cap hc (r:=6) h9)
  obtain ⟨B9,hB9⟩ := eventually_atTop.1 (after_last h9)
  obtain ⟨p0,hp0B,hp0⟩ := Nat.exists_infinite_primes (B1+B9+5)
  have cap0 : ∀ n, c n p0 ≤ 6 := hB1 p0 (by omega) hp0
  obtain ⟨L,hL⟩ := stabilizes (f := fun n => c n p0) (fun i j h => count_mono hc h p0) cap0
  -- `p₀` has at least four visits
  have s4 : 4 ≤ c L p0 := by
    have hD : Deliv ({3,4,5,7} : Finset ℕ) := by
      intro d hd
      simp only [mem_insert, mem_singleton] at hd
      rcases hd with h|h|h|h <;> rw [h]
      · exact ⟨Or.inl ⟨le_rfl, by decide⟩, h35 3 le_rfl (by decide)⟩
      · exact ⟨Or.inl ⟨by decide, by decide⟩, h35 4 (by decide) (by decide)⟩
      · exact ⟨Or.inl ⟨by decide, le_rfl⟩, h35 5 (by decide) le_rfl⟩
      · exact ⟨Or.inr ⟨by norm_num, by decide⟩, h7⟩
    obtain ⟨N3,hN3⟩ := (high hc (h35 3 le_rfl (by decide)) (p0+2)).exists_forall_of_atTop
    obtain ⟨N4,hN4⟩ := (high hc (h35 4 (by decide) (by decide)) (p0+2)).exists_forall_of_atTop
    obtain ⟨N5,hN5⟩ := (high hc (h35 5 (by decide) le_rfl) (p0+2)).exists_forall_of_atTop
    obtain ⟨N7,hN7⟩ := (high hc h7 (p0+2)).exists_forall_of_atTop
    let N := N3+N4+N5+N7+L
    have hl := lower_count hc hD (v:=p0) (by omega) N
    have hf : ({3,4,5,7} : Finset ℕ).filter (fun d => p0 + 2 ≤ c N d) = {3,4,5,7} := by
      apply filter_true_of_mem
      intro d hd
      simp only [mem_insert, mem_singleton] at hd
      rcases hd with h|h|h|h <;> rw [h]
      · exact hN3 N (by omega)
      · exact hN4 N (by omega)
      · exact hN5 N (by omega)
      · exact hN7 N (by omega)
    rw [hf] at hl
    have : c N p0 = c L p0 := hL N (by omega)
    have h4 : #({3,4,5,7} : Finset ℕ) = 4 := by decide
    omega
  have s6 := cap0 L
  -- primes `q` so large that the visits of `p₀q` come after the last visit of `p₀`
  set b := (range (L+1)).sup a + B1 + B9 + p0 + 5 with hb
  have late {q i : ℕ} (hq : b ≤ q) (ei : a i = p0*q) : c i p0 = c L p0 := by
    apply hL
    by_contra! hi
    have h1 : a i ≤ (range (L+1)).sup a := le_sup (f := a) (mem_range.mpr (by omega))
    have h2 : q ≤ p0*q := Nat.le_mul_of_pos_left _ hp0.pos
    omega
  filter_upwards [eventually_ge_atTop (b + p0 + 100)] with t ht u n hu h3
  have hV := four_fast hc (t:=t) (n:=n) (u:=u+20) (by omega) (by omega)
    (by rw [show u+20+10 = u+30 by omega]; exact h3)
  by_contra! hZ
  have hc1 := at_most_three hc (v:=1) (by decide) (by decide) n
  have hc2 := at_most_three hc (v:=2) (by decide) (by decide) n
  have lists : ∀ y', y' ≤ 2^((u+20)*t) → ∀ w, 3 ≤ w → w ≤ 2+2 → y' ≤ c n w := by
    intro y' hy' w h1 h2
    rcases (show w = 3 ∨ w = 4 by omega) with rfl|rfl
    · exact hy'.trans ((Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (by omega))).trans h3)
    · exact hy'.trans hV
  have hpi4 := pi_scale (t:=t) (s:=u+3) (by omega) (by omega)
  rw [show u+3+1 = u+4 by omega] at hpi4
  have g03 := scale_grow (by omega : 8 ≤ t) (show u < u+3 by omega)
  have y4 : 2^((u+4)*t) ≤ 2^((u+20)*t) :=
    Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (by omega))
  -- Lemma 1 for 7, 10 and 11
  by_cases h7' : 2^((u+4)*t) ≤ c n 7
  · have hg := common_gaps hc (r:=2) (v:=7) (by decide) (by decide) h7' (lists _ y4)
    rw [show (7:ℕ).divisors.erase 7 = {1} by decide, sum_singleton] at hg
    simp only [Nat.reduceAdd] at hg
    omega
  by_cases h10 : 2^((u+4)*t) ≤ c n 10
  · have hg := common_gaps hc (r:=2) (v:=10) (by decide) (by decide) h10 (lists _ y4)
    rw [show (10:ℕ).divisors.erase 10 = {1,2,5} by decide, sum_insert (by decide),
      sum_insert (by decide), sum_singleton] at hg
    simp only [Nat.reduceAdd] at hg
    omega
  by_cases h11 : 2^((u+4)*t) ≤ c n 11
  · have hg := common_gaps hc (r:=2) (v:=11) (by decide) (by decide) h11 (lists _ y4)
    rw [show (11:ℕ).divisors.erase 11 = {1} by decide, sum_singleton] at hg
    simp only [Nat.reduceAdd] at hg
    omega
  push Not at h7' h10 h11
  -- the products `p₀q`
  have hh := two_charges hc (n:=n) (r:=2) (y:=2^((u+8)*t)) (b:=b) (p:=p0) (by omega) hp0.pos
    {7,10,11} (by
      intro q hqb hqy hq hcq
      have hp0t : p0 ≤ 2^t := (Nat.lt_two_pow_self (n:=p0)).le.trans
        (Nat.pow_le_pow_right (by decide) (by omega))
      have hpq : p0*q ≤ 2^((u+20)*t) := by
        have := Nat.mul_le_mul hp0t hqy
        rw [← pow_add] at this
        exact this.trans (Nat.pow_le_pow_right (by decide) (by nlinarith))
      have hpq5 : 5 ≤ p0*q := by
        have := Nat.le_mul_of_pos_left q hp0.pos
        omega
      obtain ⟨j3,hj3,e3,e3'⟩ := list_hit hc (n:=n) (d:=3) (v:=p0*q) le_rfl (by decide) hpq5
        (by have := lists _ hpq 3 le_rfl (by decide); omega)
      obtain ⟨j4,hj4,e4,e4'⟩ := list_hit hc (n:=n) (d:=4) (v:=p0*q) (by decide) (by decide) hpq5
        (by have := lists _ hpq 4 (by decide) le_rfl; omega)
      have hne : j3+1 ≠ j4+1 := fun h => by
        have : j3 = j4 := by omega
        subst this; rw [e3] at e4; omega
      have two := two_before hc e3' e4' hne (by omega) (by omega)
      obtain ⟨i0,hi0,ei0,r0⟩ := visit hc (show 0 < c n (p0*q) by omega)
      obtain ⟨i1,hi1,ei1,r1⟩ := visit hc (show 1 < c n (p0*q) by omega)
      have h01 : i0 < i1 := by
        by_contra! h
        have := count_mono hc h (p0*q)
        omega
      have hne' : p0 ≠ q := by omega
      have o0 := pair_out hc hp0 hq hne' ei0
      have o1 := pair_out hc hp0 hq hne' ei1
      rw [late hqb ei0] at o0
      rw [late hqb ei1] at o1
      have m01 := count_mono hc h01.le q
      have m1n := count_mono hc hi1.le q
      have n0 := hB9 (p0*q) (by have := Nat.le_mul_of_pos_left q hp0.pos; omega) i0 ei0
      have n1 := hB9 (p0*q) (by have := Nat.le_mul_of_pos_left q hp0.pos; omega) i1 ei1
      simp only [mem_insert, mem_singleton]
      rcases (show c L p0 = 4 ∨ c L p0 = 5 ∨ c L p0 = 6 by omega) with hs|hs|hs
      · rcases (show c i0 q = 0 ∨ c i0 q = 1 by omega) with h|h
        · exact ⟨i0,hi0,ei0,by omega⟩
        · exact ⟨i1,hi1,ei1,by omega⟩
      · exact ⟨i1,hi1,ei1,by omega⟩
      · exact ⟨i0,hi0,ei0,by omega⟩)
  rw [sum_insert (by decide), sum_insert (by decide), sum_singleton] at hh
  simp only [Nat.reduceAdd] at hh
  have hpi8 := pi_scale (t:=t) (s:=u+7) (by omega) (by omega)
  rw [show u+7+1 = u+8 by omega] at hpi8
  have g47 := scale_grow (by omega : 8 ≤ t) (show u+4 < u+7 by omega)
  have g04 := scale_grow (by omega : 8 ≤ t) (show u < u+4 by omega)
  have hbt : b + 2 ≤ 2^((u+4)*t) := le_trans (by have := Nat.lt_two_pow_self (n := t); omega)
    (Nat.pow_le_pow_right (by decide) (show t ≤ (u+4)*t by nlinarith))
  omega

end Counts
end A124056Seven

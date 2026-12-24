import Landing.PFour

/-!
# Recurrence of seven in A124056 (port of the A384336 argument)

This file and `Landing.P7Final` transfer the proof that seven occurs infinitely often in
OEIS A384336, `seven_recurs` of pull request lefttosolve2/open-math-agents#281431 by
@Valdemar1703, to OEIS A124056, the sequence `FactorCounting.F` (`F 0 = 1`,
`F (n+1) = #{j ≤ n : F j ∣ F n}`). The lemmas are copied from the file
`reductions/oeis-a384336.R1.H2.R2.lean` of that pull request (commit 42e22e2, namespace
`DividendVisits`), only those that `seven_recurs` uses, with the same names and, apart from
the entry lemmas, the same proofs. The credits of that file are kept:

Credit for the basic recurrence formulas, the three and four argument, and
the reduction to prime multiplicities goes to @thehalvo. The finite cover
principle was observed by @csjune and proved by @ZedingZhang in PR 250866.
The comparison of the counts at 3, 4 and 6 uses @wzwzwz9394's desk note of
12 December 2026. A few elementary divisor and power estimates below are reused from
@jacksundaynature's proof of R1.H1 (PR 195846).
The method for seven (two sizes of prime and three intervals) is @Valdemar1703's.

What changes for A124056 (see `notes/09_seven_eight.md` §2 of the repository
factor-counting-sequence): the current term is counted, so
`F (i+1) = ∑ d ∣ F i, c (i+1) d` (`outcome`), where `c n d` counts `d` among the
first `n` terms; 1 occurs twice and 2 once (`ones`, `twos`); a visit of 4 outputs
`4 + c i 4` (`list_out`). The outputs of odd primes and of products of two distinct
primes are the same as in A384336 (`prime_out`, `pair_out`).
-/
-- Credit: @Valdemar1703
open Finset Filter

namespace A124056Seven

/-- A124056 with offset 0: `a i = F i`. -/
def a (i : ℕ) : ℕ := FactorCounting.F i

-- The next three facts about counts in lists are those of R1 (@thehalvo), for `a`.
theorem count_step (n v : ℕ) :
    ((List.range (n + 1)).map a).count v =
      ((List.range n).map a).count v + if a n = v then 1 else 0 := by
  by_cases h : a n = v <;> simp [List.range_succ, h]

private theorem list_count_mono (v : ℕ) {n m : ℕ} (h : n ≤ m) :
    ((List.range n).map a).count v ≤ ((List.range m).map a).count v := by
  induction m, h using Nat.le_induction with
  | base => rfl
  | succ m _ ih => rw [count_step]; omega

private theorem list_count_after {i n v : ℕ} (hi : a i = v) (hn : i < n) :
    ((List.range i).map a).count v + 1 ≤ ((List.range n).map a).count v := by
  have h := list_count_mono v (show i + 1 ≤ n from hn)
  rwa [count_step, if_pos hi] at h

theorem ranked_visit (v r : ℕ) {n : ℕ} (h : r < ((List.range n).map a).count v) :
    ∃ i, a i = v ∧ ((List.range i).map a).count v = r := by
  induction n with
  | zero => simp at h
  | succ n ih =>
    by_cases he : r < ((List.range n).map a).count v
    · exact ih he
    · rw [count_step] at h
      split at h <;> rename_i hv
      · exact ⟨n, hv, by omega⟩
      · omega

theorem unbounded_count (v : ℕ) (hinf : {i : ℕ | a i = v}.Infinite) (r : ℕ) :
    ∃ n, r ≤ ((List.range n).map a).count v := by
  induction r with
  | zero => exact ⟨0, Nat.zero_le _⟩
  | succ r ih =>
    obtain ⟨n, hn⟩ := ih
    obtain ⟨i, hi, hni⟩ := hinf.exists_gt n
    exact ⟨i + 1, by
      have hm := list_count_mono v hni.le
      have ha := list_count_after (n := i + 1) (show a i = v from hi) (by omega)
      omega⟩

section Counts
variable {c : ℕ → ℕ → ℕ} (hc : ∀ n v, c n v = ((List.range n).map a).count v)
include hc

lemma add_visit (n v : ℕ) :
    c (n+1) v = c n v + if a n = v then 1 else 0 := by
  rw [hc, hc, count_step]

lemma count_mono {i j : ℕ} (h : i ≤ j) (v : ℕ) : c i v ≤ c j v := by
  induction j, h using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih => rw [add_visit hc]; omega

lemma after_visit {i j v : ℕ} (hi : a i = v) (h : i < j) : c i v < c j v := by
  have hh := count_mono hc (show i + 1 ≤ j from h) v
  rw [add_visit hc, if_pos hi] at hh
  exact hh

lemma visit {n r v : ℕ} (hr : r < c n v) :
    ∃ i < n, a i = v ∧ c i v = r := by
  obtain ⟨i,hi,he⟩ := ranked_visit v r (show r < ((List.range n).map a).count v by rwa [← hc])
  rw [← hc] at he
  exact ⟨i, by by_contra! h; have := count_mono hc h v; omega, hi, he⟩

lemma hits (n v : ℕ) : c n v = #((range n).filter fun i => a i = v) := by
  induction n with
  | zero => simp [hc]
  | succ n ih =>
    rw [add_visit hc, ih, range_add_one, filter_insert]
    split <;> simp_all only [mem_filter, mem_range, Nat.lt_irrefl, false_and,
      not_false_eq_true, card_insert_of_notMem, add_zero]

lemma count_cap {v n : ℕ} (h : ∀ i ≥ n, a i ≠ v) {j : ℕ} (hj : n ≤ j) :
    c j v = c n v := by
  induction j, hj using Nat.le_induction with
  | base => rfl
  | succ i hi ih => rw [add_visit hc, if_neg (h i hi), ih, Nat.add_zero]

lemma high {v : ℕ} (hv : {i : ℕ | a i = v}.Infinite) (r : ℕ) :
    ∀ᶠ n in atTop, r ≤ c n v := by
  obtain ⟨i,hi⟩ := unbounded_count v hv r
  rw [← hc] at hi
  exact eventually_atTop.2 ⟨i, fun _ h => hi.trans (count_mono hc h v)⟩

end Counts


lemma pos_a (i : ℕ) : 0 < a i := FactorCounting.F_pos i

section Counts
variable {c : ℕ → ℕ → ℕ} (hc : ∀ n v, c n v = ((List.range n).map a).count v)
include hc

/-- `c (n+1)` is the occurrence count `occ n` of `FactorCounting`. -/
lemma count_occ (n v : ℕ) : c (n+1) v = FactorCounting.occ n v := by
  rw [hits hc]; rfl

lemma ones {i : ℕ} (hi : 2 ≤ i) : c i 1 = 2 := by
  obtain ⟨n,rfl⟩ : ∃ n, i = n+1 := ⟨i-1, by omega⟩
  rw [count_occ hc, FactorCounting.occ_one (by omega)]

lemma twos {i : ℕ} (hi : 3 ≤ i) : c i 2 = 1 := by
  obtain ⟨n,rfl⟩ : ∃ n, i = n+1 := ⟨i-1, by omega⟩
  rw [count_occ hc, FactorCounting.occ_two (by omega)]

/-- The current term is counted: this is the one change from A384336. -/
lemma outcome {i v : ℕ} (h : a i = v) :
    a (i+1) = ∑ d ∈ v.divisors, c (i+1) d := by
  subst h
  change FactorCounting.F (i+1) = _
  rw [FactorCounting.F_succ_sum]
  exact sum_congr rfl fun d _ => (count_occ hc i d).symm

lemma out_strict {i j : ℕ} (_hi : 0 < i) (hj : i < j) (h : a i = a j) :
    a (i+1) < a (j+1) := by
  rw [outcome hc h, outcome hc (i := j) rfl]
  exact sum_lt_sum (fun d _ => count_mono hc (by omega) d)
    ⟨a j, Nat.mem_divisors.mpr ⟨dvd_refl _, (pos_a j).ne'⟩,
      lt_of_le_of_lt (count_mono hc (by omega : i+1 ≤ j) _) (after_visit hc rfl (Nat.lt_succ_self j))⟩

lemma nvis {n v : ℕ} (h : c n v = 0) {i : ℕ} (hi : i < n) : a i ≠ v :=
  fun e => by have := after_visit hc e hi; omega

end Counts

lemma later_index {i v : ℕ} (h : 2 < v) (e : a i = v) : 3 ≤ i :=
  FactorCounting.Parent.index_ge_three (n := i) (by change 3 ≤ a i; omega)

section Counts
variable {c : ℕ → ℕ → ℕ} (hc : ∀ n v, c n v = ((List.range n).map a).count v)
include hc

lemma prime_out {p i : ℕ} (hp : Nat.Prime p) (h : 2 < p) (he : a i = p) :
    a (i+1) = 3 + c i p := by
  have hi := later_index h he
  rw [outcome hc he, Nat.Prime.divisors hp, sum_pair (Ne.symm hp.ne_one), ones hc (by omega),
    add_visit hc i p, if_pos he]
  omega

lemma list_out {d i : ℕ} (hd : 3 ≤ d) (hd' : d ≤ 5) (he : a i = d) :
    a (i+1) = (if d = 4 then 4 else 3) + c i d := by
  interval_cases d
  · exact prime_out hc (by decide) (by decide) he
  · have hi := later_index (by decide) he
    rw [outcome hc he, show (4:ℕ).divisors = {1,2,4} by decide, sum_insert (by decide),
      sum_insert (by decide), sum_singleton, ones hc (by omega), twos hc (by omega),
      add_visit hc i 4, if_pos he]
    simp only [if_true]; omega
  · exact prime_out hc (by decide) (by decide) he

lemma list_hit {n v d : ℕ} (hd : 3 ≤ d) (hd' : d ≤ 5) (hv : 5 ≤ v)
    (h : v ≤ c n d + 1) :
    ∃ i, i+1 < n ∧ a i = d ∧ a (i+1) = v := by
  let b := if d = 4 then 4 else 3
  have hb : 3 ≤ b ∧ b ≤ 5 := by unfold b; split <;> omega
  have hcnt : v-b < c n d := by omega
  obtain ⟨i,hi,e,hr⟩ := visit hc hcnt
  have eq := list_out hc hd hd' e
  change a (i+1) = b + c i d at eq
  have hout : a (i+1) = v := by omega
  by_cases hn : i+1 < n
  · exact ⟨i,hn,e,hout⟩
  · have hn' : n = i+1 := by omega
    subst n
    rw [add_visit hc, if_pos e] at h
    omega

lemma sources {r n v : ℕ}
    (hs : ∀ d ∈ Icc 3 (r+2), ∃ i, i+1 < n ∧ a i = d ∧ a (i+1) = v) :
    r ≤ c n v ∧ (c n v ≤ r → ∀ i, i+1 < n → a (i+1) = v → 3 ≤ a i ∧ a i ≤ r+2) := by
  let t := (range n).filter fun i => a i = v
  let s := t.image (fun i => a (i-1))
  have hs' : s.card ≤ c n v := by rw [hits hc]; exact card_image_le
  have hsub : Icc 3 (r+2) ⊆ s := by
    intro d hd
    obtain ⟨i,hi,e,hv'⟩ := hs d hd
    exact mem_image.mpr ⟨i+1,mem_filter.mpr ⟨mem_range.mpr hi,hv'⟩,by simpa using e⟩
  have he : #(Icc 3 (r+2)) = r := by rw [Nat.card_Icc]; omega
  have := card_le_card hsub
  refine ⟨by omega,?_⟩
  intro hv' i hi hi'
  have heq : Icc 3 (r+2) = s := eq_of_subset_of_card_le hsub (by omega)
  apply mem_Icc.mp
  rw [heq]
  exact mem_image.mpr ⟨i+1,mem_filter.mpr ⟨mem_range.mpr hi,hi'⟩,rfl⟩

lemma lists_count {n v r : ℕ} (h : r ≤ 3) (hv : 5 ≤ v)
    (hreach : ∀ d, 3 ≤ d → d ≤ r+2 → v ≤ c n d + 1) :
    r ≤ c n v ∧ (c n v ≤ r → ∀ i, i+1 < n → a (i+1) = v → 3 ≤ a i ∧ a i ≤ r+2) := by
  apply sources hc
  intro d hd
  obtain ⟨hl,hu⟩ := mem_Icc.mp hd
  exact list_hit hc hl (by omega) hv (hreach d hl hu)

lemma prime_cap {r : ℕ} (hf : {i : ℕ | a i = r+3}.Finite) :
    ∀ᶠ p in atTop, Nat.Prime p → ∀ n, c n p ≤ r := by
  obtain ⟨b,hb⟩ := hf.bddAbove
  filter_upwards [eventually_gt_atTop 2, eventually_gt_atTop ((range (b+1)).sup a)]
    with p hp hb' hpr n
  by_contra! h
  obtain ⟨i,_,e,he⟩ := visit hc h
  have h' : a (i+1) = r+3 := by rw [prime_out hc hpr hp e, he, add_comm]
  have hi : i+1 ≤ b := hb h'
  have := le_sup (f := a) (mem_range.mpr (show i < b+1 by omega))
  omega

lemma lists_all {v r : ℕ} (h : r ≤ 3) (hv : 5 ≤ v)
    (hr : ∀ d, 3 ≤ d → d ≤ r+2 → {i : ℕ | a i = d}.Infinite) :
    ∀ᶠ n in atTop, r ≤ c n v ∧
      (c n v ≤ r → ∀ i, i+1 < n → a (i+1) = v → 3 ≤ a i ∧ a i ≤ r+2) := by
  have hh : ∀ᶠ n in atTop, ∀ d ∈ Icc 3 (r+2), v ≤ c n d :=
    (eventually_all_finset _).2 fun d hd =>
      high hc (hr d (mem_Icc.mp hd).1 (mem_Icc.mp hd).2) v
  filter_upwards [hh] with n hn
  exact lists_count hc h hv fun d h1 h2 => (hn d (mem_Icc.mpr ⟨h1,h2⟩)).trans (Nat.le_succ _)

end Counts

lemma sum_mul_prime {b q : ℕ} (hp : Nat.Prime q) (hb : Nat.Coprime b q) (f : ℕ → ℕ) :
    ∑ d ∈ (b*q).divisors, f d = ∑ d ∈ b.divisors, (f d + f (d*q)) := by
  rw [hb.divisors_mul, sum_map]
  change ∑ x ∈ (b.divisors ×ˢ q.divisors).attach, (fun y : ℕ × ℕ => f (y.1*y.2)) x.val = _
  rw [sum_attach _ (fun y : ℕ × ℕ => f (y.1*y.2)), sum_product]
  simp [Nat.Prime.divisors hp, hp.ne_one.symm]

lemma sum_prime_pair {p q : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q) (hne : p ≠ q)
    (f : ℕ → ℕ) :
    ∑ d ∈ (p*q).divisors, f d = f 1 + f q + (f p + f (p*q)) := by
  rw [sum_mul_prime hq (hp.coprime_iff_not_dvd.mpr fun h => hne
    ((Nat.dvd_prime hq).mp h |>.resolve_left hp.ne_one))]
  simp [Nat.Prime.divisors hp, hp.ne_one.symm]

lemma beyond_indices (n : ℕ) :
    ∀ᶠ v in atTop, ∀ i, a i = v → n ≤ i := by
  filter_upwards [eventually_gt_atTop ((range n).sup a)] with v h i e
  by_contra! hi
  have := le_sup (f := a) (mem_range.mpr hi)
  omega

section Counts
variable {c : ℕ → ℕ → ℕ} (hc : ∀ n v, c n v = ((List.range n).map a).count v)
include hc

lemma all_out {v : ℕ} (hv : 0 < v) (hi : {i : ℕ | a i = v}.Infinite)
    (hs : ∀ d ∈ v.divisors.erase v, {i : ℕ | a i = d}.Finite) :
    ∀ᶠ y in atTop, ∃ i, a i = v ∧ a (i+1) = y := by
  have hall : ∀ᶠ n in atTop, ∀ d ∈ v.divisors.erase v, ∀ i ≥ n, a i ≠ d := by
    refine (eventually_all_finset _).2 fun d hd => ?_
    obtain ⟨b,hb⟩ := (hs d hd).bddAbove
    filter_upwards [eventually_gt_atTop b] with n hn i hi' he
    exact (not_lt.mpr (hb he)) (hn.trans_le hi')
  obtain ⟨n,hn,hn'⟩ := (hall.and (eventually_gt_atTop 0)).exists
  let t := ∑ d ∈ v.divisors.erase v, c n d
  filter_upwards [eventually_ge_atTop (c n v + t + 1)] with y hy
  obtain ⟨k,hk⟩ := (high hc hi (y-t)).exists
  obtain ⟨i,_,e,he⟩ := visit hc (show y-t-1 < c k v by omega)
  have hnle : n ≤ i := by
    by_contra! h
    have := after_visit hc e h
    omega
  refine ⟨i,e,?_⟩
  have ht : ∑ d ∈ v.divisors.erase v, c (i+1) d = t := by
    exact sum_congr rfl fun d hd => count_cap hc (hn d hd) (by omega)
  rw [outcome hc e,
    ← add_sum_erase _ _ (Nat.mem_divisors.mpr ⟨dvd_refl v,hv.ne'⟩), ht, add_visit hc, if_pos e]
  omega

lemma pair_out {p q i : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q) (hne : p ≠ q)
    (he : a i = p*q) :
    a (i+1) = 3 + c i p + c i q + c i (p*q) := by
  have hi := later_index (v := p*q) (by nlinarith [hp.two_le, hq.two_le]) he
  have hp2 := hp.two_le
  have hq2 := hq.two_le
  have hpq : p*q ≠ p := fun h => by nlinarith
  have hqp : p*q ≠ q := fun h => by nlinarith
  rw [outcome hc he, sum_prime_pair hp hq hne, ones hc (by omega), add_visit hc i q,
    add_visit hc i p, add_visit hc i (p*q), if_neg (fun h => hqp (he.symm.trans h)), if_neg (fun h => hpq (he.symm.trans h)), if_pos he]
  omega

lemma earlier_in_list {d i u v : ℕ} (hd : 3 ≤ d) (hu : d ≤ 5) (he : a i = d)
    (hy : a (i+1) = v) (hu' : 5 ≤ u) (hlt : u < v) :
    ∃ j < i, a j = d ∧ a (j+1) = u := by
  let b := if d = 4 then 4 else 3
  have hb : b ≤ 5 := by unfold b; split <;> omega
  have hv : b + c i d = v := (list_out hc hd hu he).symm.trans hy
  obtain ⟨j, hj, hj', e⟩ := visit hc (show u-b < c i d by omega)
  have he' : a (j+1) = b + c j d := list_out hc hd hu hj'
  exact ⟨j,hj,hj',by omega⟩

/-- Count source labels by the positions immediately following their visits. -/
lemma through {S P : Finset ℕ} {n : ℕ}
    (h : ∀ v ∈ P, ∃ i < n, a i = v ∧ a (i+1) ∈ S) :
    P.card ≤ ∑ d ∈ S, c (n+1) d := by
  let T (d : ℕ) := (range (n+1)).filter fun i => a i = d
  have hs : P ⊆ (S.biUnion T).image (fun j => a (j-1)) := by
    intro v hv
    obtain ⟨i,hi,he,hd⟩ := h v hv
    exact mem_image.mpr ⟨i+1,mem_biUnion.mpr ⟨a (i+1),hd,
      mem_filter.mpr ⟨mem_range.mpr (by omega),rfl⟩⟩,by simpa using he⟩
  exact ((card_le_card hs).trans card_image_le).trans
    (card_biUnion_le.trans (sum_le_sum fun d _ => (hits hc _ d).ge))

lemma sum_next_le (n : ℕ) (S : Finset ℕ) :
    ∑ d ∈ S, c (n+1) d ≤ ∑ d ∈ S, c n d + 1 := by
  simp_rw [add_visit hc, sum_add_distrib, sum_ite_eq]
  split <;> omega

end Counts

lemma ordered_product {p q r s : ℕ} (hp : Nat.Prime p) (hr : Nat.Prime r) (hs : Nat.Prime s)
    (hlt : p < q) (hlt' : r < s) (h : p*q = r*s) : p = r ∧ q = s := by
  have h1 := hp.dvd_mul.mp (show p ∣ r*s by rw [← h]; exact dvd_mul_right _ _)
  have h2 := hr.dvd_mul.mp (show r ∣ p*q by rw [h]; exact dvd_mul_right _ _)
  have he : p = r := by
    rcases h1 with h1|h1
    · exact (Nat.dvd_prime hr).mp h1 |>.resolve_left hp.ne_one
    rcases h2 with h2|h2
    · exact ((Nat.dvd_prime hp).mp h2 |>.resolve_left hr.ne_one).symm
    have ee := (Nat.dvd_prime hs).mp h1 |>.resolve_left hp.ne_one
    have eq := Nat.le_of_dvd (show 0 < q by omega) h2
    rw [ee] at h
    have := Nat.eq_of_mul_eq_mul_right hs.pos (by rw [mul_comm q]; exact h : q*s = r*s)
    omega
  subst r
  exact ⟨rfl, Nat.eq_of_mul_eq_mul_left hp.pos h⟩

lemma prime_pairs (P : Finset ℕ) (hp : ∀ p ∈ P, Nat.Prime p) :
    P.card * P.card ≤ P.card +
      2 * ((((P ×ˢ P).filter (fun x => x.1 < x.2)).image (fun x => x.1 * x.2)).card) := by
  let L := (P ×ˢ P).filter fun x => x.1 < x.2
  have hinj : Set.InjOn (fun (x : ℕ × ℕ) => x.1 * x.2) L := by
    intro x hx y hy he
    obtain ⟨hx,hx'⟩ := mem_filter.mp hx
    obtain ⟨hy,hy'⟩ := mem_filter.mp hy
    obtain ⟨a1,a2⟩ := ordered_product (hp _ (mem_product.mp hx).1) (hp _ (mem_product.mp hy).1)
      (hp _ (mem_product.mp hy).2) hx' hy' he
    exact Prod.ext a1 a2
  rw [card_image_of_injOn hinj]
  have sub : P ×ˢ P ⊆ P.image (fun p => (p,p)) ∪ L ∪ L.image Prod.swap := by
    rintro ⟨p,q⟩ h
    obtain ⟨hp',hq⟩ := mem_product.mp h
    rcases lt_trichotomy p q with he|he|he
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨h,he⟩))
    · subst q
      exact mem_union_left _ (mem_union_left _ (mem_image.mpr ⟨p,hp',rfl⟩))
    · exact mem_union_right _ (mem_image.mpr ⟨(q,p),mem_filter.mpr
        ⟨mem_product.mpr ⟨hq,hp'⟩,he⟩,rfl⟩)
  have hh := (card_le_card sub).trans (card_union_le _ _)
  rw [card_product] at hh
  have h1 := card_union_le (P.image (fun p => (p,p))) L
  have h2 : (P.image (fun p => (p,p))).card ≤ P.card := card_image_le
  have h3 : (L.image Prod.swap).card ≤ L.card := card_image_le
  change _ ≤ P.card + 2 * L.card
  omega

lemma discard_small (b y : ℕ) :
    y.primeCounting ≤ #((y.primesLE).filter (fun p => b ≤ p)) + b := by
  rw [← Nat.primesLE_card_eq_primeCounting]
  have h : y.primesLE ⊆ (y.primesLE.filter fun p => b ≤ p) ∪ range b := by
    intro p hp
    exact mem_union.mpr ((le_or_gt b p).imp (fun h => mem_filter.mpr ⟨hp,h⟩) mem_range.mpr)
  simpa only [card_range] using (card_le_card h).trans (card_union_le _ _)

section Counts
variable {c : ℕ → ℕ → ℕ} (hc : ∀ n v, c n v = ((List.range n).map a).count v)
include hc

/-- Distinct successors fill a subset of the interval up to the divisor
count. Every sufficiently large prime in that interval is a gap. -/
lemma missing_primes {b v n : ℕ} (h : 2 < v)
    (hp : ∀ i, a i = v → Nat.Prime (a (i+1)) → a (i+1) < b) :
    let T := ∑ d ∈ v.divisors, c n d
    T.primeCounting + c n v ≤ T + b := by
  intro T
  let S := (range n).filter (fun i => a i = v)
  let L := S.image (fun i => a (i+1))
  let P := T.primesLE.filter fun p => b ≤ p
  have hc' : L.card = c n v := by
    unfold L
    rw [hits hc, card_image_of_injOn]
    intro i hi j hj he
    have e := (mem_filter.mp hi).2
    have f := (mem_filter.mp hj).2
    rcases lt_trichotomy i j with ht|ht|ht
    · exact False.elim ((out_strict hc (by have := later_index h e; omega) ht
        (e.trans f.symm)).ne he)
    · exact ht
    · exact False.elim ((out_strict hc (by have := later_index h f; omega) ht
        (f.trans e.symm)).ne he.symm)
  have hdis : Disjoint P L := by
    rw [disjoint_left]
    intro x hx hx'
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx'
    obtain ⟨h1,h2⟩ := mem_filter.mp hx
    exact (hp i (mem_filter.mp hi).2 (Nat.mem_primesLE.mp h1).2).not_ge h2
  have hsub : P ∪ L ⊆ Icc 1 T := by
    intro x hx
    rcases mem_union.mp hx with hx|hx
    · obtain ⟨h1,h2⟩ := Nat.mem_primesLE.mp (mem_filter.mp hx).1
      exact mem_Icc.mpr ⟨h2.pos,h1⟩
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    obtain ⟨hi,e⟩ := mem_filter.mp hi
    have hin := mem_range.mp hi
    exact mem_Icc.mpr ⟨pos_a _,by
      rw [outcome hc e]
      exact sum_le_sum fun d _ => count_mono hc (by omega : i+1 ≤ n) d⟩
  have hcard := card_le_card hsub
  rw [card_union_of_disjoint hdis,hc',Nat.card_Icc] at hcard
  have he : T.primeCounting ≤ P.card+b := discard_small _ _
  omega

end Counts

section Growth

private theorem cheb_power {n c : ℕ} (hn : 0 < n)
    (budget : c*n+(n+1) ≤ 2^n) :
    c ≤ (2^n:ℕ).primeCounting := by
  have z : ((2^n:ℕ):ℝ) = 2^n := by norm_cast
  have lg : Real.log ((2^n:ℕ):ℝ) = (n:ℝ) * Real.log 2 := by rw [z,Real.log_pow]
  have pos : 0 < Real.log (2:ℝ) := Real.log_pos (by norm_num)
  have bd : Real.log (((2^n:ℕ):ℝ)+1) ≤ ((n:ℝ)+1) * Real.log 2 := by
    have H : ((2^n:ℕ):ℝ)+1 ≤ 2^(n+1) := by
      exact_mod_cast (show 2^n+1 ≤ (2:ℕ)^(n+1) by rw [pow_succ];have := Nat.one_le_two_pow (n:=n);omega)
    simpa only [Real.log_pow,Nat.cast_add,Nat.cast_one] using Real.log_le_log (by positivity) H
  have C : (c:ℝ) ≤ (((2^n:ℕ):ℝ)*Real.log 2 - Real.log (((2^n:ℕ):ℝ)+1)) /
      Real.log ((2^n:ℕ):ℝ) := by
    rw [lg]
    apply (le_div_iff₀ (by positivity)).mpr
    have B : (c:ℝ)*n+(n+1) ≤ ((2^n:ℕ):ℝ) := by exact_mod_cast budget
    linarith only [bd,mul_le_mul_of_nonneg_right B pos.le]
  exact_mod_cast C.trans (Chebyshev.pi_ge _)

lemma square_vs_power {t : ℕ} (ht : 4 ≤ t) : t*t ≤ 2^t := by
  induction t, ht using Nat.le_induction with
  | base => decide
  | succ k hk ih => rw [pow_succ]; nlinarith

lemma pi_scale {t s : ℕ} (ht : 5 ≤ t) (hs : 2*s+3 ≤ t) :
    2^(s*t) ≤ (2^((s+1)*t) : ℕ).primeCounting := by
  apply cheb_power (by positivity)
  have he : 2*((s+1)*t)+1 ≤ 2^t := by
    apply le_trans _ (square_vs_power (by omega : 4 ≤ t))
    nlinarith
  rw [add_mul,one_mul,pow_add]
  have h1 := Nat.one_le_two_pow (n:=s*t)
  have hh := Nat.mul_le_mul_right ((s+1)*t+1) h1
  have hh' := Nat.mul_le_mul_left (2^(s*t)) he
  rw [one_mul] at hh
  nlinarith only [hh,hh']

lemma scale_grow {t u v : ℕ} (ht : 8 ≤ t) (h : u < v) :
    256 * 2^(u*t) ≤ 2^(v*t) := by
  calc
    _ = 2^8 * 2^(u*t) := by rfl
    _ = 2^(8+u*t) := (pow_add _ _ _).symm
    _ ≤ _ := Nat.pow_le_pow_right (by decide : 0 < 2) (by nlinarith)

lemma reduce_count {t s n K : ℕ} (ht : 8 ≤ t) (hs : 2*s+5 ≤ t)
    (hK : K ≤ 2^t) (hs1 : 1 ≤ s) (h : n.primeCounting ≤ 2^(s*t) + K) :
    n < 2^((s+2)*t) := by
  by_contra! hge
  have hπ := (pi_scale (s:=s+1) (t:=t) (by omega) (by omega)).trans
    (Nat.monotone_primeCounting hge)
  have hh := scale_grow ht (show s < s+1 by omega)
  have hk := hK.trans (Nat.pow_le_pow_right (by decide : 0 < 2)
    (show t ≤ s*t by nlinarith))
  have := Nat.one_le_two_pow (n:=s*t)
  omega


end Growth

section Counts
variable {c : ℕ → ℕ → ℕ} (hc : ∀ n v, c n v = ((List.range n).map a).count v)
include hc

lemma at_most_three {v : ℕ} (hv : 0 < v) (hv' : v ≤ 2) (n : ℕ) : c n v ≤ 3 := by
  have h := count_mono hc (le_max_left n 5) v
  rcases (show v = 1 ∨ v = 2 by omega) with rfl|rfl
  · rw [ones hc (i:=max n 5) (by omega)] at h; omega
  · rw [twos hc (i:=max n 5) (by omega)] at h;omega


end Counts

end A124056Seven

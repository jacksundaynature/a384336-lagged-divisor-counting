import Landing.P7Port
import FactorCounting.Bridge

/-!
# Recurrence of seven in A124056

Port of the section "Recurrence of seven" of pull request
lefttosolve2/open-math-agents#281431 (@Valdemar1703) from A384336 to A124056;
see `Landing.P7Port` for the changes and the credits.

A product of primes can avoid an output of eleven at its first three
visits by delaying a fourth prime visit. Three distinct time intervals,
corresponding to two sizes of prime, force these delays to conflict.
-/
-- Credit: @Valdemar1703
open Finset Filter

namespace A124056Seven
section Counts

variable {c : ℕ → ℕ → ℕ} (hc : ∀ n v, c n v = ((List.range n).map a).count v)
include hc

lemma common_gaps {n v r y : ℕ} (hr : r ≤ 3) (hv : r+2 < v)
    (hy : y ≤ c n v) (lists : ∀ u, 3 ≤ u → u ≤ r+2 → y ≤ c n u) :
    y.primeCounting ≤ c n (r+3) + (∑ d ∈ v.divisors.erase v, c n d) + 7 := by
  let T := ∑ d ∈ v.divisors, c n d
  let S := (range (n-1)).filter (fun i => a i = v)
  let L := S.image (fun i => a (i+1))
  let P := y.primesLE.filter (fun p => 5 ≤ p)
  have h : 2 < v := by omega
  have hc' : L.card = c (n-1) v := by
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
  have et : T = c n v + ∑ d ∈ v.divisors.erase v, c n d :=
    (add_sum_erase _ _ (Nat.mem_divisors_self _ (by omega))).symm
  have small : P ∪ L ⊆ Ioc 0 T := by
    intro x hx
    rcases mem_union.mp hx with hx|hx
    · obtain ⟨hl,hp⟩ := Nat.mem_primesLE.mp (mem_filter.mp hx).1
      exact mem_Ioc.mpr ⟨hp.pos,by omega⟩
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    obtain ⟨hi,e⟩ := mem_filter.mp hi
    have hin := mem_range.mp hi
    refine mem_Ioc.mpr ⟨pos_a _,?_⟩
    rw [outcome hc e]
    exact sum_le_sum fun d _ => count_mono hc (by omega : i+1 ≤ n) d
  have overlap : #(P ∩ L) ≤ c (n+1) (r+3) := by
    rw [←sum_singleton (f:=c (n+1)) (r+3)]
    apply through hc
    intro p hp
    obtain ⟨hp,hp'⟩ := mem_inter.mp hp
    obtain ⟨hpp,h5⟩ := mem_filter.mp hp
    obtain ⟨hp1,hp2⟩ := Nat.mem_primesLE.mp hpp
    obtain ⟨i,hi,ei⟩ := mem_image.mp hp'
    obtain ⟨hi,e⟩ := mem_filter.mp hi
    have hin := mem_range.mp hi
    have hu : r < c n p := by
      by_contra! hle
      have hh := lists_count hc (v:=p) (n:=n) hr h5
        (fun u hl hu => (hp1.trans (lists u hl hu)).trans (Nat.le_succ _))
      have := (hh.2 hle i (by omega) ei).2
      omega
    obtain ⟨j,hj,ej,hj'⟩ := visit hc hu
    exact ⟨j,hj,ej,mem_singleton.mpr (by rw [prime_out hc hp2 (by omega) ej,hj',add_comm])⟩
  have hsmall := card_le_card small
  rw [Nat.card_Ioc] at hsmall
  have := card_union_add_card_inter P L
  have hp : y.primeCounting ≤ P.card + 5 := discard_small _ _
  have hx := count_mono hc (by omega : n ≤ n-1+1) v
  rw [add_visit hc] at hx overlap
  split at hx <;> split at overlap <;> omega

lemma fixed_upper {s n t : ℕ} (ht : 10000 ≤ t) (hs : 1 ≤ s) (hs' : s ≤ 2000)
    (hx : c n 3 ≤ 2^(s*t)) :
    ∀ v, 1 ≤ v → v ≤ 11 → c n v ≤ 2^((s+44)*t) := by
  suffices hh : ∀ r ≤ 11, ∀ v, 1 ≤ v → v ≤ r → c n v ≤ 2^((s+4*r)*t) from hh 11 le_rfl
  intro r
  induction r with
  | zero => intros;omega
  | succ r ih =>
    intro hr v hv hv'
    let Y := 2^((s+4*r)*t)
    have hxy : c n 3 ≤ Y := hx.trans
      (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (by omega)))
    have hd : (∑ d ∈ v.divisors.erase v, c n d) ≤ 11*Y := by
      have sub : v.divisors.erase v ⊆ Ioc 0 r := by
        intro d hd
        obtain ⟨ene,hd⟩ := mem_erase.mp hd
        have := Nat.le_of_dvd hv (Nat.dvd_of_mem_divisors hd)
        exact mem_Ioc.mpr ⟨Nat.pos_of_mem_divisors hd,by omega⟩
      have := card_le_card sub
      rw [Nat.card_Ioc] at this
      calc
        _ ≤ ∑ _d ∈ v.divisors.erase v, Y := by
          exact sum_le_sum fun d he => ih (by omega) d (mem_Ioc.mp (sub he)).1 (mem_Ioc.mp (sub he)).2
        _ ≤ _ := by rw [sum_const,smul_eq_mul]; exact Nat.mul_le_mul_right _ (by omega)
    by_cases h : v ≤ 2
    · have h' := at_most_three hc hv h n
      have := Nat.lt_two_pow_self (n:=(s+4*(r+1))*t)
      nlinarith
    have hg := common_gaps hc (r:=0) (by decide) (by omega : 0+2 < v)
      (n:=n) le_rfl (by intros;omega)
    have hy : 256 * Y ≤ 2^((s+4*r+1)*t) := scale_grow (by omega) (by omega)
    have hu := reduce_count (by omega : 8 ≤ t) (by omega : 2*(s+4*r+1)+5 ≤ t)
      (Nat.zero_le (2^t)) (by omega) (n:=c n v)
      (by change (c n v).primeCounting ≤ c n 3 + _ + 7 at hg
          have : 0 < Y := by unfold Y; positivity
          omega)
    exact hu.le.trans (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (by omega)))

/-- Charge primes that hit the next visit rank to its output, and the
others to a bounded output at the product by a fixed prime. -/
lemma two_charges {n r y b p : ℕ} (hb : 5 ≤ b) (hp : 0 < p) (S : Finset ℕ)
    (he : ∀ q ≥ b, q ≤ y → Nat.Prime q → c n q ≤ r →
      ∃ i < n, a i = p*q ∧ a (i+1) ∈ S) :
    y.primeCounting ≤ c n (r+3) + (∑ d ∈ S, c n d) + b+2 := by
  let P := y.primesLE.filter fun q => b ≤ q
  let Q := P.filter (fun q => c n q ≤ r)
  have cq : Q.card ≤ ∑ d ∈ S, c (n+1) d := by
    have eq : #(Q.image (fun q => p*q)) = Q.card :=
      card_image_of_injOn (fun _ _ _ _ e => Nat.eq_of_mul_eq_mul_left hp e)
    rw [←eq]
    apply through hc
    intro x hx
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hx
    obtain ⟨hq,hc⟩ := mem_filter.mp hq
    obtain ⟨hq,hb⟩ := mem_filter.mp hq
    exact he q hb (Nat.mem_primesLE.mp hq).1 (Nat.mem_primesLE.mp hq).2 hc
  have cr : #(P \ Q) ≤ c (n+1) (r+3) := by
    rw [←sum_singleton (f:=c (n+1)) (r+3)]
    apply through hc
    intro q hq
    obtain ⟨hq,he⟩ := mem_sdiff.mp hq
    obtain ⟨i,hi,ei,hi'⟩ := visit hc (lt_of_not_ge
      (show ¬c n q ≤ r from fun h => he (mem_filter.mpr ⟨hq,h⟩)))
    obtain ⟨hq,hb'⟩ := mem_filter.mp hq
    exact ⟨i,hi,ei,mem_singleton.mpr (by rw [prime_out hc (Nat.mem_primesLE.mp hq).2
      (by omega) ei,hi',add_comm])⟩
  have := card_sdiff_add_card_eq_card (show Q ⊆ P from filter_subset _ _)
  have : y.primeCounting ≤ P.card+b := discard_small _ _
  have := sum_next_le hc n S
  rw [add_visit hc] at cr
  split at cr <;> omega

lemma finish_in {r v n : ℕ} (hl : 1 ≤ r) (hu : r ≤ 3) (hv : 5 ≤ v)
    (hr : ∀ d, 3 ≤ d → d ≤ r+2 → v ≤ c n d) :
    ∃ i < n, a i = v ∧ r ≤ c i v + 1 ∧ ∀ u, 5 ≤ u → u < v → r ≤ c i u := by
  have ex (d : ℕ) (hd : d ∈ Icc 3 (r+2)) : ∃ j, j+1 < n ∧ a j = d ∧ a (j+1) = v := by
    obtain ⟨h1,h2⟩ := mem_Icc.mp hd
    exact list_hit hc h1 (by omega) hv ((hr d h1 h2).trans (Nat.le_succ _))
  choose! f hf using ex
  have hn : (Icc 3 (r+2)).Nonempty := ⟨3,mem_Icc.mpr ⟨le_rfl,by omega⟩⟩
  obtain ⟨b,hb,hb'⟩ := exists_max_image _ f hn
  let i := f b + 1
  have he : a i = v := (hf b hb).2.2
  have hs : ∀ d ∈ Icc 3 (r+2), ∃ j, j+1 ≤ i ∧ a j = d ∧ a (j+1) = v :=
    fun d hd => ⟨f d, Nat.succ_le_succ (hb' d hd),(hf d hd).2⟩
  have hc' := sources hc (n := i+1) (r:=r) (v:=v) (by
    intro d hd
    obtain ⟨j,hj,hj'⟩ := hs d hd
    exact ⟨j, Nat.lt_succ_iff.mpr hj,hj'⟩)
  rw [add_visit hc, if_pos he] at hc'
  refine ⟨i,(hf b hb).1,he,hc'.1,?_⟩
  intro u hu' huv
  apply (sources hc (n := i) (v := u) (r := r) ?_).1
  intro d hd
  obtain ⟨h1,h2⟩ := mem_Icc.mp hd
  obtain ⟨j,hj,e,e'⟩ := hs d hd
  obtain ⟨k,hk,hk'⟩ := earlier_in_list hc h1 (by omega) e e' hu' huv
  exact ⟨k,by omega,hk'⟩

lemma fixed_charge {p q n r s : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q)
    (hq5 : 5 ≤ q) (hl : p < q) (hs : (r = 1 ∧ 3 ≤ s ∧ s ≤ 4) ∨ (r = 2 ∧ s = 4))
    (hf : ∀ i, a i = p*q → c i p = s ∧ a (i+1) ≠ 7)
    (hr : ∀ d, 3 ≤ d → d ≤ r+2 → p*q ≤ c n d) (hu : c n q ≤ r) :
    ∃ i < n, a i = p*q ∧
      (r = 1 ∧ a (i+1) = 8 ∨ r = 2 ∧ (a (i+1) = 10 ∨ a (i+1) = 11)) := by
  have hlt : q < p*q := by have := hp.two_le; nlinarith
  obtain ⟨i,hi,ei,hsu,hh⟩ := finish_in hc (by omega) (by omega) (by omega : 5 ≤ p*q) hr
  have hq' := hh q hq5 hlt
  have hq'' := count_mono hc hi.le q
  have eq (j : ℕ) (hj : a j = p*q) := pair_out hc hp hq hl.ne hj
  have := eq i ei
  have := hf i ei
  by_cases h : c i (p*q) < r
  · exact ⟨i,hi,ei,by omega⟩
  have hr0 : 0 < c n (p*q) := by have := after_visit hc ei hi; omega
  obtain ⟨j,hj,ej,hj'⟩ := visit hc hr0
  have he := eq j ej
  have hf' := hf j ej
  have hqj := count_mono hc hj.le q
  by_cases h8 : r = 1 ∧ a (j+1) = 8
  · exact ⟨j,hj,ej,Or.inl h8⟩
  obtain ⟨k,hk,ek,hk'⟩ := visit hc (show r < c n (p*q) by have := after_visit hc ei hi;omega)
  have hjk : j ≤ k := by
    by_contra! hkj
    have := after_visit hc ek hkj
    omega
  have := count_mono hc hjk q
  have := count_mono hc hk.le q
  have := eq k ek
  have := hf k ek
  exact ⟨k,hk,ek,by omega⟩

lemma charge_bound {r n t u v : ℕ} (ht : 10000 ≤ t) (hu : 1 ≤ u) (hu' : u ≤ 2000)
    (hv : (r = 1 ∧ v = 8) ∨ (r = 2 ∧ (v = 10 ∨ v = 11)))
    (hs : ∀ d, 3 ≤ d → d ≤ r+2 → 2^((u+10)*t) ≤ c n d)
    (hy : c n (r+3) < 2^(u*t)) : c n v < 2^((u+4)*t) := by
  by_contra! h
  have ht' := common_gaps hc (by omega : r ≤ 3) (by omega : r+2 < v) h
    (fun d hd he => le_trans
      (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (by omega : u+4 ≤ u+10)))
      (hs d hd he))
  have hs' : ∑ d ∈ v.divisors.erase v, c n d ≤ c n (r+3)+6 := by
    have := at_most_three hc (v:=1) (by decide) (by decide) n
    have := at_most_three hc (v:=2) (by decide) le_rfl n
    rcases hv with ⟨rfl,rfl⟩|⟨rfl,rfl|rfl⟩
    · rw [show (8:ℕ).divisors.erase 8 = {1,2,4} by decide]
      simp;omega
    · rw [show (10:ℕ).divisors.erase 10 = {1,2,5} by decide]
      simp;omega
    · rw [show (11:ℕ).divisors.erase 11 = {1} by decide]
      simp;omega
  have hpi : 2^((u+3)*t) ≤ (2^((u+4)*t):ℕ).primeCounting :=
    pi_scale (s:=u+3) (by omega) (by omega)
  have := scale_grow (by omega : 8 ≤ t) (show u < u+3 by omega)
  omega

lemma no_lag {r s p : ℕ} (hp : Nat.Prime p)
    (h7 : {i : ℕ | a i = 7}.Finite) (hst : ∀ᶠ n in atTop, c n p = s)
    (hrs : (r = 1 ∧ 3 ≤ s ∧ s ≤ 4) ∨ (r = 2 ∧ s = 4)) :
    ∀ᶠ t : ℕ in atTop, ∀ u, 1 ≤ u → u ≤ 2000 → ∀ n,
      (∀ d, 3 ≤ d → d ≤ r+2 → 2^((u+10)*t) ≤ c n d) → 2^(u*t) ≤ c n (r+3) := by
  obtain ⟨B,hB⟩ := h7.bddAbove
  obtain ⟨K,hK⟩ := eventually_atTop.1 hst
  obtain ⟨L,hL⟩ := eventually_atTop.1 (beyond_indices (B+K))
  let b := L+p+5
  filter_upwards [eventually_ge_atTop b,eventually_ge_atTop 10000] with t hb ht
  intro u hu hu' n hreach
  by_contra! hbad
  let y := 2^((u+8)*t)
  have hq (q : ℕ) (hq : b ≤ q) (hqy : q ≤ y) (hprime : Nat.Prime q) (hcnt : c n q ≤ r) :
      ∃ i < n, a i = p*q ∧
        (r = 1 ∧ a (i+1) = 8 ∨ r = 2 ∧ (a (i+1) = 10 ∨ a (i+1) = 11)) := by
    have hqq : q ≤ p*q := Nat.le_mul_of_pos_left _ hp.pos
    have pq : p*q ≤ 2^((u+10)*t) := by
      have := Nat.lt_two_pow_self (n:=t)
      have hp' : p ≤ 2^t := by unfold b at hb;omega
      refine le_trans (Nat.mul_le_mul hp' hqy) ?_
      unfold y
      rw [←pow_add]
      exact Nat.pow_le_pow_right (by decide) (by nlinarith)
    apply fixed_charge hc hp hprime (by unfold b at hq;omega) (by unfold b at hq;omega) hrs
      _ (fun d hd he => pq.trans (hreach d hd he)) hcnt
    intro i ei
    have := hL _ (by unfold b at hq;omega : L ≤ p*q) i ei
    exact ⟨hK i (by omega),fun e => by have := hB (show i+1 ∈ {j : ℕ | a j = 7} from e);omega⟩
  have hpi : 2^((u+7)*t) ≤ y.primeCounting := pi_scale (s:=u+7) (by omega) (by omega)
  have h1 := scale_grow (by omega : 8 ≤ t) (show u+4 < u+7 by omega)
  have h2 := scale_grow (by omega : 8 ≤ t) (show u < u+4 by omega)
  have h3 := Nat.lt_two_pow_self (n:=u*t)
  have h4 : b ≤ u*t := hb.trans (Nat.le_mul_of_pos_left _ hu)
  have hb' : 5 ≤ b := by unfold b;omega
  rcases (show r = 1 ∨ r = 2 by omega) with rfl|rfl
  · have hh := two_charges hc (n:=n) (r:=1) (y:=y) hb' hp.pos {8} (by
      intro q hq' hqy hprime hcnt
      obtain ⟨i,hi,ei,he⟩ := hq q hq' hqy hprime hcnt
      exact ⟨i,hi,ei,mem_singleton.mpr (by omega)⟩)
    rw [sum_singleton] at hh
    have := charge_bound hc ht hu hu' (v:=8) (by decide) hreach hbad
    omega
  · have hh := two_charges hc (n:=n) (r:=2) (y:=y) hb' hp.pos {10,11} (by
      intro q hq' hqy hprime hcnt
      obtain ⟨i,hi,ei,he⟩ := hq q hq' hqy hprime hcnt
      exact ⟨i,hi,ei,by simp;omega⟩)
    rw [sum_insert (by decide),sum_singleton] at hh
    have := charge_bound hc ht hu hu' (v:=10) (by decide) hreach hbad
    have := charge_bound hc ht hu hu' (v:=11) (by decide) hreach hbad
    omega

lemma fourth_fast (h35 : ∀ d, 3 ≤ d → d ≤ 5 → {i : ℕ | a i = d}.Infinite)
    (h7 : {i : ℕ | a i = 7}.Finite) :
    ∀ᶠ t : ℕ in atTop, ∀ u, 1 ≤ u → u ≤ 2000 → ∀ n,
      2^((u+10)*t) ≤ c n 3 → 2^(u*t) ≤ c n 4 := by
  obtain ⟨B,hB⟩ := eventually_atTop.1 (prime_cap hc (r:=4) h7)
  obtain ⟨p,hp,hpr⟩ := Nat.exists_infinite_primes (B+5)
  have he : ∃ s, (∀ᶠ n in atTop, c n p = s) ∧ 3 ≤ s ∧ s ≤ 4 := by
    have hu := hB p (by omega) hpr
    by_cases h : ∃ n, 4 ≤ c n p
    · obtain ⟨n,hn⟩ := h
      exact ⟨4,eventually_atTop.2 ⟨n,fun j hj => le_antisymm (hu _)
        (hn.trans (count_mono hc hj p))⟩,by decide,le_rfl⟩
    refine ⟨3,?_,le_rfl,by decide⟩
    filter_upwards [lists_all hc le_rfl (by omega : 5 ≤ p) h35] with n hn
    have := hn.1
    have : ¬4 ≤ c n p := fun hh => h ⟨n,hh⟩
    omega
  obtain ⟨s,hst,hs⟩ := he
  filter_upwards [no_lag hc hpr h7 hst (r:=1) (Or.inl ⟨rfl,hs⟩)] with t ht u hu hu' n hn
  exact ht _ hu hu' n (by intro d hl h;rw [show d = 3 by omega];exact hn)

lemma clock_exact {v : ℕ} (h : {i : ℕ | a i = v}.Infinite) (r : ℕ) :
    ∃ n, c n v = r := by
  obtain ⟨i,hi⟩ := (high hc h (r+1)).exists
  obtain ⟨j,_,_,hj⟩ := visit hc (show r < c i v by omega)
  exact ⟨j,hj⟩

lemma prime_supply {p y n : ℕ} (hp : Nat.Prime p) (h : 2 < p)
    (hy : 5 ≤ y) (hu : y ≤ c n p) :
    ∃ i, i+1 < n ∧ a i = p ∧ a (i+1) = y := by
  obtain ⟨i,hi,e,ei⟩ := visit hc (show y-3 < c n p by omega)
  have hin : i+1 < n := by
    by_contra! h'
    have he : n = i+1 := by omega
    rw [he,add_visit hc, if_pos e] at hu
    omega
  exact ⟨i,hin,e,by rw [prime_out hc hp h e,ei];omega⟩

lemma from_three {v n : ℕ} (hv : 5 ≤ v)
    (h : ∀ d, 3 ≤ d → d ≤ 5 → v ≤ c n d) :
    ({3,4,5} : Finset ℕ) ⊆ ((range n).filter (fun i => a i = v)).image (fun i => a (i-1)) := by
  intro d hd
  simp at hd
  obtain ⟨i,hi,e,f⟩ := list_hit hc (by omega : 3 ≤ d) (by omega) hv
    ((h d (by omega) (by omega)).trans (Nat.le_succ _))
  exact mem_image.mpr ⟨i+1,mem_filter.mpr ⟨mem_range.mpr hi,f⟩,by simpa using e⟩

lemma four_count {v n : ℕ} (hv : 5 ≤ v) (h : ∀ d, 3 ≤ d → d ≤ 5 → v ≤ c n d)
    (he : v ≤ c n 11) :
    4 ≤ c n v ∧ (c n v ≤ 4 → ∀ i, i+1 < n → a (i+1) = v →
      a i = 3 ∨ a i = 4 ∨ a i = 5 ∨ a i = 11) := by
  let S := ((range n).filter (fun i => a i = v)).image (fun i => a (i-1))
  have hs : S.card ≤ c n v := by rw [hits hc]; exact card_image_le
  obtain ⟨i,hi,e,f⟩ := prime_supply hc (by decide : Nat.Prime 11) (by decide) hv he
  have he' : 11 ∈ S := mem_image.mpr ⟨i+1,mem_filter.mpr ⟨mem_range.mpr hi,f⟩,by simpa using e⟩
  have sub : ({11,3,4,5}:Finset ℕ) ⊆ S := insert_subset he' (from_three hc hv h)
  have hc' : #({11,3,4,5}:Finset ℕ) = 4 := by decide
  refine ⟨by have := card_le_card sub;omega,?_⟩
  intro hl j hj ej
  have eq := eq_of_subset_of_card_le sub (by omega)
  have : a j ∈ S := mem_image.mpr ⟨j+1,mem_filter.mpr ⟨mem_range.mpr hj,ej⟩,rfl⟩
  rw [←eq] at this
  simp at this
  tauto

lemma stopped {v b : ℕ} (h : 0 < v) (hp : ∀ i, a i = v → Nat.Prime (a (i+1)) → a (i+1) < b)
    (hs : ∀ d ∈ v.divisors.erase v, {i : ℕ | a i = d}.Finite) :
    {i : ℕ | a i = v}.Finite := by
  by_contra hi
  obtain ⟨B,hB⟩ := eventually_atTop.1 (all_out hc h hi hs)
  obtain ⟨p,hp',hpr⟩ := Nat.exists_infinite_primes (B+b)
  obtain ⟨i,ei,he⟩ := hB p (by omega)
  exact (hp i ei (he.symm ▸ hpr)).not_ge (by omega)

lemma first_two_stop {v : ℕ} (h : 0 < v) (hv : v ≤ 2) : {i : ℕ | a i = v}.Finite := by
  by_contra hi
  obtain ⟨n,hn⟩ := (high hc hi 4).exists
  have := at_most_three hc h hv n
  omega

omit hc in
lemma after_last {v : ℕ} (hf : {i : ℕ | a i = v}.Finite) :
    ∀ᶠ u in atTop, ∀ i, a i = u → a (i+1) ≠ v := by
  obtain ⟨B,hB⟩ := hf.bddAbove
  filter_upwards [beyond_indices B] with u hu i ei he
  have := hB (show i+1 ∈ {j : ℕ | a j = v} from he)
  have := hu i ei
  omega

lemma cap_three_block (h35 : ∀ d, 3 ≤ d → d ≤ 5 → {i : ℕ | a i = d}.Infinite)
    (cap : ∀ᶠ p in atTop, Nat.Prime p → ∀ n, c n p ≤ 3) :
    ∃ B, 5 ≤ B ∧ (∀ p ≥ B, Nat.Prime p → ∀ n, c n p ≤ 3) ∧
      (∀ n, (c n 10).primeCounting ≤ c n 5 + B+6) ∧
      ∀ v ≥ B, ∀ i, a i = v → a (i+1) ≠ 11 := by
  obtain ⟨b,hb⟩ := eventually_atTop.1 cap
  have hforb (v : ℕ) (hv : 5 < v) (i : ℕ) (ei : a i = v)
      (hp : Nat.Prime (a (i+1))) : a (i+1) < b+5 := by
    by_contra! h
    obtain ⟨n,hn,hi⟩ := ((lists_all hc le_rfl (by omega : 5 ≤ a (i+1)) h35).and
      (eventually_gt_atTop (i+1))).exists
    have := (hn.2 (hb _ (by omega) hp n) i hi rfl).2
    omega
  have h11 := stopped hc (by decide : 0 < 11) (hforb 11 (by decide)) (by
    rw [show (11:ℕ).divisors.erase 11 = {1} by decide]
    intro d hd
    rw [mem_singleton] at hd
    exact first_two_stop hc (by omega) (by omega))
  obtain ⟨k,hk⟩ := eventually_atTop.1 (after_last h11)
  refine ⟨b+k+5,by omega,fun p hp => hb p (by omega),?_,fun v hv => hk v (by omega)⟩
  intro n
  have h := missing_primes hc (n:=n) (by decide : 2 < 10) (hforb 10 (by decide))
  have hg : ∑ d ∈ (10:ℕ).divisors, c n d = c n 1 + c n 2 + c n 5 + c n 10 := by
    rw [show (10:ℕ).divisors = {1,2,5,10} by decide]
    simp;omega
  dsimp only at h
  rw [hg] at h
  have := at_most_three hc (v:=1) (by decide) (by decide) n
  have := at_most_three hc (v:=2) (by decide) (by decide) n
  have := Nat.monotone_primeCounting (show c n 10 ≤ c n 1 + c n 2 + c n 5 + c n 10 by omega)
  omega

lemma cap_four_block (h35 : ∀ d, 3 ≤ d → d ≤ 5 → {i : ℕ | a i = d}.Infinite)
    (h7 : {i : ℕ | a i = 7}.Finite) (h11 : {i : ℕ | a i = 11}.Infinite) :
    ∀ᶠ v in atTop, ∀ i, a i = v → a (i+1) ≠ 13 ∧ a (i+1) ≠ 14 := by
  obtain ⟨b,hb⟩ := eventually_atTop.1 (prime_cap hc (r:=4) h7)
  have hforb (v : ℕ) (hv : 11 < v) (i : ℕ) (ei : a i = v)
      (hp : Nat.Prime (a (i+1))) : a (i+1) < b+5 := by
    by_contra! h
    have ha : ∀ᶠ n in atTop, ∀ d ∈ Icc 3 5, a (i+1) ≤ c n d :=
      (eventually_all_finset _).2 (fun d hd => high hc
        (h35 d (mem_Icc.mp hd).1 (mem_Icc.mp hd).2) _)
    obtain ⟨n,hn,hn',hi⟩ := (ha.and ((high hc h11 (a (i+1))).and
      (eventually_gt_atTop (i+1)))).exists
    have := (four_count hc (by omega : 5 ≤ a (i+1))
      (fun d hl hu => hn d (mem_Icc.mpr ⟨hl,hu⟩)) hn').2 (hb _ (by omega) hp n) i hi rfl
    omega
  have h13 := stopped hc (by decide : 0 < 13) (hforb 13 (by decide)) (by
    rw [show (13:ℕ).divisors.erase 13 = {1} by decide]
    intro d hd
    rw [mem_singleton] at hd
    exact first_two_stop hc (by omega) (by omega))
  have h14 := stopped hc (by decide : 0 < 14) (hforb 14 (by decide)) (by
    rw [show (14:ℕ).divisors.erase 14 = {1,2,7} by decide]
    intro d hd
    simp at hd
    by_cases h : d = 7
    · rwa [h]
    · exact first_two_stop hc (by omega) (by omega))
  filter_upwards [after_last h13,after_last h14] with v hv hv' i e
  exact ⟨hv i e,hv' i e⟩

lemma available_products {s t n B : ℕ} (ht : 10000 ≤ t) (hs : 1 ≤ s) (hs' : s ≤ 2000)
    (hx : c n 3 ≤ 2^(s*t)) (cap : ∀ p ≥ B, Nat.Prime p → ∀ i, c i p ≤ 4) :
    ∃ S : Finset ℕ, S.card ≤ 2^((s+45)*t) ∧
      ∀ p ≥ B, ∀ q > p, Nat.Prime p → Nat.Prime q → 0 < c n (p*q) → p*q ∈ S := by
  let S := ((range n).filter (fun i => a (i+1) ∈ Icc 1 11)).image a
  refine ⟨S,?_,?_⟩
  · have hh : S.card ≤ ∑ v ∈ Icc 1 11, c (n+1) v := by
      apply through hc
      intro v hv
      obtain ⟨i,hi,e⟩ := mem_image.mp hv
      exact ⟨i,mem_range.mp (mem_filter.mp hi).1,e,(mem_filter.mp hi).2⟩
    have hu : ∑ v ∈ Icc 1 11, c n v ≤ 11 * 2^((s+44)*t) := by
      calc
        _ ≤ ∑ _v ∈ Icc 1 11, 2^((s+44)*t) :=
          sum_le_sum fun v hv => fixed_upper hc ht hs hs' hx v (mem_Icc.mp hv).1 (mem_Icc.mp hv).2
        _ = _ := by rw [sum_const,Nat.card_Icc,smul_eq_mul]
    have := scale_grow (by omega : 8 ≤ t) (show s+44 < s+45 by omega)
    have := Nat.one_le_two_pow (n:=(s+44)*t)
    have := sum_next_le hc n (Icc 1 11)
    omega
  · intro p hpb q hl hp hq he
    obtain ⟨i,hi,ei,hi'⟩ := visit hc he
    have hh := pair_out hc hp hq hl.ne ei
    have := cap p hpb hp i
    have := cap q (by omega) hq i
    exact mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_range.mpr hi,mem_Icc.mpr ⟨by omega,by omega⟩⟩,ei⟩

lemma force_ten {p q n m : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q)
    (h5 : 5 ≤ p) (hl : p < q) (h35 : ∀ d, 3 ≤ d → d ≤ 5 → {i : ℕ | a i = d}.Infinite)
    (hn : ∀ d, 3 ≤ d → d ≤ 4 → q ≤ c n d) (hm : q ≤ c m 5)
    (h0 : c n (p*q) = 0)
    (hcap : ∀ j, c j p ≤ 3) (hcap' : ∀ j, c j q ≤ 3)
    (hbad : ∀ i, a i = p*q → a (i+1) ≠ 7 ∧ a (i+1) ≠ 11) :
    ∃ i < m, a i = p*q ∧ a (i+1) = 10 := by
  have hpq : 5 ≤ p*q := h5.trans (Nat.le_mul_of_pos_right _ hq.pos)
  obtain ⟨N,hN⟩ := (lists_all hc le_rfl hpq h35).exists
  obtain ⟨i,hi,ei,hi'⟩ := visit hc (show 2 < c N (p*q) from hN.1)
  obtain ⟨j,hj,ej,hj'⟩ := visit hc (show 0 < c i (p*q) by omega)
  have hnj : n ≤ j := by by_contra! h; exact nvis hc h0 h ej
  have hpe (v : ℕ) (hv : 5 ≤ v) (hv' : v ≤ q) : 2 ≤ c j v :=
    (lists_count hc (r:=2) (n:=n) (by decide) hv (fun d hd hu =>
      le_trans (hv'.trans (hn d hd hu)) (Nat.le_succ _))).1.trans (count_mono hc hnj v)
  have hpp := hpe p h5 hl.le
  have hqq := hpe q (by omega) le_rfl
  have := pair_out hc hp hq hl.ne ej
  have := pair_out hc hp hq hl.ne ei
  have := hbad j ej
  have := hbad i ei
  have := count_mono hc hj.le p
  have := count_mono hc hj.le q
  have := hcap i
  have := hcap' i
  refine ⟨i,?_,ei,by omega⟩
  by_contra! hmi
  have hall (v : ℕ) (hv : 5 ≤ v) (hv' : v ≤ q) : 3 ≤ c i v := by
    refine (lists_count hc (n:=i) le_rfl hv (fun d hd hu => ?_)).1
    by_cases h5 : d = 5
    · subst d
      have := count_mono hc hmi 5;omega
    exact (hv'.trans ((hn d hd (by omega)).trans
      (count_mono hc (hnj.trans hj.le) d))).trans (Nat.le_succ _)
  have hp3 := hall p h5 hl.le
  have hq3 := hall q (by omega) le_rfl
  omega

lemma force_eleven {p q n m : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q)
    (h5 : 5 ≤ p) (hl : p < q) (h35 : ∀ d, 3 ≤ d → d ≤ 5 → {i : ℕ | a i = d}.Infinite)
    (h11 : {i : ℕ | a i = 11}.Infinite)
    (hn : ∀ d, 3 ≤ d → d ≤ 5 → q ≤ c n d) (hm : q ≤ c m 11)
    (h0 : c n (p*q) = 0)
    (hcap : ∀ j, c j p ≤ 4) (hcap' : ∀ j, c j q ≤ 4)
    (hbad : ∀ i, a i = p*q → a (i+1) ≠ 13 ∧ a (i+1) ≠ 14) :
    ∃ i < m, a i = p*q ∧ a (i+1) = 11 := by
  have hpq : 5 ≤ p*q := h5.trans (Nat.le_mul_of_pos_right _ hq.pos)
  have he : ∀ᶠ n in atTop, ∀ d ∈ Icc 3 5, p*q ≤ c n d :=
    (eventually_all_finset _).2 (fun d hd => high hc
      (h35 d (mem_Icc.mp hd).1 (mem_Icc.mp hd).2) _)
  obtain ⟨N,hN,hN'⟩ := (he.and (high hc h11 (p*q))).exists
  obtain ⟨i,hi,ei,hi'⟩ := visit hc (show 3 < c N (p*q) from
    (four_count hc hpq (fun d h1 h2 => hN d (mem_Icc.mpr ⟨h1,h2⟩)) hN').1)
  obtain ⟨j,hj,ej,hj'⟩ := visit hc (show 2 < c i (p*q) by omega)
  have hnj : n ≤ j := by by_contra! h; exact nvis hc h0 h ej
  have hpe (v : ℕ) (hv : 5 ≤ v) (hv' : v ≤ q) : 3 ≤ c j v :=
    (lists_count hc (n:=n) le_rfl hv (fun d hd hu =>
      le_trans (hv'.trans (hn d hd hu)) (Nat.le_succ _))).1.trans (count_mono hc hnj v)
  have hpp := hpe p h5 hl.le
  have hqq := hpe q (by omega) le_rfl
  have := pair_out hc hp hq hl.ne ej
  have := pair_out hc hp hq hl.ne ei
  have := hbad i ei
  have := count_mono hc hj.le p
  have := count_mono hc hj.le q
  have := hcap i
  have := hcap' i
  refine ⟨j,?_,ej,by omega⟩
  by_contra! hmj
  have := (four_count hc (by omega : 5 ≤ q)
    (n:=j) (fun d hd hu => (hn d hd hu).trans (count_mono hc hnj _))
      (hm.trans (count_mono hc hmj _))).1
  omega

end Counts

lemma prime_pool {t k B : ℕ} (ht : 10000 ≤ t) (hk : k ≤ 2000)
    (hb : B ≤ 2^(k*t)) :
    ∃ P : Finset ℕ, 2 * 2^(k*t) ≤ P.card ∧
      ∀ p ∈ P, B ≤ p ∧ p ≤ 2^((k+2)*t) ∧ Nat.Prime p := by
  let y := (2:ℕ)^((k+2)*t)
  refine ⟨y.primesLE.filter (fun p => B ≤ p),?_,?_⟩
  · have := discard_small B y
    have hh : 2^((k+1)*t) ≤ y.primeCounting := pi_scale (s:=k+1) (by omega) (by omega)
    have := scale_grow (by omega : 8 ≤ t) (show k < k+1 by omega)
    omega
  · intro p hp
    obtain ⟨h,h'⟩ := mem_filter.mp hp
    exact ⟨h',Nat.mem_primesLE.mp h⟩

lemma fresh_product {P A : Finset ℕ} {t k s : ℕ} (ht : 10000 ≤ t)
    (hk : 1 ≤ k) (hs : s < k+k) (hp : ∀ p ∈ P, Nat.Prime p)
    (hP : 2^(k*t) ≤ P.card) (hA : A.card ≤ 2^(s*t)) :
    ∃ p ∈ P, ∃ q ∈ P, p < q ∧ p*q ∉ A := by
  by_contra! h
  have sub : (((P ×ˢ P).filter (fun x => x.1 < x.2)).image (fun x => x.1 * x.2)) ⊆ A := by
    intro x hx
    obtain ⟨⟨p,q⟩,hpq,rfl⟩ := mem_image.mp hx
    obtain ⟨hpq,hl⟩ := mem_filter.mp hpq
    exact h p (mem_product.mp hpq).1 q (mem_product.mp hpq).2 hl
  have he := prime_pairs P hp
  have hu := card_le_card sub
  have h1 := scale_grow (by omega : 8 ≤ t) hs
  rw [add_mul,pow_add] at h1
  have hx := Nat.lt_two_pow_self (n:=k*t)
  have := Nat.le_mul_of_pos_left t hk
  have h2 := Nat.mul_le_mul hP hP
  have h3 := Nat.mul_le_mul_left P.card (show 2 ≤ P.card by omega)
  omega

lemma fresh_cross {P Q A : Finset ℕ} {t k l s : ℕ} (ht : 10000 ≤ t) (hs : s < k+l)
    (hp : ∀ p ∈ P, Nat.Prime p) (hq : ∀ q ∈ Q, Nat.Prime q)
    (hlt : ∀ p ∈ P, ∀ q ∈ Q, p < q) (hP : 2^(k*t) ≤ P.card)
    (hQ : 2^(l*t) ≤ Q.card) (hA : A.card ≤ 2^(s*t)) :
    ∃ p ∈ P, ∃ q ∈ Q, p*q ∉ A := by
  by_contra! h
  have hle : #(P ×ˢ Q) ≤ A.card := by
    apply card_le_card_of_injOn (fun x : ℕ × ℕ => x.1*x.2)
    · intro x hx
      exact h x.1 (mem_product.mp hx).1 x.2 (mem_product.mp hx).2
    · rintro ⟨p,q⟩ h1 ⟨r,u⟩ h2 he
      obtain ⟨h1,h1'⟩ := mem_product.mp h1
      obtain ⟨h2,h2'⟩ := mem_product.mp h2
      have hh := ordered_product (hp p h1) (hp r h2) (hq u h2')
        (hlt p h1 q h1') (hlt r h2 u h2') he
      exact Prod.ext hh.1 hh.2
  rw [card_product] at hle
  have hh := scale_grow (by omega : 8 ≤ t) hs
  rw [add_mul,pow_add] at hh
  have := Nat.mul_le_mul hP hQ
  have := Nat.one_le_two_pow (n:=s*t)
  omega

section Counts
variable {c : ℕ → ℕ → ℕ} (hc : ∀ n v, c n v = ((List.range n).map a).count v)
include hc

lemma single_cost (n v : ℕ) :
    ∃ S : Finset ℕ, S.card ≤ c n v+1 ∧ ∀ i < n, a (i+1) = v → a i ∈ S := by
  let S := ((range n).filter (fun i => a (i+1) = v)).image a
  refine ⟨S,?_,fun i hi ei => mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_range.mpr hi,ei⟩,rfl⟩⟩
  have h : S.card ≤ c (n+1) v := by
    rw [←sum_singleton (f:=c (n+1)) v]
    apply through hc
    intro x hx
    obtain ⟨i,hi,ei⟩ := mem_image.mp hx
    exact ⟨i,mem_range.mp (mem_filter.mp hi).1,ei,mem_singleton.mpr (mem_filter.mp hi).2⟩
  rw [add_visit hc] at h
  split at h <;> omega

lemma many_forced {t n m B v : ℕ} (ht : 10000 ≤ t) (hb : B ≤ t)
    (hx : c n 3 = 2^(600*t)) (cap : ∀ p ≥ B, Nat.Prime p → ∀ i, c i p ≤ 4)
    (h : ∀ p ≥ B, ∀ q > p, q ≤ 2^(400*t) → Nat.Prime p → Nat.Prime q →
      c n (p*q) = 0 → ∃ i < m, a i = p*q ∧ a (i+1) = v) :
    2^(650*t) ≤ c m v := by
  by_contra! hsmall
  obtain ⟨P,hP,hp⟩ := prime_pool ht (by decide : 398 ≤ 2000)
    (by have := Nat.lt_two_pow_self (n:=398*t);omega : B ≤ 2^(398*t))
  obtain ⟨A,hA,hA'⟩ := available_products hc ht (by decide : 1 ≤ 600)
    (by decide) hx.le cap
  obtain ⟨S,hS,hS'⟩ := single_cost hc m v
  have hc' : #(A ∪ S) ≤ 2^(651*t) := by
    have := scale_grow (by omega : 8 ≤ t) (by decide : 645 < 650)
    have := scale_grow (by omega : 8 ≤ t) (by decide : 650 < 651)
    change A.card ≤ 2^(645*t) at hA
    have := card_union_le A S
    omega
  obtain ⟨p,h1,q,h2,hl,hno⟩ := fresh_product ht (by decide : 1 ≤ 398) (by decide : 651 < 398+398)
    (fun p h => (hp p h).2.2) (show 2^(398*t) ≤ P.card by omega) hc'
  obtain ⟨hpb,_,hpp⟩ := hp p h1
  obtain ⟨_,hql,hqp⟩ := hp q h2
  have hn : c n (p*q) = 0 := by
    by_contra! hn
    exact hno (mem_union_left _ (hA' p hpb q hl hpp hqp (Nat.pos_of_ne_zero hn)))
  obtain ⟨i,hi,ei,he⟩ := h p hpb q hl hql hpp hqp hn
  exact hno (mem_union_right _ (ei ▸ hS' i hi he))

lemma fourth_prime (h35 : ∀ d, 3 ≤ d → d ≤ 5 → {i : ℕ | a i = d}.Infinite)
    (h7 : {i : ℕ | a i = 7}.Finite) :
    ∃ p, Nat.Prime p ∧ (∀ᶠ n in atTop, c n p = 4) := by
  by_contra h
  have cap : ∀ᶠ p in atTop, Nat.Prime p → ∀ n, c n p ≤ 3 := by
    filter_upwards [prime_cap hc (r:=4) h7] with p hp hpr n
    by_contra! h4
    have hh : ∀ᶠ m in atTop, c m p = 4 :=
      eventually_atTop.2 ⟨n,fun m hn => le_antisymm (hp hpr _) ((show 4 ≤ c n p from h4).trans (count_mono hc hn _))⟩
    exact h ⟨p,hpr,hh⟩
  obtain ⟨B,hB,hcap,h10,h11⟩ := cap_three_block hc h35 cap
  obtain ⟨K,hK⟩ := eventually_atTop.1 (after_last h7)
  let b := B+K
  obtain ⟨t,ht,ht'⟩ := ((fourth_fast hc h35 h7).and (eventually_ge_atTop (b+10000))).exists
  obtain ⟨n,hn⟩ := clock_exact hc (h35 3 le_rfl (by decide)) (2^(600*t))
  obtain ⟨m,hm⟩ := clock_exact hc (h35 5 (by decide) le_rfl) (2^(400*t))
  have hl : 2^(590*t) ≤ c n 4 := ht 590 (by decide) (by decide) n hn.ge
  have hcnt : 2^(650*t) ≤ c m 10 := by
    apply many_forced hc (by omega) (by omega : b ≤ t) hn
      (fun p hp hpr i => (hcap p (by unfold b at hp;omega) hpr i).trans (by decide))
    intro p hpb q hpq hql hp hq he
    unfold b at hpb
    refine force_ten hc hp hq (by omega) hpq h35 ?_ (hql.trans hm.ge) he
      (hcap p (by omega) hp) (hcap q (by omega) hq) ?_
    · intro d hd hu
      interval_cases d
      · exact hql.trans ((Nat.pow_le_pow_right (by decide) (by omega : 400*t ≤ 600*t)).trans hn.ge)
      · exact hql.trans ((Nat.pow_le_pow_right (by decide) (by omega : 400*t ≤ 590*t)).trans hl)
    · intro i ei
      have := Nat.le_mul_of_pos_right p hq.pos
      exact ⟨hK _ (by omega) i ei,h11 _ (by omega) i ei⟩
  have hb' : B+6 ≤ 2^t := by unfold b at ht';have := Nat.lt_two_pow_self (n:=t);omega
  have hr := reduce_count (by omega : 8 ≤ t) (by omega : 2*400+5 ≤ t)
    hb' (by decide) (n:=c m 10) (by rw [←hm,←add_assoc];exact h10 m)
  have := scale_grow (by omega : 8 ≤ t) (by decide : 402 < 650)
  change c m 10 < 2^(402*t) at hr
  omega

lemma three_fast (h35 : ∀ d, 3 ≤ d → d ≤ 5 → {i : ℕ | a i = d}.Infinite)
    (h7 : {i : ℕ | a i = 7}.Finite) :
    ∀ᶠ t : ℕ in atTop, ∀ u, 1 ≤ u → u ≤ 1900 → ∀ n,
      2^((u+20)*t) ≤ c n 3 → ∀ d, 3 ≤ d → d ≤ 5 → 2^(u*t) ≤ c n d := by
  obtain ⟨p,hp,hst⟩ := fourth_prime hc h35 h7
  filter_upwards [fourth_fast hc h35 h7,no_lag hc hp h7 hst (r:=2)
    (Or.inr ⟨rfl,rfl⟩)] with t h4 h5 u hu hu' n hn
  have hc' : 2^((u+10)*t) ≤ c n 3 :=
    (Nat.pow_le_pow_right (by decide)
      (Nat.mul_le_mul_right _ (by omega : u+10 ≤ u+20))).trans hn
  have h4' : 2^((u+10)*t) ≤ c n 4 := h4 (u+10) (by omega) (by omega) n hn
  intro d hd hu''
  interval_cases d
  · exact (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (by omega : u ≤ u+10))).trans hc'
  · exact (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (by omega : u ≤ u+10))).trans h4'
  · exact h5 u hu (by omega) n (by intro d hl hu;interval_cases d <;> assumption)

lemma fourth_between {n m p q : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q)
    (hl : p < q) (h0 : c n (p*q) = 0) (h3 : 3 ≤ c m (p*q))
    (h1 : 3 ≤ c n p) (h2 : 3 ≤ c n q)
    (hp4 : c m p ≤ 4) (hq4 : c m q ≤ 4)
    (h11 : ∀ i, a i = p*q → a (i+1) ≠ 11) :
    c n p < c m p ∨ c n q < c m q := by
  by_contra! h
  have h1' : n ≤ m := by by_contra! h; have := count_mono hc h.le (p*q);omega
  have := count_mono hc h1' p
  have := count_mono hc h1' q
  let r := 8 - (c n p + c n q)
  have hr : r < c m (p*q) := by unfold r;omega
  obtain ⟨i,hi,ei,hi'⟩ := visit hc hr
  have hni : n ≤ i := by by_contra! h;exact nvis hc h0 h ei
  have := count_mono hc hni p
  have := count_mono hc hni q
  have := count_mono hc hi.le p
  have := count_mono hc hi.le q
  have := pair_out hc hp hq hl.ne ei
  have := h11 i ei
  unfold r at hi'
  omega

lemma prime_interval {t s B n m : ℕ} (ht : 10000 ≤ t)
    (hs : 700 ≤ s) (hs' : s ≤ 1100)
    (fast : ∀ u, 1 ≤ u → u ≤ 1900 → ∀ n,
      2^((u+20)*t) ≤ c n 3 → ∀ d, 3 ≤ d → d ≤ 5 → 2^(u*t) ≤ c n d)
    (hb : 5 ≤ B) (cap : ∀ p ≥ B, Nat.Prime p → ∀ i, c i p ≤ 4)
    (h11 : ∀ v ≥ B, ∀ i, a i = v → a (i+1) ≠ 11)
    (hn : c n 3 = 2^(s*t)) (hm : c m 3 = 2^((s+200)*t)) :
    ∃ S : Finset ℕ, S.card ≤ 2^((s+45)*t) ∧
      ∀ p ≥ B, ∀ q > p, Nat.Prime p → Nat.Prime q →
        q ≤ 2^(600*t) → p*q ≤ 2^((s+180)*t) → p*q ∉ S →
        (c n p < 4 ∧ 4 ≤ c m p) ∨ (c n q < 4 ∧ 4 ≤ c m q) := by
  obtain ⟨S,hS,he⟩ := available_products hc ht (by omega) (by omega) hn.le cap
  refine ⟨S,hS,?_⟩
  intro p hpb q hl hp hq hu hu' hno
  have hn' := fast 600 (by decide) (by decide) n
    ((Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (by omega))).trans hn.ge)
  have hm' := fast (s+180) (by omega) (by omega) m hm.ge
  have h3 (v : ℕ) (vl : 5 ≤ v) (vu : v ≤ q) : 3 ≤ c n v :=
    (lists_count hc (n:=n) le_rfl vl
      (fun d hd he => ((vu.trans hu).trans (hn' _ hd he)).trans (Nat.le_succ _))).1
  have hv := hpb.trans (Nat.le_mul_of_pos_right _ hq.pos)
  have hp3 : 3 ≤ c m (p*q) :=
    (lists_count hc (n:=m) le_rfl (hb.trans hv)
      (fun d hd he => (hu'.trans (hm' _ hd he)).trans (Nat.le_succ _))).1
  have h0 : c n (p*q) = 0 := Nat.eq_zero_of_not_pos
    (fun h => hno (he p hpb q hl hp hq h))
  have h1 := h3 p (by omega) hl.le
  have h2 := h3 q (by omega) le_rfl
  have h4 := cap p hpb hp m
  have h4' := cap q (by omega) hq m
  have := fourth_between hc hp hq hl h0 hp3 h1 h2 h4 h4' (h11 _ hv)
  omega

end Counts

lemma large_class {P : Finset ℕ} {t k s : ℕ} (ht : 10000 ≤ t)
    (hk : 1 ≤ k) (hs : s < k+k) (hp : ∀ p ∈ P, Nat.Prime p)
    (hP : 2*2^(k*t) ≤ P.card) {A : Finset ℕ} (hA : A.card ≤ 2^(s*t))
    (W : ℕ → Prop) [DecidablePred W]
    (he : ∀ p ∈ P, ∀ q ∈ P, p < q → p*q ∉ A → W p ∨ W q) :
    2^(k*t) ≤ #(P.filter W) := by
  by_contra! hsmall
  have := card_filter_add_card_filter_not W (s:=P)
  obtain ⟨p,hp',q,hq',hl,hno⟩ := fresh_product ht hk hs
    (fun p h => hp p (mem_filter.mp h).1)
    (show 2^(k*t) ≤ #(P.filter fun p => ¬W p) by omega) hA
  exact (he p (mem_filter.mp hp').1 q (mem_filter.mp hq').1 hl hno).elim
    (mem_filter.mp hp').2 (mem_filter.mp hq').2

lemma multiply_scale {x y t s r u : ℕ} (hx : x ≤ 2^(s*t)) (hy : y ≤ 2^(r*t))
    (hs : s+r ≤ u) : x*y ≤ 2^(u*t) := by
  refine (Nat.mul_le_mul hx hy).trans ?_
  rw [←pow_add,←add_mul]
  exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ hs)

section Counts
variable {c : ℕ → ℕ → ℕ} (hc : ∀ n v, c n v = ((List.range n).map a).count v)
include hc

lemma eleven_unavoidable (h35 : ∀ d, 3 ≤ d → d ≤ 5 → {i : ℕ | a i = d}.Infinite)
    (h7 : {i : ℕ | a i = 7}.Finite) : {i : ℕ | a i = 11}.Infinite := by
  intro h11
  obtain ⟨b,hb⟩ := eventually_atTop.1 (prime_cap hc (r:=4) h7)
  obtain ⟨z,hz⟩ := eventually_atTop.1 (after_last h11)
  let B := b+z+5
  have B5 : 5 ≤ B := by unfold B;omega
  have cap (p : ℕ) (h : B ≤ p) := hb p (by unfold B at h;omega)
  have he (v : ℕ) (h : B ≤ v) := hz v (by unfold B at h;omega)
  obtain ⟨t,hf,ht'⟩ := ((three_fast hc h35 h7).and (eventually_ge_atTop (B+10000))).exists
  have ht : 10000 ≤ t := by omega
  have h3 := h35 3 le_rfl (by decide)
  obtain ⟨n0,h0⟩ := clock_exact hc h3 (2^(700*t))
  obtain ⟨n1,h1⟩ := clock_exact hc h3 (2^(900*t))
  obtain ⟨n2,h2⟩ := clock_exact hc h3 (2^(1100*t))
  obtain ⟨n3,h3⟩ := clock_exact hc h3 (2^(1300*t))
  obtain ⟨S,hS,H⟩ := prime_interval hc ht le_rfl (by decide) hf B5 cap he h0 h1
  obtain ⟨T,hT,G⟩ := prime_interval hc ht (by decide : 700 ≤ 900) (by decide) hf B5 cap he h1 h2
  obtain ⟨U,hU,F⟩ := prime_interval hc ht (by decide : 700 ≤ 1100) le_rfl hf B5 cap he h2 h3
  have hB : B ≤ 2^(398*t) := by have := Nat.lt_two_pow_self (n:=398*t);omega
  have hB' : 2^(400*t)+1 ≤ (2:ℕ)^(598*t) :=
    Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega)
  obtain ⟨P,hP,hp⟩ := prime_pool ht (by decide : 398 ≤ 2000) hB
  obtain ⟨Q,hQ,hq⟩ := prime_pool ht (by decide : 598 ≤ 2000) hB'
  have hu : 2^(400*t) ≤ (2:ℕ)^(600*t) := Nat.pow_le_pow_right (by decide) (by omega)
  have hb' : B ≤ 2^(400*t) := hB.trans (Nat.pow_le_pow_right (by decide) (by omega))
  have A : 2^(398*t) ≤ #(P.filter fun p => 4 ≤ c n1 p) := by
    refine large_class ht (by decide : 1 ≤ 398) (by decide : 700+45 < 398+398)
      (fun p h => (hp p h).2.2) hP hS _ ?_
    intro p h q k hl hn
    obtain ⟨pb,pu,pp⟩ := hp p h
    obtain ⟨_,qu,qp⟩ := hp q k
    exact (H p pb q hl pp qp (qu.trans hu)
      (multiply_scale pu qu (by decide)) hn).imp And.right And.right
  have D : 2^(598*t) ≤ #(Q.filter fun q => c n2 q < 4) := by
    refine large_class ht (by decide : 1 ≤ 598) (by decide : 1100+45 < 598+598)
      (fun p h => (hq p h).2.2) hQ hU _ ?_
    intro p h q k hl hn
    obtain ⟨pb,pu,pp⟩ := hq p h
    obtain ⟨_,qu,qp⟩ := hq q k
    exact (F p (by omega) q hl pp qp qu
      (multiply_scale pu qu (by decide)) hn).imp And.left And.left
  have cross (p : ℕ) (h : p ∈ P.filter (fun p => 4 ≤ c n1 p))
      (q : ℕ) (k : q ∈ Q.filter (fun q => c n2 q < 4)) : p < q :=
    lt_of_le_of_lt (hp p (mem_filter.mp h).1).2.1 (hq q (mem_filter.mp k).1).1
  obtain ⟨p,h,q,k,hn⟩ := fresh_cross ht (by decide : 900+45 < 398+598)
    (fun p h => (hp p (mem_filter.mp h).1).2.2)
    (fun q k => (hq q (mem_filter.mp k).1).2.2) cross A D hT
  have hl := cross p h q k
  obtain ⟨h,hc1⟩ := mem_filter.mp h
  obtain ⟨k,hc2⟩ := mem_filter.mp k
  obtain ⟨pb,pu,pp⟩ := hp p h
  obtain ⟨_,qu,qp⟩ := hq q k
  have := G p pb q hl pp qp qu (multiply_scale pu qu (by decide)) hn
  omega

theorem seven_recurs (h35 : ∀ d, 3 ≤ d → d ≤ 5 → {i : ℕ | a i = d}.Infinite) :
    {i : ℕ | a i = 7}.Infinite := by
  intro h7
  have h11 := eleven_unavoidable hc h35 h7
  obtain ⟨b,hb⟩ := eventually_atTop.1 (prime_cap hc (r:=4) h7)
  obtain ⟨z,hz⟩ := eventually_atTop.1 (cap_four_block hc h35 h7 h11)
  let B := b+z+5
  obtain ⟨t,hf,ht'⟩ := ((three_fast hc h35 h7).and (eventually_ge_atTop (B+10000))).exists
  obtain ⟨n,hn⟩ := clock_exact hc (h35 3 le_rfl (by decide)) (2^(600*t))
  obtain ⟨m,hm⟩ := clock_exact hc h11 (2^(400*t))
  have cap (p : ℕ) (h : B ≤ p) := hb p (by unfold B at h;omega)
  have hcnt : 2^(650*t) ≤ c m 11 := by
    apply many_forced hc (by omega) (by omega : B ≤ t) hn cap
    intro p hpb q hl hu hp hq he
    have := Nat.le_mul_of_pos_right p hq.pos
    have hs := hf 580 (by decide) (by decide) n hn.ge
    refine force_eleven hc hp hq (by unfold B at hpb;omega) hl h35 h11 ?_
      (hu.trans hm.ge) he (cap p hpb hp) (cap q (by omega) hq)
      (hz _ (by unfold B at hpb;omega))
    intro d hd hu'
    exact hu.trans ((Nat.pow_le_pow_right (by decide) (by omega : 400*t ≤ 580*t)).trans
      (hs d hd hu'))
  exact (Nat.pow_lt_pow_right (by decide : 1 < 2)
    (show 400*t < 650*t by omega)).not_ge (hcnt.trans hm.le)

end Counts
end A124056Seven

/-- 3, 4 and 5 occur infinitely often in A124056 (`FactorCounting.Parent`). -/
theorem A124056Seven.three_to_five :
    ∀ d, 3 ≤ d → d ≤ 5 → {i : ℕ | A124056Seven.a i = d}.Infinite := by
  intro d hl hu
  interval_cases d
  · exact Set.infinite_of_forall_exists_gt fun N => by
      obtain ⟨n, hn, h⟩ := FactorCounting.Parent.three_rec N
      exact ⟨n, h, hn⟩
  · exact FactorCounting.Parent.four_infinite
  · exact FactorCounting.Parent.five_infinite

/-- **7 occurs infinitely often in OEIS A124056**: the argument of @Valdemar1703
(pull request lefttosolve2/open-math-agents#281431, for A384336), transferred. -/
theorem FactorCounting.Parent.seven_infinite : {n : ℕ | FactorCounting.F n = 7}.Infinite :=
  A124056Seven.seven_recurs (c := fun n v => ((List.range n).map A124056Seven.a).count v)
    (fun _ _ => rfl) A124056Seven.three_to_five

/-- The same statement for the Left to Solve definition `OMA.S_mo_376929.F`. -/
theorem FactorCounting.Parent.seven_infinite_official :
    {n : ℕ | OMA.S_mo_376929.F n = 7}.Infinite := by
  rw [← FactorCounting.F_eq_official]
  exact FactorCounting.Parent.seven_infinite

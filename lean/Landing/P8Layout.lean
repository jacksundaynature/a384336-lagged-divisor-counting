import Landing.P8Fast

/-!
# 8, 11 and 13 are not all finite in A124056

Part of the Lean proof that 8 occurs infinitely often in A124056 (modules P8Fast, P8Layout, P8Emit,
P8Steady, P8Final): notes/09_seven_eight.md §§3–5 of the repository factor-counting-sequence and
Proposition C of `notes/20_eight_eleven_thirteen.md` here. It uses the lemmas of `Landing.P7Port`, which
are adapted from pull request lefttosolve2/open-math-agents#281431 by @Valdemar1703 (credits there).

This is Proposition C of note 20 of the repository a384336-lagged-divisor-counting (with the layout
of its Table 1), for A124056, as used in notes/09_seven_eight.md §4. If 8 occurs only finitely
often, every large prime has at most five visits, and by Lemmas 3 and 5 (`four_fast`,
`five_fast`) the counts of 4 and 5 are not much smaller than that of 3. If also 11 and 13 occur
only finitely often, a product `pq` of two new primes whose factors have no visit in a time
interval outputs 11 or 13 at one of its first three visits (`no_quiet_pair`). Ten intervals and
four sizes of primes then give a prime with six visits.

Exponents are integers in units of `t`, with the numbers of Table 1 multiplied by 100000.
The counting tools (`common_gaps`, `reduce_count`, `pi_scale`, `fresh_product`, `fresh_cross`, …)
come from `Landing.P7Port` and `Landing.P7Final`, the port of the A384336 proof of @Valdemar1703
(pull request lefttosolve2/open-math-agents#281431). `fixed_upper14`, `products13` and `no_quiet_pair` are
adapted from `fixed_upper`, `available_products` and `fourth_between` of that pull request.
-/
open Finset Filter

namespace A124056Seven

/-- Sizes of primes: `bS 1, …, bS 4`; `bS 0` is a lower end for the first class. -/
def bS (i : ℕ) : ℕ := [1000, 100000, 110000, 121000, 133100].getD i 0
/-- Times `xT 0 < … < xT 10` (the count of 3 is `2^(xT k * t)`). -/
def xT (k : ℕ) : ℕ :=
  [150000, 205000, 215000, 220500, 225000, 232000, 240000, 242500, 250000, 260000, 270000].getD k 0
/-- The pair of sizes used in the interval `k`. -/
def pI (k : ℕ) : ℕ := [1, 1, 2, 1, 2, 1, 3, 2, 3, 4].getD k 0
def pJ (k : ℕ) : ℕ := [1, 2, 2, 3, 3, 4, 3, 4, 4, 4].getD k 0

lemma layout_ok : ∀ k < 10, 1 ≤ pI k ∧ pI k ≤ pJ k ∧ pJ k ≤ 4 ∧
    xT k + 300 ≤ bS (pI k) + bS (pJ k) ∧ bS (pI k) + bS (pJ k) + 100 ≤ xT (k+1) := by decide

lemma sizes_ok : ∀ i < 5, 1 ≤ i → bS (i-1) + 200 ≤ bS i ∧ bS i + 100 ≤ xT 0 := by decide

lemma sizes_mono : ∀ i < 5, ∀ j < 5, i ≤ j → bS i ≤ bS j := by decide

lemma times_ok : ∀ k < 10, xT k < xT (k+1) ∧ 1000 ≤ xT k ∧ xT (k+1) ≤ 270000 := by decide

section Counts
variable {c : ℕ → ℕ → ℕ} (hc : ∀ n v, c n v = ((List.range n).map a).count v)
include hc

/-- `fixed_upper` of pull request #281431, for the values up to 14. -/
lemma fixed_upper14 {s n t : ℕ} (ht : 10000 ≤ t) (hs : 1 ≤ s) (hs' : 2*s+200 ≤ t)
    (hx : c n 3 ≤ 2^(s*t)) :
    ∀ v, 1 ≤ v → v ≤ 14 → c n v ≤ 2^((s+56)*t) := by
  suffices hh : ∀ r ≤ 14, ∀ v, 1 ≤ v → v ≤ r → c n v ≤ 2^((s+4*r)*t) from hh 14 le_rfl
  intro r
  induction r with
  | zero => intros;omega
  | succ r ih =>
    intro hr v hv hv'
    let Y := 2^((s+4*r)*t)
    have hxy : c n 3 ≤ Y := hx.trans
      (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (by omega)))
    have hd : (∑ d ∈ v.divisors.erase v, c n d) ≤ 14*Y := by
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

/-- The products of two large primes that have a visit before `n`: their first visits output
at most `3 + 5 + 5 = 13`. -/
lemma products13 (n B : ℕ) (cap : ∀ p ≥ B, Nat.Prime p → ∀ i, c i p ≤ 5) :
    ∃ S : Finset ℕ, S.card ≤ ∑ v ∈ Icc 1 13, c n v + 1 ∧
      ∀ p ≥ B, ∀ q > p, Nat.Prime p → Nat.Prime q → 0 < c n (p*q) → p*q ∈ S := by
  let S := ((range n).filter (fun i => a (i+1) ∈ Icc 1 13)).image a
  refine ⟨S,?_,?_⟩
  · have hh : S.card ≤ ∑ v ∈ Icc 1 13, c (n+1) v := by
      apply through hc
      intro v hv
      obtain ⟨i,hi,e⟩ := mem_image.mp hv
      exact ⟨i,mem_range.mp (mem_filter.mp hi).1,e,(mem_filter.mp hi).2⟩
    have := sum_next_le hc n (Icc 1 13)
    omega
  · intro p hpb q hl hp hq he
    obtain ⟨i,hi,ei,hi'⟩ := visit hc he
    have hh := pair_out hc hp hq hl.ne ei
    have := cap p hpb hp i
    have := cap q (by omega) hq i
    exact mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_range.mpr hi,mem_Icc.mpr ⟨by omega,by omega⟩⟩,ei⟩

lemma products_bound {n B t x : ℕ} (ht : 10000 ≤ t) (hx : 1 ≤ x) (hxt : 2*x+200 ≤ t)
    (hn : c n 3 = 2^(x*t)) (cap : ∀ p ≥ B, Nat.Prime p → ∀ i, c i p ≤ 5) :
    ∃ S : Finset ℕ, S.card ≤ 2^((x+61)*t) ∧
      ∀ p ≥ B, ∀ q > p, Nat.Prime p → Nat.Prime q → 0 < c n (p*q) → p*q ∈ S := by
  obtain ⟨S,hS,hS'⟩ := products13 hc n B cap
  refine ⟨S,?_,hS'⟩
  have hu : ∑ v ∈ Icc 1 13, c n v ≤ 13 * 2^((x+56)*t) := by
    calc
      _ ≤ ∑ _v ∈ Icc 1 13, 2^((x+56)*t) :=
        sum_le_sum fun v hv => fixed_upper14 hc ht hx hxt hn.le v (mem_Icc.mp hv).1
          (by have := (mem_Icc.mp hv).2; omega)
      _ = _ := by rw [sum_const,Nat.card_Icc,smul_eq_mul]
  have := scale_grow (by omega : 8 ≤ t) (show x+56 < x+61 by omega)
  have := Nat.one_le_two_pow (n:=(x+56)*t)
  omega

/-- Lemma 7′ of note 20: if neither `p` nor `q` has a visit in `[n, m)`, the first three visits
of `pq` in that interval output three consecutive values that contain 11 or 13. -/
lemma no_quiet_pair {n m p q : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q) (hl : p < q)
    (h0 : c n (p*q) = 0) (h3 : 3 ≤ c m (p*q)) (hp3 : 3 ≤ c n p) (hq3 : 3 ≤ c n q)
    (hp5 : c m p ≤ 5) (hq5 : c m q ≤ 5)
    (hbad : ∀ i, a i = p*q → a (i+1) ≠ 11 ∧ a (i+1) ≠ 13) :
    c n p < c m p ∨ c n q < c m q := by
  by_contra! h
  have h1' : n ≤ m := by by_contra! h'; have := count_mono hc h'.le (p*q); omega
  have := count_mono hc h1' p
  have := count_mono hc h1' q
  have hr : (if c n p + c n q ≤ 8 then 8 - (c n p + c n q) else 10 - (c n p + c n q))
      < c m (p*q) := by split <;> omega
  obtain ⟨i,hi,ei,hi'⟩ := visit hc hr
  have hni : n ≤ i := by by_contra! h'; exact nvis hc h0 h' ei
  have := count_mono hc hni p
  have := count_mono hc hni q
  have := count_mono hc hi.le p
  have := count_mono hc hi.le q
  have := pair_out hc hp hq hl.ne ei
  have := hbad i ei
  split at hi' <;> omega

/-- Visits in disjoint intervals add up. -/
lemma visits_in_intervals {p M : ℕ} (nn : ℕ → ℕ) (hmono : ∀ k < M, nn k ≤ nn (k+1))
    (K : Finset ℕ) (hK : ∀ k ∈ K, c (nn k) p < c (nn (k+1)) p) :
    ∀ m ≤ M, c (nn 0) p + #(K.filter (· < m)) ≤ c (nn m) p := by
  intro m
  induction m with
  | zero => intro _; simp
  | succ m ih =>
    intro hm
    have ih := ih (by omega)
    have hmo := count_mono hc (hmono m (by omega)) p
    by_cases hk : m ∈ K
    · have := hK m hk
      have e : K.filter (· < m+1) = insert m (K.filter (· < m)) := by
        ext x
        simp only [mem_filter, mem_insert]
        constructor
        · rintro ⟨h1,h2⟩
          by_cases hx : x = m
          · exact Or.inl hx
          · exact Or.inr ⟨h1,by omega⟩
        · rintro (rfl|⟨h1,h2⟩)
          · exact ⟨hk,by omega⟩
          · exact ⟨h1,by omega⟩
      rw [e, card_insert_of_notMem (by simp)]
      omega
    · have e : K.filter (· < m+1) = K.filter (· < m) := by
        ext x
        simp only [mem_filter]
        constructor
        · rintro ⟨h1,h2⟩
          exact ⟨h1, lt_of_le_of_ne (by omega) (fun h => hk (h ▸ h1))⟩
        · rintro ⟨h1,h2⟩
          exact ⟨h1,by omega⟩
      rw [e]
      omega

/-- At a time when the count of 3 is `2^(x t)`, 3, 4 and 5 have delivered every integer up to
`2^((x-20) t)` (if 8 is finite, by Lemmas 3 and 5). -/
lemma delivered {t x n v : ℕ} (ht : 10 ≤ t) (hx : 20 ≤ x) (hxt : 2*x+20 ≤ t)
    (hf : ∀ u n, 2*u+50 ≤ t → 2^((u+20)*t) ≤ c n 3 → 2^(u*t) ≤ c n 5)
    (hn : c n 3 = 2^(x*t)) (hv : 5 ≤ v) (hvx : v ≤ 2^((x-20)*t)) : 3 ≤ c n v := by
  refine (lists_count hc (r:=3) (n:=n) le_rfl hv (fun d h1 h2 => ?_)).1
  rcases (show d = 3 ∨ d = 4 ∨ d = 5 by omega) with rfl|rfl|rfl
  · have := Nat.pow_le_pow_right (show 0 < 2 by decide) (show (x-20)*t ≤ x*t by
      exact Nat.mul_le_mul_right _ (by omega))
    omega
  · have := four_fast hc (t:=t) (n:=n) (u:=x-20) ht (by omega)
      (by rw [hn]; exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (by omega)))
    omega
  · have := hf (x-20) n (by omega)
      (by rw [hn]; exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (by omega)))
    omega

omit hc in
/-- A class of primes `2^(lo t) < p ≤ 2^(hi t)` is large. -/
lemma class_card {t lo hi : ℕ} (ht : 10000 ≤ t) (hlo : lo + 200 ≤ hi) (hhi : 2*hi+3 ≤ t) :
    11 * 2^((hi-100)*t) ≤ #((2^(hi*t)).primesLE.filter (fun p => 2^(lo*t)+1 ≤ p)) := by
  have h := discard_small (2^(lo*t)+1) (2^(hi*t))
  have hpi := pi_scale (t:=t) (s:=hi-1) (by omega) (by omega)
  rw [show hi-1+1 = hi by omega] at hpi
  have := scale_grow (by omega : 8 ≤ t) (show hi-100 < hi-1 by omega)
  have := scale_grow (by omega : 8 ≤ t) (show lo < hi-1 by omega)
  have := Nat.one_le_two_pow (n:=lo*t)
  omega

/-- **Proposition C** of note 20 for A124056, with the layout of its Table 1:
8, 11 and 13 do not all occur only finitely often. -/
theorem layout_contra (h35 : ∀ d, 3 ≤ d → d ≤ 5 → {i : ℕ | a i = d}.Infinite)
    (h8 : {i : ℕ | a i = 8}.Finite) (h11 : {i : ℕ | a i = 11}.Finite)
    (h13 : {i : ℕ | a i = 13}.Finite) : False := by
  obtain ⟨B1,hB1⟩ := eventually_atTop.1 (prime_cap hc (r:=5) h8)
  obtain ⟨B2,hB2⟩ := eventually_atTop.1 (after_last h11)
  obtain ⟨B3,hB3⟩ := eventually_atTop.1 (after_last h13)
  obtain ⟨t,hf,ht⟩ := ((five_fast hc h8).and (eventually_ge_atTop (B1+B2+B3+1000000))).exists
  have cap : ∀ p ≥ B1, Nat.Prime p → ∀ i, c i p ≤ 5 := fun p hp hpr => hB1 p hp hpr
  -- the classes of primes
  let cls (i : ℕ) := (2^(bS i*t)).primesLE.filter (fun p => 2^(bS (i-1)*t)+1 ≤ p)
  have hBt : B1+B2+B3 ≤ 2^(bS 0*t) := by
    have := Nat.lt_two_pow_self (n:=t)
    have := Nat.pow_le_pow_right (show 0 < 2 by decide) (show t ≤ bS 0*t by
      exact Nat.le_mul_of_pos_left _ (by decide))
    omega
  have mem_cls {i p : ℕ} (hi : 1 ≤ i) (hi' : i < 5) (h : p ∈ cls i) :
      Nat.Prime p ∧ 2^(bS (i-1)*t)+1 ≤ p ∧ p ≤ 2^(bS i*t) ∧ B1+B2+B3 < p := by
    obtain ⟨h1,h2⟩ := mem_filter.mp h
    obtain ⟨h3,h4⟩ := Nat.mem_primesLE.mp h1
    have := Nat.pow_le_pow_right (show 0 < 2 by decide)
      (Nat.mul_le_mul_right t (sizes_mono 0 (by decide) (i-1) (by omega) (Nat.zero_le _)))
    exact ⟨h4,h2,h3,by omega⟩
  have card_cls {i : ℕ} (hi : 1 ≤ i) (hi' : i < 5) : 11 * 2^((bS i-100)*t) ≤ #(cls i) := by
    have := sizes_ok i hi' hi
    have := times_ok 0 (by decide)
    exact class_card (t:=t) (lo:=bS (i-1)) (hi:=bS i) (by omega) (by omega) (by omega)
  -- the times
  have h3 := h35 3 le_rfl (by decide)
  have hex : ∀ k, ∃ n, c n 3 = 2^(xT k*t) := fun k => clock_exact hc h3 _
  choose nn hnn using hex
  have hmono : ∀ k < 10, nn k ≤ nn (k+1) := by
    intro k hk
    by_contra! h
    have := count_mono hc h.le 3
    rw [hnn, hnn] at this
    have := Nat.pow_lt_pow_right (show 1 < 2 by decide)
      (Nat.mul_lt_mul_of_pos_right (times_ok k hk).1 (show 0 < t by omega))
    omega
  have hmono' : ∀ k ≤ 10, nn 0 ≤ nn k := by
    intro k hk
    induction k with
    | zero => exact le_rfl
    | succ k ih => exact (ih (by omega)).trans (hmono k (by omega))
  -- every prime of a class has at least three visits by time `xT 0`, at most five in all
  have three (i : ℕ) (hi : 1 ≤ i) (hi' : i < 5) (k : ℕ) (hk : k ≤ 10) (p : ℕ) (hp : p ∈ cls i) :
      3 ≤ c (nn k) p := by
    obtain ⟨hpr,hp1,hp2,hpB⟩ := mem_cls hi hi' hp
    have := sizes_ok i hi' hi
    have := times_ok 0 (by decide)
    refine le_trans ?_ (count_mono hc (hmono' k hk) p)
    refine delivered hc (by omega) (by omega) (by omega) (hf) (hnn 0) (by
      have := Nat.one_le_two_pow (n:=bS (i-1)*t)
      have : 4 ≤ 2^(bS (i-1)*t) := le_trans (by decide : 4 ≤ 2^2)
        (Nat.pow_le_pow_right (by decide) (by
          have := sizes_ok i hi' hi
          have : 1 ≤ bS (i-1) := by
            have := sizes_mono 0 (by decide) (i-1) (by omega) (Nat.zero_le _)
            have : bS 0 = 1000 := rfl
            omega
          nlinarith))
      omega) ?_
    exact hp2.trans (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (by omega)))
  -- the sets of primes of a class with no visit in the interval `k`
  let Nset (i k : ℕ) := (cls i).filter (fun p => c (nn k) p = c (nn (k+1)) p)
  have claim : ∀ k < 10, #(Nset (pI k) k) < 2^((bS (pI k)-100)*t) ∨
      #(Nset (pJ k) k) < 2^((bS (pJ k)-100)*t) := by
    intro k hk
    obtain ⟨hI1,hIJ,hJ4,hs1,hs2⟩ := layout_ok k hk
    obtain ⟨hx1,hx2,hx3⟩ := times_ok k hk
    by_contra! hbig
    obtain ⟨S,hS,hS'⟩ := products_bound hc (n:=nn k) (B:=B1) (t:=t) (x:=xT k) (by omega)
      (by omega) (by omega) (hnn k) cap
    -- a product of two quiet primes is impossible
    have quiet (p q : ℕ) (hp : p ∈ Nset (pI k) k) (hq : q ∈ Nset (pJ k) k) (hl : p < q)
        (hno : p*q ∉ S) : False := by
      obtain ⟨hp,hpe⟩ := mem_filter.mp hp
      obtain ⟨hq,hqe⟩ := mem_filter.mp hq
      obtain ⟨pp,p1,p2,pB⟩ := mem_cls hI1 (by omega) hp
      obtain ⟨qp,q1,q2,qB⟩ := mem_cls (by omega) (by omega) hq
      have h0 : c (nn k) (p*q) = 0 := Nat.eq_zero_of_not_pos
        (fun h => hno (hS' p (by omega) q hl pp qp h))
      have hpq : p*q ≤ 2^((xT (k+1)-20)*t) := by
        refine (Nat.mul_le_mul p2 q2).trans ?_
        rw [← pow_add, ← add_mul]
        exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (by omega))
      have hpq5 : 5 ≤ p*q := by have := pp.two_le; have := qp.two_le; nlinarith
      have h3' := delivered hc (n:=nn (k+1)) (by omega) (by omega) (by omega) hf (hnn (k+1))
        hpq5 hpq
      have hbad : ∀ i, a i = p*q → a (i+1) ≠ 11 ∧ a (i+1) ≠ 13 := by
        intro i ei
        have : B1+B2+B3 < p*q := lt_of_lt_of_le pB (Nat.le_mul_of_pos_right _ qp.pos)
        exact ⟨hB2 _ (by omega) i ei, hB3 _ (by omega) i ei⟩
      have := no_quiet_pair hc pp qp hl h0 h3' (three _ hI1 (by omega) k (by omega) p hp)
        (three _ (by omega) (by omega) k (by omega) q hq) (cap p (by omega) pp _)
        (cap q (by omega) qp _) hbad
      omega
    rcases hIJ.lt_or_eq with hlt|heq
    · obtain ⟨p,hp,q,hq,hno⟩ := fresh_cross (P:=Nset (pI k) k) (Q:=Nset (pJ k) k) (A:=S)
        (k:=bS (pI k)-100) (l:=bS (pJ k)-100) (s:=xT k+61) (by omega) (by
          have := sizes_ok (pI k) (by omega) hI1
          have := sizes_ok (pJ k) (by omega) (by omega)
          omega)
        (fun p h => (mem_cls hI1 (by omega) (mem_filter.mp h).1).1)
        (fun q h => (mem_cls (by omega) (by omega) (mem_filter.mp h).1).1)
        (by
          intro p hp q hq
          have h1 := (mem_cls hI1 (by omega) (mem_filter.mp hp).1).2.2.1
          have h2 := (mem_cls (by omega) (by omega) (mem_filter.mp hq).1).2.1
          have := Nat.pow_le_pow_right (show 0 < 2 by decide) (Nat.mul_le_mul_right t
            (sizes_mono (pI k) (by omega) (pJ k - 1) (by omega) (by omega)))
          omega)
        hbig.1 hbig.2 hS
      exact quiet p q hp hq (by
        have h1 := (mem_cls hI1 (by omega) (mem_filter.mp hp).1).2.2.1
        have h2 := (mem_cls (by omega) (by omega) (mem_filter.mp hq).1).2.1
        have := Nat.pow_le_pow_right (show 0 < 2 by decide) (Nat.mul_le_mul_right t
          (sizes_mono (pI k) (by omega) (pJ k - 1) (by omega) (by omega)))
        omega) hno
    · obtain ⟨p,hp,q,hq,hl,hno⟩ := fresh_product (P:=Nset (pI k) k) (A:=S)
        (k:=bS (pI k)-100) (s:=xT k+61) (by omega) (by
          have := sizes_ok (pI k) (by omega) hI1
          omega) (by
          have := sizes_ok (pI k) (by omega) hI1
          rw [← heq] at hs1
          omega)
        (fun p h => (mem_cls hI1 (by omega) (mem_filter.mp h).1).1) hbig.1 hS
      exact quiet p q hp (heq ▸ hq) hl hno
  -- each interval is charged to a size; some size is charged three times
  classical
  let f (k : ℕ) := if #(Nset (pI k) k) < 2^((bS (pI k)-100)*t) then pI k else pJ k
  have hmaps : ∀ k ∈ range 10, f k ∈ Icc 1 4 := by
    intro k hk
    obtain ⟨hI1,hIJ,hJ4,-,-⟩ := layout_ok k (mem_range.mp hk)
    simp only [f, mem_Icc]
    split <;> omega
  obtain ⟨i,hi,hK⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to hmaps
    (show #(Icc 1 4) * 2 < #(range 10) by decide)
  obtain ⟨hi1,hi4⟩ := mem_Icc.mp hi
  let K := (range 10).filter (fun k => f k = i)
  have hK' : 2 < #K := hK
  have small : ∀ k ∈ K, #(Nset i k) < 2^((bS i-100)*t) := by
    intro k hk
    obtain ⟨hk,hfk⟩ := mem_filter.mp hk
    have hc' := claim k (mem_range.mp hk)
    simp only [f] at hfk
    split at hfk
    · rename_i h; rw [← hfk]; exact h
    · rename_i h; rw [← hfk]; exact hc'.resolve_left h
  -- a prime of size `i` with a visit in each charged interval
  have hU : #(K.biUnion (Nset i)) < #(cls i) := by
    have h1 := card_biUnion_le (s:=K) (t:=Nset i)
    have h2 : ∑ k ∈ K, #(Nset i k) ≤ ∑ _k ∈ K, 2^((bS i-100)*t) :=
      sum_le_sum fun k hk => (small k hk).le
    rw [sum_const, smul_eq_mul] at h2
    have h3 : #K ≤ 10 := (card_filter_le _ _).trans (by simp)
    have h4 := card_cls hi1 (by omega : i < 5)
    have h5 := Nat.mul_le_mul_right (2^((bS i-100)*t)) h3
    have h6 := Nat.one_le_two_pow (n:=(bS i-100)*t)
    omega
  obtain ⟨p,hp,hpU⟩ := exists_mem_notMem_of_card_lt_card hU
  have hvis : ∀ k ∈ K, c (nn k) p < c (nn (k+1)) p := by
    intro k hk
    have hk10 := mem_range.mp (mem_filter.mp hk).1
    have hne : p ∉ Nset i k := fun h => hpU (mem_biUnion.mpr ⟨k,hk,h⟩)
    have := count_mono hc (hmono k hk10) p
    have : c (nn k) p ≠ c (nn (k+1)) p := fun h => hne (mem_filter.mpr ⟨hp,h⟩)
    omega
  have htot := visits_in_intervals hc nn hmono K hvis 10 le_rfl
  have hKf : K.filter (· < 10) = K := by
    ext k; simp only [mem_filter, K, mem_range]; constructor
    · rintro ⟨h,-⟩; exact h
    · rintro h; exact ⟨h,h.1⟩
  rw [hKf] at htot
  have h30 := three i hi1 (by omega) 0 (by omega) p hp
  have h5 := cap p (by have := (mem_cls hi1 (by omega) hp).2.2.2; omega)
    (mem_cls hi1 (by omega) hp).1 (nn 10)
  omega

end Counts
end A124056Seven

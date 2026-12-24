import Landing.P9Fast

/-!
# Lemma Z of notes/12_ten.md: if 10 occurs only finitely often, the count of 5 keeps up

Part of the Lean proof that 10 occurs infinitely often in A124056 (modules P10Fast to P10Final): notes/12_ten.md
of the repository factor-counting-sequence. It uses the lemmas of `Landing.P7Port`, which are adapted from pull
request lefttosolve2/open-math-agents#281431 by @Valdemar1703 (credits there), and those of `Landing.P8Fast` to
`Landing.P9Final`. The comparison of time intervals with sizes of primes and the forced consecutive outputs of a
product of primes come from the argument of @Valdemar1703 for 7.

Let `𝒱` be the set of `5 ≤ v ≤ 30` that are not multiples of 3 or 4. If 10 is finite, every large
prime has at most seven visits. Fix a large prime `p₀`; it has `s ∈ {4, …, 7}` visits in all.
For a large prime `q` with at most two visits whose product `p₀q` 3 and 4 have delivered, 3 and 4
deliver `q` before `p₀q`, so the count `c_j` of `q` before the `j`-th visit of `p₀q` is at least 1
at one delivery and 2 at the later one. A finite check (`zall_true`) then gives an output
`3 + s + c_j + j` in `𝒱` among the first visits. Lemma 1 (`common_gaps`) bounds the counts of
the values of `𝒱` in terms of the count of 5 (by induction: the proper divisors `≥ 3` of an
element of `𝒱` are in `𝒱`), and this gives `ten_fast`. The hypothesis that 10 is finite is used
only for the bound of seven visits.
-/
open Finset Filter

namespace A124056Seven

/-- The values of `𝒱`. -/
def zV (y : ℕ) : Bool := 5 ≤ y && y ≤ 30 && y % 3 != 0 && y % 4 != 0

/-- Some of the outputs `3 + s + c_j + j`, `j ≤ K`, lies in `𝒱`. -/
def zok (s K : ℕ) (l : List ℕ) : Bool :=
  (List.range (K+1)).any (fun j => zV (3 + s + l.getD j 0 + j))

/-- The conditions on a history. -/
def zcond (s K : ℕ) (l : List ℕ) : Bool :=
  4 ≤ s && l.getD 0 0 ≤ l.getD 1 0 && l.getD 1 0 ≤ l.getD 2 0 && l.getD 2 0 ≤ l.getD 3 0 &&
    l.getD 3 0 ≤ l.getD 4 0 && l.getD 4 0 ≤ l.getD 5 0 &&
    (K == 5 || (1 ≤ K && 1 ≤ l.getD (K-1) 0 && 2 ≤ l.getD K 0))

/-- All histories (Step 3 of Lemma Z, with `s ≤ 7`). -/
def zall : Bool :=
  (List.range 8).all fun s => (List.range 6).all fun K =>
  (List.range 3).all fun c0 => (List.range 3).all fun c1 => (List.range 3).all fun c2 =>
  (List.range 3).all fun c3 => (List.range 3).all fun c4 => (List.range 3).all fun c5 =>
    !zcond s K [c0,c1,c2,c3,c4,c5] || zok s K [c0,c1,c2,c3,c4,c5]

theorem zall_true : zall = true := by decide

lemma zlemma {s K : ℕ} {cc : ℕ → ℕ} (hs4 : 4 ≤ s) (hs7 : s ≤ 7) (hK : K ≤ 5)
    (h2 : ∀ j, cc j ≤ 2) (hmono : ∀ j < 5, cc j ≤ cc (j+1))
    (hcond : K = 5 ∨ (1 ≤ K ∧ 1 ≤ cc (K-1) ∧ 2 ≤ cc K)) :
    ∃ j ≤ K, zV (3 + s + cc j + j) = true := by
  have h := zall_true
  simp only [zall, List.all_eq_true, List.mem_range] at h
  have h0 := h2 0; have h1 := h2 1; have h2' := h2 2; have h3 := h2 3; have h4 := h2 4
  have h5 := h2 5
  have m0 : cc 0 ≤ cc 1 := hmono 0 (by omega)
  have m1 : cc 1 ≤ cc 2 := hmono 1 (by omega)
  have m2 : cc 2 ≤ cc 3 := hmono 2 (by omega)
  have m3 : cc 3 ≤ cc 4 := hmono 3 (by omega)
  have m4 : cc 4 ≤ cc 5 := hmono 4 (by omega)
  have hh := h s (by omega) K (by omega) (cc 0) (by omega) (cc 1) (by omega) (cc 2) (by omega)
    (cc 3) (by omega) (cc 4) (by omega) (cc 5) (by omega)
  have hz : zcond s K [cc 0, cc 1, cc 2, cc 3, cc 4, cc 5] = true := by
    interval_cases K <;> simp [zcond] at hcond ⊢ <;> omega
  rw [hz] at hh
  simp only [Bool.not_true, Bool.false_or] at hh
  simp only [zok, List.any_eq_true, List.mem_range] at hh
  obtain ⟨j, hj, hv⟩ := hh
  have hj5 : j ≤ 5 := by omega
  refine ⟨j, by omega, ?_⟩
  interval_cases j <;> simpa using hv

lemma zV_mem {y : ℕ} (h : zV y = true) :
    y ∈ ({5,7,10,11,13,14,17,19,22,23,25,26,29} : Finset ℕ) := by
  simp only [zV, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  interval_cases y <;> simp_all

section Counts
variable {c : ℕ → ℕ → ℕ} (hc : ∀ n v, c n v = ((List.range n).map a).count v)
include hc

lemma pos_eq {i i' v : ℕ} (h : a i = v) (h' : a i' = v) (e : c i v = c i' v) : i = i' := by
  rcases lt_trichotomy i i' with hl|rfl|hl
  · have := after_visit hc h hl; omega
  · rfl
  · have := after_visit hc h' hl; omega

set_option maxHeartbeats 1000000 in
/-- **Lemma Z** of note 12: if 10 occurs only finitely often (and 3, 4, 5, 7 infinitely often),
the count of 5 is not much smaller than that of 3. -/
lemma ten_fast (h35 : ∀ d, 3 ≤ d → d ≤ 5 → {i : ℕ | a i = d}.Infinite)
    (h7 : {i : ℕ | a i = 7}.Infinite) (h10 : {i : ℕ | a i = 10}.Finite) :
    ∀ᶠ t : ℕ in atTop, ∀ u n, 2*u+80 ≤ t → 2^((u+30)*t) ≤ c n 3 → 2^(u*t) ≤ c n 5 := by
  obtain ⟨B1,hB1⟩ := eventually_atTop.1 (prime_cap hc (r:=7) h10)
  obtain ⟨p0,hp0B,hp0⟩ := Nat.exists_infinite_primes (B1+5)
  have cap0 : ∀ n, c n p0 ≤ 7 := hB1 p0 (by omega) hp0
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
  have s7 := cap0 L
  -- primes `q` so large that the visits of `p₀q` come after the last visit of `p₀`
  set b := (range (L+1)).sup a + B1 + p0 + 5 with hb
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
  have key : ∀ v y, 4 < v → y ≤ 2^((u+20)*t) → y ≤ c n v →
      y.primeCounting ≤ c n 5 + (∑ d ∈ v.divisors.erase v, c n d) + 7 :=
    fun v y hv hy hyv => common_gaps hc (r:=2) (v:=v) (by decide) (by omega) hyv (lists _ hy)
  have hpi4 := pi_scale (t:=t) (s:=u+3) (by omega) (by omega)
  rw [show u+3+1 = u+4 by omega] at hpi4
  have hpi8 := pi_scale (t:=t) (s:=u+7) (by omega) (by omega)
  rw [show u+7+1 = u+8 by omega] at hpi8
  have hpi12 := pi_scale (t:=t) (s:=u+11) (by omega) (by omega)
  rw [show u+11+1 = u+12 by omega] at hpi12
  have g03 := scale_grow (by omega : 8 ≤ t) (show u < u+3 by omega)
  have g47 := scale_grow (by omega : 8 ≤ t) (show u+4 < u+7 by omega)
  have g811 := scale_grow (by omega : 8 ≤ t) (show u+8 < u+11 by omega)
  have g04 := scale_grow (by omega : 8 ≤ t) (show u < u+4 by omega)
  have g48 := scale_grow (by omega : 8 ≤ t) (show u+4 < u+8 by omega)
  have y4 : 2^((u+4)*t) ≤ 2^((u+20)*t) :=
    Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (by omega))
  have y8 : 2^((u+8)*t) ≤ 2^((u+20)*t) :=
    Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (by omega))
  -- the values of `𝒱`
  have bpr : ∀ v, v.divisors.erase v = {1} → 4 < v → c n v < 2^((u+4)*t) := by
    intro v hv h4
    by_contra! h
    have hg := key v _ h4 y4 h
    rw [hv, sum_singleton] at hg
    omega
  have b10 : c n 10 < 2^((u+4)*t) := by
    by_contra! h
    have hg := key 10 _ (by decide) y4 h
    rw [show (10:ℕ).divisors.erase 10 = {1,2,5} by decide, sum_insert (by decide),
      sum_insert (by decide), sum_singleton] at hg
    omega
  have b25 : c n 25 < 2^((u+4)*t) := by
    by_contra! h
    have hg := key 25 _ (by decide) y4 h
    rw [show (25:ℕ).divisors.erase 25 = {1,5} by decide, sum_insert (by decide),
      sum_singleton] at hg
    omega
  have bco : ∀ v w, v.divisors.erase v = {1,2,w} → 4 < v → 2 < w → c n w < 2^((u+4)*t) →
      c n v < 2^((u+8)*t) := by
    intro v w hv h4 hw hcw
    by_contra! h
    have hg := key v _ h4 y8 h
    rw [hv, sum_insert (by simp; omega), sum_insert (by simp; omega), sum_singleton] at hg
    omega
  have b7 := bpr 7 (by decide) (by decide)
  have b11 := bpr 11 (by decide) (by decide)
  have b13 := bpr 13 (by decide) (by decide)
  have b17 := bpr 17 (by decide) (by decide)
  have b19 := bpr 19 (by decide) (by decide)
  have b23 := bpr 23 (by decide) (by decide)
  have b29 := bpr 29 (by decide) (by decide)
  have b14 := bco 14 7 (by decide) (by decide) (by decide) b7
  have b22 := bco 22 11 (by decide) (by decide) (by decide) b11
  have b26 := bco 26 13 (by decide) (by decide) (by decide) b13
  -- the products `p₀q`
  have hh := two_charges hc (n:=n) (r:=2) (y:=2^((u+12)*t)) (b:=b) (p:=p0) (by omega) hp0.pos
    ({5,7,10,11,13,14,17,19,22,23,25,26,29} : Finset ℕ) (by
      intro q hqb hqy hq hcq
      have hp0t : p0 ≤ 2^t := (Nat.lt_two_pow_self (n:=p0)).le.trans
        (Nat.pow_le_pow_right (by decide) (by omega))
      have hpq : p0*q ≤ 2^((u+20)*t) := by
        have := Nat.mul_le_mul hp0t hqy
        rw [← pow_add] at this
        exact this.trans (Nat.pow_le_pow_right (by decide) (by nlinarith))
      have hq5 : 5 ≤ q := by omega
      have hqpq : q < p0*q := by
        have := hp0.two_le
        nlinarith
      have hpq5 : 5 ≤ p0*q := by omega
      have hqle : q ≤ 2^((u+20)*t) := by omega
      obtain ⟨j3,hj3,e3,e3'⟩ := list_hit hc (n:=n) (d:=3) (v:=p0*q) le_rfl (by decide) hpq5
        (by have := lists _ hpq 3 le_rfl (by decide); omega)
      obtain ⟨j4,hj4,e4,e4'⟩ := list_hit hc (n:=n) (d:=4) (v:=p0*q) (by decide) (by decide) hpq5
        (by have := lists _ hpq 4 (by decide) le_rfl; omega)
      obtain ⟨i3,hi3,f3,f3'⟩ := list_hit hc (n:=n) (d:=3) (v:=q) le_rfl (by decide) hq5
        (by have := lists _ hqle 3 le_rfl (by decide); omega)
      obtain ⟨i4,hi4,f4,f4'⟩ := list_hit hc (n:=n) (d:=4) (v:=q) (by decide) (by decide) hq5
        (by have := lists _ hqle 4 (by decide) le_rfl; omega)
      -- 3 and 4 deliver `q` before `p₀q`
      have o3 := list_out hc (d:=3) le_rfl (by decide) e3
      have o3' := list_out hc (d:=3) le_rfl (by decide) f3
      have o4 := list_out hc (d:=4) (by decide) (by decide) e4
      have o4' := list_out hc (d:=4) (by decide) (by decide) f4
      simp only [show (3:ℕ) ≠ 4 by decide, if_false] at o3 o3'
      simp only [if_true] at o4 o4'
      have hij3 : i3 < j3 := by
        by_contra! h
        have := count_mono hc h 3
        omega
      have hij4 : i4 < j4 := by
        by_contra! h
        have := count_mono hc h 4
        omega
      have hne34 : i3 ≠ i4 := fun h => by subst h; rw [f3] at f4; omega
      have hjne : j3 ≠ j4 := fun h => by subst h; rw [e3] at e4; omega
      have hne' : p0 ≠ q := by omega
      have hcqn := count_mono hc (show n ≤ n from le_rfl) q
      -- the main step, for the earlier delivery `x'` and the later one `x`
      have main : ∀ x' x, x' < x → x < n → a x' = p0*q → a x = p0*q → 1 ≤ c x' q →
          2 ≤ c x q → ∃ i < n, a i = p0*q ∧ a (i+1) ∈
            ({5,7,10,11,13,14,17,19,22,23,25,26,29} : Finset ℕ) := by
        intro x' x hxx hxn ex' ex h1 h2
        set k := c x (p0*q) with hk
        have hkx' : c x' (p0*q) + 1 ≤ k := after_visit hc ex' hxx
        have hkn : k < c n (p0*q) := after_visit hc ex hxn
        have hv : ∀ j, j < c n (p0*q) → ∃ i < n, a i = p0*q ∧ c i (p0*q) = j :=
          fun j hj => visit hc hj
        choose! pos hpos using hv
        have hord : ∀ j j', j < j' → j' < c n (p0*q) → pos j < pos j' := by
          intro j j' hjj hj'
          by_contra! h
          have := count_mono hc h (p0*q)
          rw [(hpos j (by omega)).2.2, (hpos j' hj').2.2] at this
          omega
        set K := min k 5 with hKdef
        let cc : ℕ → ℕ := fun j => if j ≤ K then c (pos j) q else 2
        have hcc2 : ∀ j, cc j ≤ 2 := by
          intro j
          simp only [cc]
          split_ifs with h
          · have := count_mono hc (hpos j (by omega)).1.le q
            omega
          · exact le_rfl
        have hmono : ∀ j < 5, cc j ≤ cc (j+1) := by
          intro j hj
          simp only [cc]
          split_ifs with h h' h'
          · exact count_mono hc (hord j (j+1) (by omega) (by omega)).le q
          · have := count_mono hc (hpos j (by omega)).1.le q
            omega
          · omega
          · exact le_rfl
        have hcond : K = 5 ∨ (1 ≤ K ∧ 1 ≤ cc (K-1) ∧ 2 ≤ cc K) := by
          by_cases hk5 : 5 ≤ k
          · left; omega
          · right
            have hKk : K = k := by omega
            have hpk : pos k = x := pos_eq hc (hpos k hkn).2.1 ex (by rw [(hpos k hkn).2.2])
            have hpk1 : x' ≤ pos (k-1) := by
              by_contra! h
              have := after_visit hc (hpos (k-1) (by omega)).2.1 h
              rw [(hpos (k-1) (by omega)).2.2] at this
              omega
            refine ⟨by omega, ?_, ?_⟩
            · simp only [cc, hKk]
              rw [if_pos (by omega)]
              exact h1.trans (count_mono hc hpk1 q)
            · simp only [cc, hKk]
              rw [if_pos le_rfl, hpk]
              exact h2
        obtain ⟨j, hjK, hjV⟩ := zlemma (s := c L p0) s4 s7 (by omega) hcc2 hmono hcond
        have hjn : j < c n (p0*q) := by omega
        obtain ⟨hpj, epj, cpj⟩ := hpos j hjn
        refine ⟨pos j, hpj, epj, ?_⟩
        have hout := pair_out hc hp0 hq hne' epj
        rw [late hqb epj, cpj] at hout
        simp only [cc, if_pos hjK] at hjV
        rw [hout]
        exact zV_mem hjV
      rcases lt_or_gt_of_ne hjne with h|h
      · exact main (j3+1) (j4+1) (by omega) hj4 e3' e4'
          (by have := after_visit hc f3' (show i3+1 < j3+1 by omega); omega)
          (two_before hc f3' f4' (by omega) (by omega) (by omega))
      · exact main (j4+1) (j3+1) (by omega) hj3 e4' e3'
          (by have := after_visit hc f4' (show i4+1 < j4+1 by omega); omega)
          (two_before hc f3' f4' (by omega) (by omega) (by omega)))
  repeat rw [sum_insert (by decide)] at hh
  rw [sum_singleton, show (2:ℕ)+3 = 5 from rfl] at hh
  have hbt : b + 2 ≤ 2^((u+4)*t) := le_trans (by have := Nat.lt_two_pow_self (n := t); omega)
    (Nat.pow_le_pow_right (by decide) (show t ≤ (u+4)*t by nlinarith))
  omega

end Counts
end A124056Seven

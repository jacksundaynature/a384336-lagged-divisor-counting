import Landing.P9Sample

/-!
# Deterministic facts (notes/11_nine.md, §2 and §5)

Part of the Lean proof that 9 occurs infinitely often in A124056 (modules P9Fast to P9Final): notes/11_nine.md
of the repository factor-counting-sequence. It uses the lemmas of `Landing.P7Port`, which are adapted from pull
request lefttosolve2/open-math-agents#281431 by @Valdemar1703 (credits there), and those of `Landing.P8Fast` to
`Landing.P8Final`. The comparison of time intervals with sizes of primes and the forced consecutive outputs of a
product of primes come from the argument of @Valdemar1703 for 7.

* Large values do not output finite values (`notfin_out`).
* The output of a product of distinct primes (`out_prodI`).
* If 9 is finite: large primes have at most 6 visits (`prime_le6`), products of two large
  primes at most 99 (`pair99`), and, if 17 is infinite, at most 8 when both primes have 5 visits
  before the first visit of the product (`pair8`).
* Finite values have `φ = 0` (`Phi_fin`), so fast values are infinite (`fast_inf`).
* Facts about `D(s)`.
-/
open Finset Filter

namespace A124056Seven

/-- Large values do not output a given finite set of finite values. -/
lemma notfin_out (W : Finset ℕ) (hW : ∀ w ∈ W, {i : ℕ | a i = w}.Finite) :
    ∃ B, ∀ n, B ≤ a n → a (n+1) ∉ W := by
  have h : ∀ w ∈ W, ∃ b, ∀ i, a i = w → i ≤ b := fun w hw => by
    obtain ⟨b, hb⟩ := (hW w hw).bddAbove
    exact ⟨b, fun i hi => hb hi⟩
  choose! bnd hbnd using h
  refine ⟨(range (W.sup bnd + 1)).sup a + 1, fun n hn hmem => ?_⟩
  have h1 := hbnd _ hmem (n+1) rfl
  have h2 := le_sup hmem (f := bnd)
  have h3 := le_sup (f := a) (mem_range.mpr (show n < W.sup bnd + 1 by omega))
  omega

section Prod
variable {k : ℕ}

lemma prodI_insert {I : Finset (Fin k)} {i : Fin k} (hi : i ∉ I) (f : Fin k → ℕ) :
    prodI (insert i I) f = f i * prodI I f := prod_insert hi

lemma coprime_prodI {I : Finset (Fin k)} {f : Fin k → ℕ} {i : Fin k}
    (hpr : ∀ j ∈ insert i I, (f j).Prime) (hinj : Set.InjOn f ↑(insert i I)) (hi : i ∉ I) :
    Nat.Coprime (prodI I f) (f i) := by
  unfold prodI
  apply Nat.Coprime.prod_left
  intro j hj
  exact (Nat.coprime_primes (hpr j (mem_insert_of_mem hj)) (hpr i (mem_insert_self _ _))).mpr
    (fun h => (ne_of_mem_of_not_mem hj hi)
      (hinj (mem_coe.mpr (mem_insert_of_mem hj)) (mem_coe.mpr (mem_insert_self _ _)) h))

lemma sum_divisors_prodI (I : Finset (Fin k)) {f : Fin k → ℕ} (hpr : ∀ i ∈ I, (f i).Prime)
    (hinj : Set.InjOn f I) (g : ℕ → ℕ) :
    ∑ d ∈ (prodI I f).divisors, g d = ∑ J ∈ I.powerset, g (prodI J f) := by
  induction I using Finset.induction_on generalizing g with
  | empty => simp [prodI]
  | insert i I hi ih =>
    have hpr' : ∀ j ∈ I, (f j).Prime := fun j hj => hpr j (mem_insert_of_mem hj)
    have hinj' : Set.InjOn f I := hinj.mono (by simp)
    rw [prodI_insert hi, mul_comm (f i),
      sum_mul_prime (hpr i (mem_insert_self _ _)) (coprime_prodI hpr hinj hi),
      ih hpr' hinj' (fun d => g d + g (d * f i)), sum_powerset_insert hi, sum_add_distrib]
    congr 1
    apply sum_congr rfl
    intro J hJ
    rw [prodI_insert (fun h => hi (mem_powerset.mp hJ h)), mul_comm]

lemma prodI_pos {I : Finset (Fin k)} {f : Fin k → ℕ} (h : ∀ i ∈ I, 1 ≤ f i) : 0 < prodI I f :=
  prod_pos fun i hi => h i hi

lemma prodI_lt {I J : Finset (Fin k)} {f : Fin k → ℕ} (hJ : J ⊂ I) (h3 : ∀ i ∈ I, 3 ≤ f i) :
    prodI J f < prodI I f := by
  have hsub := hJ.subset
  have e := prod_sdiff (f := f) hsub
  obtain ⟨i, hi, hi'⟩ := exists_of_ssubset hJ
  have h1 : 3 ≤ ∏ j ∈ I \ J, f j := by
    calc 3 ≤ f i := h3 i hi
      _ ≤ ∏ j ∈ I \ J, f j := single_le_prod' (fun j hj => by
          have := h3 j (mem_sdiff.mp hj).1; omega) (mem_sdiff.mpr ⟨hi, hi'⟩)
  have h2 : 0 < prodI J f := prodI_pos fun j hj => by have := h3 j (hsub hj); omega
  unfold prodI at *
  nlinarith

/-- The output of a visit of a product of distinct primes `≥ 3`. -/
lemma out_prodI {I : Finset (Fin k)} {f : Fin k → ℕ} (hI : I.Nonempty)
    (hpr : ∀ i ∈ I, (f i).Prime) (h3 : ∀ i ∈ I, 3 ≤ f i) (hinj : Set.InjOn f I) {n : ℕ}
    (he : a n = prodI I f) :
    a (n+1) = 3 + (∑ J ∈ I.ssubsets.filter (·.Nonempty), C n (prodI J f)) + C n (prodI I f) := by
  have hP3 : 3 ≤ prodI I f := by
    obtain ⟨i, hi⟩ := hI
    calc 3 ≤ f i := h3 i hi
      _ ≤ prodI I f := single_le_prod' (fun j hj => by have := h3 j hj; omega) hi
  have hn := later_index (v := prodI I f) (by omega) he
  rw [outcome hC he, sum_divisors_prodI I hpr hinj (C (n+1)),
    ← add_sum_erase _ _ (mem_powerset_self I)]
  have hss : (I.powerset).erase I = I.ssubsets := rfl
  rw [hss, sum_eq_add_sum_sdiff_singleton_of_mem (empty_mem_ssubsets hI)]
  have hdiff : I.ssubsets \ {∅} = I.ssubsets.filter (·.Nonempty) := by
    ext J; simp [nonempty_iff_ne_empty]
  rw [hdiff, add_visit hC, if_pos he]
  have h1 : C (n+1) (prodI ∅ f) = 2 := by
    simp only [prodI, prod_empty]; exact ones hC (by omega)
  rw [h1]
  have h2 : ∑ J ∈ I.ssubsets.filter (·.Nonempty), C (n+1) (prodI J f) =
      ∑ J ∈ I.ssubsets.filter (·.Nonempty), C n (prodI J f) := by
    apply sum_congr rfl
    intro J hJ
    have hJI : J ⊂ I := mem_ssubsets.mp (mem_filter.mp hJ).1
    rw [add_visit hC, if_neg (fun h => (prodI_lt hJI h3).ne (h.symm.trans he))]
    simp
  rw [h2]
  ring

end Prod

/-- Distinct visits counted from their predecessors. -/
lemma visits_lb {D : Finset ℕ} {P N : ℕ}
    (h : ∀ v ∈ D, ∃ n, n+1 < N ∧ a n = v ∧ a (n+1) = P) : #D ≤ C N P := by
  choose! w hw using h
  have hT : #(D.image (fun v => w v + 1)) = #D :=
    card_image_of_injOn (pos_inj fun v hv => (hw v hv).2.1)
  rw [← hT]
  apply visits_le hC
  intro j hj
  obtain ⟨v, hv, rfl⟩ := mem_image.mp hj
  exact ⟨(hw v hv).1, (hw v hv).2.2⟩

lemma prime_le6 (h9 : {i : ℕ | a i = 9}.Finite) :
    ∃ B, ∀ p, B ≤ p → p.Prime → ∀ N, C N p ≤ 6 := by
  obtain ⟨B, hB⟩ := eventually_atTop.1 (prime_cap hC (r := 6) h9)
  exact ⟨B, fun p hp hpr N => hB p hp hpr N⟩

lemma emit4 (h35 : ∀ d, 3 ≤ d → d ≤ 5 → {i : ℕ | a i = d}.Infinite) : Emitter 4 := by
  refine ⟨by decide, h35 4 (by decide) (by decide), fun d hd h3 hlt => ?_⟩
  have := Nat.dvd_of_mem_divisors hd
  interval_cases d; omega

lemma fin_of_not_inf {v : ℕ} (h : ¬ Inf v) : {i : ℕ | a i = v}.Finite := Set.not_infinite.mp h

/-- The first visits of a product of two primes, with their outputs. -/
lemma pair_visits {p q N r : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q)
    (hN : r ≤ C N (p*q)) :
    ∃ o : ℕ → ℕ, Set.InjOn o (range r) ∧ ∀ j < r, ∃ i < N, a i = p*q ∧ C i (p*q) = j ∧
      o j = a (i+1) ∧ a (i+1) = 3 + C i p + C i q + j := by
  have h : ∀ j < r, ∃ i < N, a i = p*q ∧ C i (p*q) = j := fun j hj => visit hC (by omega)
  choose! pos hpos using h
  refine ⟨fun j => a (pos j + 1), ?_, fun j hj => ⟨pos j, (hpos j hj).1, (hpos j hj).2.1,
    (hpos j hj).2.2, rfl, by rw [pair_out hC hp hq hne (hpos j hj).2.1, (hpos j hj).2.2]⟩⟩
  intro j hj j' hj' e
  simp only [coe_range, Set.mem_Iio] at hj hj'
  by_contra hne'
  have hpq : 1 ≤ p*q := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero hp.ne_zero hq.ne_zero)
  have hi0 : ∀ j < r, 0 < pos j := fun j hj => by
    have := later_index (v := p*q) (by nlinarith [hp.two_le, hq.two_le]) (hpos j hj).2.1; omega
  have hdiff : pos j ≠ pos j' := fun h => hne' (by
    rw [← (hpos j hj).2.2, ← (hpos j' hj').2.2, h])
  rcases Nat.lt_or_gt_of_ne hdiff with h|h
  · have := out_strict hC (hi0 j hj) h ((hpos j hj).2.1.trans (hpos j' hj').2.1.symm)
    simp only at e; omega
  · have := out_strict hC (hi0 j' hj') h ((hpos j' hj').2.1.trans (hpos j hj).2.1.symm)
    simp only at e; omega

/-- Products of two large primes have at most 99 visits. -/
lemma pair99 (h35 : ∀ d, 3 ≤ d → d ≤ 5 → {i : ℕ | a i = d}.Infinite)
    (h9 : {i : ℕ | a i = 9}.Finite) :
    ∃ B, ∀ p q, p.Prime → q.Prime → p ≠ q → B ≤ p → B ≤ q → ∀ N, C N (p*q) ≤ 99 := by
  classical
  let Pr : Finset ℕ := {3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,
    101,103,107,109,113}
  have hPr : ∀ p ∈ Pr, p.Prime := by
    intro p hp
    simp only [Pr, mem_insert, mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|
      rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
  have hPrc : #Pr = 29 := by rfl
  have hPrI : Pr ⊆ Icc 3 114 := by intro p hp; simp only [Pr, mem_insert, mem_singleton] at hp; simp; omega
  let InfP := Pr.filter Inf
  let FinP := Pr.filter (fun p => ¬ Inf p)
  have hE : ∀ e ∈ insert 4 InfP, Emitter e := by
    intro e he
    rcases mem_insert.mp he with rfl|he
    · exact emit4 h35
    · obtain ⟨h1, h2⟩ := mem_filter.mp he
      exact prime_emitter (hPr e h1) (by have := hPrI h1; simp at this; omega) h2
  have h4 : (4:ℕ) ∉ InfP := by intro h; have := (mem_filter.mp h).1; simp [Pr] at this
  have hc6 := emitters_le hC hE (r := 6) h9
  rw [card_insert_of_notMem h4] at hc6
  have hsplit := card_filter_add_card_filter_not (s := Pr) Inf
  have hFin : 24 ≤ #FinP := by
    change 24 ≤ #(Pr.filter (fun p => ¬ Inf p)); change #(Pr.filter Inf) + 1 ≤ 6 at hc6; omega
  obtain ⟨B1, hB1⟩ := notfin_out FinP (fun w hw => fin_of_not_inf (mem_filter.mp hw).2)
  obtain ⟨B2, hB2⟩ := prime_le6 h9
  refine ⟨B1 + B2, fun p q hp hq hne hpB hqB N => ?_⟩
  by_contra! hN
  obtain ⟨o, hinj, ho⟩ := pair_visits hp hq hne (show 100 ≤ C N (p*q) by omega)
  have hsub : (range 100).image o ⊆ Icc 3 114 \ FinP := by
    intro y hy
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hy
    obtain ⟨i, -, ei, -, eo, eout⟩ := ho j (mem_range.mp hj)
    have hcp := hB2 p (by omega) hp i
    have hcq := hB2 q (by omega) hq i
    have hbig : B1 ≤ a i := by rw [ei]; nlinarith [hq.two_le]
    have hnot := hB1 i hbig
    rw [eo]
    exact mem_sdiff.mpr ⟨mem_Icc.mpr ⟨by omega, by have := mem_range.mp hj; omega⟩, hnot⟩
  have hU : (range 100).image o ∪ FinP ⊆ Icc 3 114 := union_subset
    (fun x hx => (mem_sdiff.mp (hsub hx)).1) (fun x hx => hPrI (mem_filter.mp hx).1)
  have hD : Disjoint ((range 100).image o) FinP :=
    disjoint_left.mpr fun x hx => (mem_sdiff.mp (hsub hx)).2
  have hc1 := card_le_card hU
  rw [card_union_of_disjoint hD, card_image_of_injOn hinj, card_range, Nat.card_Icc] at hc1
  omega

/-- If 17 is infinite: a product of two large primes that have 5 visits before its first visit
has at most 8 visits. -/
lemma pair8 (h35 : ∀ d, 3 ≤ d → d ≤ 5 → {i : ℕ | a i = d}.Infinite) (h7 : Inf 7)
    (h9 : {i : ℕ | a i = 9}.Finite) (h17 : Inf 17) :
    ∃ B, ∀ p q, p.Prime → q.Prime → p ≠ q → B ≤ p → B ≤ q → ∀ n0, C n0 (p*q) = 0 →
      5 ≤ C n0 p → 5 ≤ C n0 q → ∀ N, C N (p*q) ≤ 8 := by
  classical
  let W : Finset ℕ := {13, 19, 22, 23}
  have hW1 : ∀ u ∈ W, Inf u → ∃ e, Emitter e ∧ e ∣ u ∧ e ∉ ({3,4,5,7,17} : Finset ℕ) := by
    intro u hu hi
    have hu3 : 3 ≤ u := by simp only [W, mem_insert, mem_singleton] at hu; omega
    obtain ⟨e, he, hd⟩ := emitter_dvd hu3 hi
    refine ⟨e, he, hd, fun hm => ?_⟩
    simp only [W, mem_insert, mem_singleton] at hu hm
    rcases hu with rfl|rfl|rfl|rfl <;> rcases hm with rfl|rfl|rfl|rfl|rfl <;> norm_num at hd
  have hW2 : #(W.filter Inf) ≤ 1 := by
    apply card_le_one.mpr
    intro u hu u' hu'
    obtain ⟨huW, hui⟩ := mem_filter.mp hu
    obtain ⟨hu'W, hu'i⟩ := mem_filter.mp hu'
    obtain ⟨e, he, hed, hen⟩ := hW1 u huW hui
    obtain ⟨e', he', hed', hen'⟩ := hW1 u' hu'W hu'i
    by_contra hne
    by_cases hee : e = e'
    · subst hee
      have hg := Nat.dvd_gcd hed hed'
      have h3 := he.1
      simp only [W, mem_insert, mem_singleton] at huW hu'W
      rcases huW with rfl|rfl|rfl|rfl <;> rcases hu'W with rfl|rfl|rfl|rfl <;>
        first | exact hne rfl | (norm_num at hg; omega)
    · have hE : ∀ x ∈ insert e (insert e' ({3,4,5,7,17} : Finset ℕ)), Emitter x := by
        intro x hx
        simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl
        · exact he
        · exact he'
        · exact prime_emitter (by norm_num) le_rfl (h35 3 le_rfl (by norm_num))
        · exact emit4 h35
        · exact prime_emitter (by norm_num) (by norm_num) (h35 5 (by norm_num) le_rfl)
        · exact prime_emitter (by norm_num) (by norm_num) h7
        · exact prime_emitter (by norm_num) (by norm_num) h17
      have := emitters_le hC hE (r := 6) h9
      rw [card_insert_of_notMem (by rw [mem_insert]; push Not; exact ⟨hee, hen⟩),
        card_insert_of_notMem hen'] at this
      simp at this
  have hsplit := card_filter_add_card_filter_not (s := W) Inf
  have hWc : #W = 4 := by rfl
  have hFin : 3 ≤ #(W.filter (fun u => ¬ Inf u)) := by omega
  obtain ⟨B1, hB1⟩ := notfin_out (W.filter (fun u => ¬ Inf u))
    (fun w hw => fin_of_not_inf (mem_filter.mp hw).2)
  obtain ⟨B2, hB2⟩ := prime_le6 h9
  refine ⟨B1 + B2, fun p q hp hq hne hpB hqB n0 h0 h5p h5q N => ?_⟩
  by_contra! hN
  obtain ⟨o, hinj, ho⟩ := pair_visits hp hq hne (show 9 ≤ C N (p*q) by omega)
  have hsub : (range 9).image o ⊆ Icc 13 23 \ W.filter (fun u => ¬ Inf u) := by
    intro y hy
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hy
    obtain ⟨i, -, ei, ci, eo, eout⟩ := ho j (mem_range.mp hj)
    have hn0 : n0 ≤ i := pos_ge hC ei (by omega)
    have hcp := hB2 p (by omega) hp i
    have hcq := hB2 q (by omega) hq i
    have hcp' := C_mono hn0 p
    have hcq' := C_mono hn0 q
    have hbig : B1 ≤ a i := by rw [ei]; nlinarith [hq.two_le]
    have hnot := hB1 i hbig
    rw [eo]
    exact mem_sdiff.mpr ⟨mem_Icc.mpr ⟨by omega, by have := mem_range.mp hj; omega⟩, hnot⟩
  have hU : (range 9).image o ∪ W.filter (fun u => ¬ Inf u) ⊆ Icc 13 23 := union_subset
    (fun x hx => (mem_sdiff.mp (hsub hx)).1) (fun x hx => by
      have := (mem_filter.mp hx).1; simp only [W, mem_insert, mem_singleton] at this; simp; omega)
  have hD : Disjoint ((range 9).image o) (W.filter (fun u => ¬ Inf u)) :=
    disjoint_left.mpr fun x hx => (mem_sdiff.mp (hsub hx)).2
  have hc1 := card_le_card hU
  rw [card_union_of_disjoint hD, card_image_of_injOn hinj, card_range, Nat.card_Icc] at hc1
  omega

/-- Finite values have `φ = 0`. -/
lemma Phi_fin {w : ℕ} (hf : {i : ℕ | a i = w}.Finite) (x : ℝ) : Phi w x = 0 := by
  obtain ⟨K, hK⟩ := finite_bounded hC hf
  apply le_antisymm _ (Phi_mem w x).1
  apply le_of_forall_pos_le_add
  intro ε hε
  rw [zero_add]
  apply le_of_tendsto (tendsto_psi w x)
  apply eventually_UF
  filter_upwards [eventually_ge_atTop (⌈(Nat.log 2 K : ℝ) / ε⌉₊ + 1)] with m hm
  have hm0 : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hlog : (Nat.log 2 (C (time m x) w) : ℝ) ≤ Nat.log 2 K := by
    exact_mod_cast Nat.log_mono_right (hK _)
  have hc : (Nat.log 2 K : ℝ) / ε ≤ m := by
    have := Nat.le_ceil ((Nat.log 2 K : ℝ) / ε)
    have : ((⌈(Nat.log 2 K : ℝ) / ε⌉₊ + 1 : ℕ) : ℝ) ≤ m := by exact_mod_cast hm
    push_cast at this; linarith
  unfold psi
  apply (min_le_right _ _).trans
  rw [div_le_iff₀ hm0]
  rw [div_le_iff₀ hε] at hc
  linarith

lemma fast_inf {w : ℕ} {x : ℝ} (hx : 0 < x) (h : Fast w x) : Inf w := by
  by_contra hn
  have := Phi_fin (fin_of_not_inf hn) x
  unfold Fast at h
  linarith

/-! ### `D(s)` -/

lemma Dset_mem {v : ℕ} {s : ℝ} (h : v ∈ Dset s) :
    v ∈ Icc 3 400 ∧ Fast v s ∧ ∀ d ∈ v.divisors, 3 ≤ d → d < v → ¬ Fast d s := by
  classical
  unfold Dset at h
  exact ⟨(mem_filter.mp h).1, (mem_filter.mp h).2⟩

lemma mem_Dset {v : ℕ} {s : ℝ} (hv : v ∈ Icc 3 400) (hf : Fast v s)
    (hd : ∀ d ∈ v.divisors, 3 ≤ d → d < v → ¬ Fast d s) : v ∈ Dset s := by
  classical
  unfold Dset
  exact mem_filter.mpr ⟨hv, hf, hd⟩

lemma fast_dvd {u : ℕ} {s : ℝ} (hu : u ∈ Icc 3 400) (hf : Fast u s) : ∃ d ∈ Dset s, d ∣ u := by
  induction u using Nat.strong_induction_on with
  | _ u ih =>
    by_cases h : ∀ d ∈ u.divisors, 3 ≤ d → d < u → ¬ Fast d s
    · exact ⟨u, mem_Dset hu hf h, dvd_rfl⟩
    · push Not at h
      obtain ⟨d, hd, h3d, hlt, hfd⟩ := h
      have hd' : d ∈ Icc 3 400 := mem_Icc.mpr ⟨h3d, by have := (mem_Icc.mp hu).2; omega⟩
      obtain ⟨e, he, hed⟩ := ih d hlt hd' hfd
      exact ⟨e, he, hed.trans (Nat.dvd_of_mem_divisors hd)⟩

lemma small_mem (h35 : ∀ d, 3 ≤ d → d ≤ 5 → {i : ℕ | a i = d}.Infinite)
    (h7 : {i : ℕ | a i = 7}.Infinite) (h9 : {i : ℕ | a i = 9}.Finite) {s : ℝ} (hs : 0 ≤ s)
    (hs4 : s ≤ 4) : 3 ∈ Dset s ∧ 4 ∈ Dset s ∧ 5 ∈ Dset s := by
  refine ⟨mem_Dset (by simp) (Phi_three hs hs4) ?_, mem_Dset (by simp) (Phi_four hs hs4) ?_,
    mem_Dset (by simp) (Phi_five h35 h7 h9 hs hs4) ?_⟩ <;>
  · intro d hd h3 hlt
    have := Nat.dvd_of_mem_divisors hd
    interval_cases d <;> omega

lemma fast_of_not_slow {v : ℕ} {s : ℝ} (hs : 0 ≤ s) (hs4 : s ≤ 4) (hv : v ∈ Icc 3 400)
    (h : v ∉ Slow s) : Fast v s := by
  classical
  have hle := Phi_le (v := v) (by have := (mem_Icc.mp hv).1; omega) (mem_Icc.mp hv).2 hs hs4
  unfold Slow at h
  rw [mem_filter] at h
  push Not at h
  exact le_antisymm hle (h hv)

/-- A prime `u ≤ 400` that is fast lies in `D(s)`. -/
lemma prime_fast_mem {u : ℕ} {s : ℝ} (hu : u.Prime) (h3 : 3 ≤ u) (h4 : u ≤ 400) (hf : Fast u s) :
    u ∈ Dset s := by
  obtain ⟨d, hd, hdu⟩ := fast_dvd (mem_Icc.mpr ⟨h3, h4⟩) hf
  have h3d := (mem_Icc.mp (Dset_mem hd).1).1
  rcases (Nat.dvd_prime hu).mp hdu with rfl|rfl
  · omega
  · exact hd

end A124056Seven

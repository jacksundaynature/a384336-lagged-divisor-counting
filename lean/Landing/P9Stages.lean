import Landing.P9Conseq

/-!
# Pairs and triples (notes/11_nine.md, §§4–6)

Part of the Lean proof that 9 occurs infinitely often in A124056 (modules P9Fast to P9Final): notes/11_nine.md
of the repository factor-counting-sequence. It uses the lemmas of `Landing.P7Port`, which are adapted from pull
request lefttosolve2/open-math-agents#281431 by @Valdemar1703 (credits there), and those of `Landing.P8Fast` to
`Landing.P8Final`. The comparison of time intervals with sizes of primes and the forced consecutive outputs of a
product of primes come from the argument of @Valdemar1703 for 7.

* `pair_comb`: the case analysis of §§4–5 on `r = |D(s)|` and the start `y = 3 + C(p) + C(q)` of
  the consecutive fast outputs of a pair.
* `pair_stage`: the data for `pair_comb`, from the picture with `k = 2`, `b = (b₁, s − b₁)`; the
  larger prime has been output by all of `D(s)` before the window (so `C(q) ≥ r(s)`), and
  `C(q) ≤ 5` if 7 is slow at `s`.
* `triple_stage`: §6 — with `k = 3` the start lies in `[33, 45]`, and five consecutive numbers
  from there contain one of 37, 41, 43, 46, 47, which have no divisor in
  `{3, 4, 5, 7, 14, 17, 19}`.
-/
open Finset Filter

namespace A124056Seven

lemma len_le {D : Finset ℕ} (l : List ℕ) (hl : l.Nodup) (h : ∀ x ∈ l, x ∈ D) :
    l.length ≤ #D := by
  rw [← List.toFinset_card_of_nodup hl]
  exact card_le_card fun x hx => h x (List.mem_toFinset.mp hx)

/-- The case analysis of §§4–5. -/
lemma pair_comb {D : Finset ℕ} {Fst : ℕ → Prop}
    (h345 : ({3,4,5} : Finset ℕ) ⊆ D)
    (hpr : ∀ p, p.Prime → 3 ≤ p → p ≤ 400 → Fst p → p ∈ D)
    (h14 : Fst 14 → 7 ∈ D ∨ 14 ∈ D)
    (h9 : ¬ Fst 9)
    {cp cq : ℕ} (hcp : cp ≤ 6) (hcq : cq ≤ 6) (hr : #D ≤ cq)
    (h7 : ¬ Fst 7 → cq ≤ 5)
    (hseq : ∀ t < #D, Fst (3 + cp + cq + t)) :
    (#D ≤ cp → 5 ≤ #D) ∧ (5 ≤ cp → D ⊆ {3,4,5,7,14,17,19} ∧ 17 ∈ D) := by
  have h3 : 3 ∈ D := h345 (by simp)
  have h4 : 4 ∈ D := h345 (by simp)
  have h5 : 5 ∈ D := h345 (by simp)
  have p7 := hpr 7 (by norm_num) (by norm_num) (by norm_num)
  have p11 := hpr 11 (by norm_num) (by norm_num) (by norm_num)
  have p13 := hpr 13 (by norm_num) (by norm_num) (by norm_num)
  have p17 := hpr 17 (by norm_num) (by norm_num) (by norm_num)
  have p19 := hpr 19 (by norm_num) (by norm_num) (by norm_num)
  have hr3 : 3 ≤ #D := by simpa using len_le (D := D) [3,4,5] (by decide) (by simp [h3, h4, h5])
  have h7' : 7 ∉ D → cq ≤ 5 := fun h => h7 (fun hf => h (p7 hf))
  have F : ∀ t < #D, ∀ u, 3 + (cp + cq) + t = u → Fst u := fun t ht u hu => by
    have := hseq t ht
    rwa [show 3 + cp + cq + t = u by omega] at this
  obtain ⟨σ, hσ⟩ : ∃ σ, cp + cq = σ := ⟨_, rfl⟩
  rw [hσ] at F
  obtain ⟨r, hrD⟩ : ∃ r, #D = r := ⟨_, rfl⟩
  rw [hrD] at F hr hr3
  have hr6 : r ≤ 6 := by omega
  -- the cardinality bounds
  have L4 : ∀ x, x ∈ D → x ≠ 3 → x ≠ 4 → x ≠ 5 → 4 ≤ r := by
    intro x hx h3' h4' h5'
    have := len_le (D := D) [3,4,5,x] (by simp; omega) (by simp [h3, h4, h5, hx])
    simp at this; omega
  have L5 : ∀ x y, x ∈ D → y ∈ D → x ≠ y → x ∉ ({3,4,5} : Finset ℕ) →
      y ∉ ({3,4,5} : Finset ℕ) → 5 ≤ r := by
    intro x y hx hy hxy hx' hy'
    simp only [mem_insert, mem_singleton] at hx' hy'
    have := len_le (D := D) [3,4,5,x,y] (by simp; omega) (by simp [h3, h4, h5, hx, hy])
    simp at this; omega
  have L6 : ∀ x y z, x ∈ D → y ∈ D → z ∈ D → x ≠ y → x ≠ z → y ≠ z →
      x ∉ ({3,4,5} : Finset ℕ) → y ∉ ({3,4,5} : Finset ℕ) → z ∉ ({3,4,5} : Finset ℕ) → 6 ≤ r := by
    intro x y z hx hy hz hxy hxz hyz hx' hy' hz'
    simp only [mem_insert, mem_singleton] at hx' hy' hz'
    have := len_le (D := D) [3,4,5,x,y,z] (by simp; omega) (by simp [h3, h4, h5, hx, hy, hz])
    simp at this; omega
  have L7 : ∀ x y z w, x ∈ D → y ∈ D → z ∈ D → w ∈ D → [x,y,z,w].Nodup →
      x ∉ ({3,4,5} : Finset ℕ) → y ∉ ({3,4,5} : Finset ℕ) → z ∉ ({3,4,5} : Finset ℕ) →
      w ∉ ({3,4,5} : Finset ℕ) → 7 ≤ r := by
    intro x y z w hx hy hz hw hnd hx' hy' hz' hw'
    simp only [mem_insert, mem_singleton] at hx' hy' hz' hw'
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil] at hnd
    have := len_le (D := D) [3,4,5,x,y,z,w] (by simp; omega) (by simp [h3, h4, h5, hx, hy, hz, hw])
    simp at this; omega
  -- `D` is determined by `r` known members
  have EQ : ∀ S : Finset ℕ, S ⊆ D → #S = r → S ⊆ {3,4,5,7,14,17,19} → 17 ∈ S →
      D ⊆ {3,4,5,7,14,17,19} ∧ 17 ∈ D := by
    intro S hS hc hT h17
    have he := eq_of_subset_of_card_le hS (by omega)
    rw [← he]; exact ⟨hT, h17⟩
  constructor
  · intro hρ
    by_contra hlt
    have hr4 : r ≤ 4 := by omega
    interval_cases r
    · have : 6 ≤ σ := by omega
      have : σ ≤ 12 := by omega
      interval_cases σ
      · exact h9 (F 0 (by omega) 9 rfl)
      · have := L4 11 (p11 (F 1 (by omega) 11 rfl)); omega
      · have := L4 11 (p11 (F 0 (by omega) 11 rfl)); omega
      · have := L4 13 (p13 (F 1 (by omega) 13 rfl)); omega
      · have := L4 13 (p13 (F 0 (by omega) 13 rfl)); omega
      · rcases h14 (F 0 (by omega) 14 rfl) with h|h
        · have := L4 7 h; omega
        · have := L4 14 h; omega
      · have := L4 17 (p17 (F 2 (by omega) 17 rfl)); omega
    · have : 8 ≤ σ := by omega
      have : σ ≤ 12 := by omega
      interval_cases σ
      · have := L5 11 13 (p11 (F 0 (by omega) 11 rfl)) (p13 (F 2 (by omega) 13 rfl)); simp at this
      · rcases h14 (F 2 (by omega) 14 rfl) with h|h
        · have := L5 13 7 (p13 (F 1 (by omega) 13 rfl)) h; simp at this
        · have := L5 13 14 (p13 (F 1 (by omega) 13 rfl)) h; simp at this
      · rcases h14 (F 1 (by omega) 14 rfl) with h|h
        · have := L5 13 7 (p13 (F 0 (by omega) 13 rfl)) h; simp at this
        · have := L5 13 14 (p13 (F 0 (by omega) 13 rfl)) h; simp at this
      · rcases h14 (F 0 (by omega) 14 rfl) with h|h
        · have := L5 17 7 (p17 (F 3 (by omega) 17 rfl)) h; simp at this
        · have := L5 17 14 (p17 (F 3 (by omega) 17 rfl)) h; simp at this
      · have h17 := p17 (F 2 (by omega) 17 rfl)
        have : 7 ∉ D := fun h => by have := L5 17 7 h17 h; simp at this
        have := h7' this; omega
  · intro hρ
    interval_cases r
    · exfalso
      have : 8 ≤ σ := by omega
      have : σ ≤ 12 := by omega
      interval_cases σ
      · have := L4 11 (p11 (F 0 (by omega) 11 rfl)); omega
      · have := L4 13 (p13 (F 1 (by omega) 13 rfl)); omega
      · have := L4 13 (p13 (F 0 (by omega) 13 rfl)); omega
      · rcases h14 (F 0 (by omega) 14 rfl) with h|h
        · have := L4 7 h; omega
        · have := L4 14 h; omega
      · have := L4 17 (p17 (F 2 (by omega) 17 rfl)); omega
    · exfalso
      have : 9 ≤ σ := by omega
      have : σ ≤ 12 := by omega
      interval_cases σ
      · rcases h14 (F 2 (by omega) 14 rfl) with h|h
        · have := L5 13 7 (p13 (F 1 (by omega) 13 rfl)) h; simp at this
        · have := L5 13 14 (p13 (F 1 (by omega) 13 rfl)) h; simp at this
      · rcases h14 (F 1 (by omega) 14 rfl) with h|h
        · have := L5 13 7 (p13 (F 0 (by omega) 13 rfl)) h; simp at this
        · have := L5 13 14 (p13 (F 0 (by omega) 13 rfl)) h; simp at this
      · rcases h14 (F 0 (by omega) 14 rfl) with h|h
        · have := L5 17 7 (p17 (F 3 (by omega) 17 rfl)) h; simp at this
        · have := L5 17 14 (p17 (F 3 (by omega) 17 rfl)) h; simp at this
      · have h17 := p17 (F 2 (by omega) 17 rfl)
        have : 7 ∉ D := fun h => by have := L5 17 7 h17 h; simp at this
        have := h7' this; omega
    · have : 10 ≤ σ := by omega
      have : σ ≤ 12 := by omega
      interval_cases σ
      · exfalso
        have h13 := p13 (F 0 (by omega) 13 rfl)
        have h17 := p17 (F 4 (by omega) 17 rfl)
        rcases h14 (F 1 (by omega) 14 rfl) with h|h
        · have := L6 13 17 7 h13 h17 h; simp at this
        · have := L6 13 17 14 h13 h17 h; simp at this
      · have h17 := p17 (F 3 (by omega) 17 rfl)
        rcases h14 (F 0 (by omega) 14 rfl) with h|h
        · exact EQ {3,4,5,17,7} (by simp [insert_subset_iff, h3, h4, h5, h17, h]) (by decide)
            (by decide) (by decide)
        · exact EQ {3,4,5,17,14} (by simp [insert_subset_iff, h3, h4, h5, h17, h]) (by decide)
            (by decide) (by decide)
      · exfalso
        have h17 := p17 (F 2 (by omega) 17 rfl)
        have h19 := p19 (F 4 (by omega) 19 rfl)
        have : 7 ∉ D := fun h => by have := L6 17 19 7 h17 h19 h; simp at this
        have := h7' this; omega
    · have hc6 : cq = 6 := by omega
      have h7D : 7 ∈ D := by
        by_contra h; have := h7' h; omega
      have : 11 ≤ σ := by omega
      have : σ ≤ 12 := by omega
      interval_cases σ
      · have h17 := p17 (F 3 (by omega) 17 rfl)
        have h19 := p19 (F 5 (by omega) 19 rfl)
        exact EQ {3,4,5,7,17,19} (by simp [insert_subset_iff, h3, h4, h5, h7D, h17, h19])
          (by decide) (by decide) (by decide)
      · have h17 := p17 (F 2 (by omega) 17 rfl)
        have h19 := p19 (F 4 (by omega) 19 rfl)
        exact EQ {3,4,5,7,17,19} (by simp [insert_subset_iff, h3, h4, h5, h7D, h17, h19])
          (by decide) (by decide) (by decide)

lemma single_ssub_pair {n : ℕ} {i j : Fin n} (hij : i ≠ j) : ({i} : Finset (Fin n)) ⊂ {i, j} := by
  rw [ssubset_iff_subset_ne]
  refine ⟨by simp, fun h => hij ?_⟩
  have : j ∈ ({i} : Finset (Fin n)) := by rw [h]; simp
  simp at this; exact this.symm

lemma slow_of_proper {s : ℝ} (hs0 : 0 ≤ s) (hs4 : s ≤ 4) {v d : ℕ} (hv : v ∈ Dset s)
    (hd : d ∈ v.divisors) (h3 : 3 ≤ d) (hlt : d < v) : d ∈ Slow s := by
  obtain ⟨hvI, -, hvd⟩ := Dset_mem hv
  have hdI : d ∈ Icc 3 400 := mem_Icc.mpr ⟨h3, by have := (mem_Icc.mp hvI).2; omega⟩
  have hle := Phi_le (v := d) (by omega) (mem_Icc.mp hdI).2 hs0 hs4
  unfold Slow
  exact mem_filter.mpr ⟨hdI, lt_of_le_of_ne hle (hvd d hd h3 hlt)⟩

/-- The pair stage. -/
theorem pair_stage (h35 : ∀ d, 3 ≤ d → d ≤ 5 → {i : ℕ | a i = d}.Infinite) (h7 : Inf 7)
    (h9 : {i : ℕ | a i = 9}.Finite) {s b1 : ℝ} (hs : Good s) (hb1 : 0 < b1) (hb12 : b1 < s/2)
    (hg1 : Good b1) (hg2 : Good (s - b1)) (hgap : ∀ d ∈ Slow s, Phi d s < s - b1) :
    ∃ cp cq : ℕ, cp ≤ 6 ∧ cq ≤ 6 ∧ #(Dset b1) ≤ cp ∧ #(Dset s) ≤ cq ∧
      (¬ Fast 7 s → cq ≤ 5) ∧ ∀ t < #(Dset s), Fast (3 + cp + cq + t) s := by
  classical
  set b : Fin 2 → ℝ := ![b1, s - b1] with hbdef
  have hb0 : ∀ i, 0 < b i := by
    intro i; fin_cases i
    · simpa [hbdef] using hb1
    · simp [hbdef]; linarith
  have hbinj : Function.Injective b := by
    intro i j e
    fin_cases i <;> fin_cases j <;> simp [hbdef] at e ⊢ <;> linarith
  have hsI0 : sI b {0} = b1 := by simp [sI, hbdef]
  have hsI1 : sI b {1} = s - b1 := by simp [sI, hbdef]
  have hsIu : sI b univ = s := by simp [sI, hbdef, Fin.sum_univ_two]
  have hcases : ∀ I : Finset (Fin 2), I = ∅ ∨ I = {0} ∨ I = {1} ∨ I = univ := by decide
  have hgood : ∀ I : Finset (Fin 2), I.Nonempty → Good (sI b I) := by
    intro I hI
    rcases hcases I with rfl|rfl|rfl|rfl
    · simp at hI
    · rwa [hsI0]
    · rwa [hsI1]
    · rwa [hsIu]
  obtain ⟨K7, B7, hK7⟩ := seven_late h7
  obtain ⟨B6, hB6⟩ := prime_le6 h9
  obtain ⟨f, A, B, N0, hP, hbig, h7p⟩ :=
    pic_exists h35 h9 le_rfl (by norm_num) b hb0 hbinj hgood (B6 + B7 + 3) K7
  have hs0 : 0 ≤ s := hs.1.le
  have hs4 : s ≤ 4 := hs.2.1.le
  have huniv : (univ : Finset (Fin 2)).Nonempty := ⟨0, mem_univ _⟩
  have hc0 := hB6 _ (by have := hbig 0; omega) (hP.prime 0) (A univ)
  have hc1 := hB6 _ (by have := hbig 1; omega) (hP.prime 1) (A univ)
  have hcq : #(Dset s) ≤ C (A univ) (f 1) := by
    have hcond : ∀ v ∈ Dset (sI b univ), ∀ d ∈ v.divisors, 3 ≤ d → d < v →
        Phi d (sI b univ) < b 1 := by
      intro v hv d hd h3 hlt
      rw [hsIu] at hv ⊢
      simpa [hbdef] using hgap d (slow_of_proper hs0 hs4 hv hd h3 hlt)
    have := visits_lb (fun v hv => hP.early 1 v hv (hcond v hv))
    rw [hsIu] at this
    exact this.trans (C_mono hP.n0 _)
  refine ⟨C (A univ) (f 0), C (A univ) (f 1), hc0, hc1, ?_, hcq, ?_, ?_⟩
  · have := hP.count_sub huniv (I' := {0}) (by decide) ⟨0, mem_singleton_self _⟩
    rwa [hsI0, show prodI {0} f = f 0 by simp [prodI]] at this
  · intro hn7
    by_contra hc
    push Not at hc
    have h7I : (7:ℕ) ∈ Icc 3 400 := by simp
    have hle := Phi_le (v := 7) (by norm_num) (by norm_num) hs0 hs4
    have hsl : (7:ℕ) ∈ Slow s := by
      unfold Slow; exact mem_filter.mpr ⟨h7I, lt_of_le_of_ne hle hn7⟩
    have hb1' : Phi 7 (sI b univ) < b 1 := by rw [hsIu]; simpa [hbdef] using hgap 7 hsl
    obtain ⟨i, hi, ei, eq⟩ := hK7 (f 1) (by have := hbig 1; omega) (B univ) (h7p 1 hb1')
    have h3D : 3 ∈ Dset (sI b univ) := by rw [hsIu]; exact (small_mem h35 h7 h9 hs0 hs4).1
    have hAB := hP.A_le_B huniv h3D
    have h1 := after_visit hC eq (show i+1 < i+2 by omega)
    have h2 := C_mono (show A univ ≤ i+1 by omega) (f 1)
    have h3 := hB6 (f 1) (by have := hbig 1; omega) (hP.prime 1) (i+2)
    omega
  · intro t ht
    have h3f : ∀ i, 3 ≤ f i := fun i => by have := hbig i; omega
    have hss : (univ : Finset (Fin 2)).ssubsets.filter (·.Nonempty) = {{0}, {1}} := by decide
    have hout := hP.outputs h3f huniv (by rw [hsIu]; exact hs0) (by rw [hsIu]; exact hs4) t
      (by rw [hsIu]; exact ht)
    rw [hss, sum_pair (by decide), show prodI {0} f = f 0 by simp [prodI],
      show prodI {1} f = f 1 by simp [prodI], hsIu] at hout
    have := hout (mem_Icc.mpr ⟨by omega, by omega⟩)
    rwa [show 3 + (C (A univ) (f 0) + C (A univ) (f 1)) + t =
      3 + C (A univ) (f 0) + C (A univ) (f 1) + t by ring] at this

/-- The triple stage (§6). -/
theorem triple_stage (h35 : ∀ d, 3 ≤ d → d ≤ 5 → {i : ℕ | a i = d}.Infinite) (h7 : Inf 7)
    (h9 : {i : ℕ | a i = 9}.Finite) (h17 : Inf 17) {b : Fin 3 → ℝ} (hb0 : ∀ i, 0 < b i)
    (hbinj : Function.Injective b) (hgood : ∀ I : Finset (Fin 3), I.Nonempty → Good (sI b I))
    (h5 : ∀ I : Finset (Fin 3), I.Nonempty → 5 ≤ #(Dset (sI b I)))
    (hD : Dset (sI b univ) ⊆ {3,4,5,7,14,17,19}) : False := by
  classical
  obtain ⟨B6, hB6⟩ := prime_le6 h9
  obtain ⟨B8, hB8⟩ := pair8 h35 h7 h9 h17
  obtain ⟨f, A, B, N0, hP, hbig, -⟩ :=
    pic_exists h35 h9 (by norm_num) le_rfl b hb0 hbinj hgood (B6 + B8 + 3) 0
  have h3f : ∀ i, 3 ≤ f i := fun i => by have := hbig i; omega
  have huniv : (univ : Finset (Fin 3)).Nonempty := ⟨0, mem_univ _⟩
  have hFc : #((univ : Finset (Fin 3)).ssubsets.filter (·.Nonempty)) = 6 := by decide
  have hFcard : ∀ J ∈ (univ : Finset (Fin 3)).ssubsets.filter (·.Nonempty), #J = 1 ∨ #J = 2 := by
    decide
  have hF42 : ∑ J ∈ (univ : Finset (Fin 3)).ssubsets.filter (·.Nonempty),
      (if #J = 1 then 6 else 8) = 42 := by decide
  have hlow : ∀ J ∈ (univ : Finset (Fin 3)).ssubsets.filter (·.Nonempty),
      5 ≤ C (A univ) (prodI J f) := by
    intro J hJ
    obtain ⟨hJs, hJn⟩ := mem_filter.mp hJ
    exact (h5 J hJn).trans (hP.count_sub huniv (mem_ssubsets.mp hJs) hJn)
  have hup : ∀ J ∈ (univ : Finset (Fin 3)).ssubsets.filter (·.Nonempty),
      C (A univ) (prodI J f) ≤ if #J = 1 then 6 else 8 := by
    intro J hJ
    rcases hFcard J hJ with h1 | h2
    · rw [if_pos h1]
      obtain ⟨i, rfl⟩ := card_eq_one.mp h1
      simp only [prodI, prod_singleton]
      exact hB6 _ (by have := hbig i; omega) (hP.prime i) _
    · rw [if_neg (by omega)]
      obtain ⟨i, j, hij, rfl⟩ := card_eq_two.mp h2
      have hpair : prodI {i, j} f = f i * f j := by simp [prodI, prod_pair hij]
      have hJne : ({i, j} : Finset (Fin 3)).Nonempty := ⟨i, by simp⟩
      have hci : 5 ≤ C (A {i, j}) (f i) := by
        have := (h5 {i} ⟨i, mem_singleton_self _⟩).trans
          (hP.count_sub hJne (single_ssub_pair hij) ⟨i, mem_singleton_self _⟩)
        simpa [prodI] using this
      have hcj : 5 ≤ C (A {i, j}) (f j) := by
        have hJne' : ({j, i} : Finset (Fin 3)).Nonempty := ⟨j, by simp⟩
        have := (h5 {j} ⟨j, mem_singleton_self _⟩).trans
          (hP.count_sub hJne' (single_ssub_pair (Ne.symm hij)) ⟨j, mem_singleton_self _⟩)
        rw [pair_comm] at this
        simpa [prodI] using this
      rw [hpair]
      exact hB8 (f i) (f j) (hP.prime i) (hP.prime j) (fun e => hij (hP.inj e))
        (by have := hbig i; omega) (by have := hbig j; omega) (A {i, j})
        (by rw [← hpair]; exact hP.first _ hJne) hci hcj _
  have hS30 : 30 ≤ ∑ J ∈ (univ : Finset (Fin 3)).ssubsets.filter (·.Nonempty),
      C (A univ) (prodI J f) := by
    calc 30 = ∑ _J ∈ (univ : Finset (Fin 3)).ssubsets.filter (·.Nonempty), 5 := by
          rw [sum_const, hFc]; rfl
      _ ≤ _ := sum_le_sum hlow
  have hS42 : ∑ J ∈ (univ : Finset (Fin 3)).ssubsets.filter (·.Nonempty),
      C (A univ) (prodI J f) ≤ 42 := (sum_le_sum hup).trans hF42.le
  have hs := hgood univ huniv
  have hr5 := h5 univ huniv
  have hfast : ∀ t < 5, Fast (3 + (∑ J ∈ (univ : Finset (Fin 3)).ssubsets.filter (·.Nonempty),
      C (A univ) (prodI J f)) + t) (sI b univ) := fun t ht =>
    hP.outputs h3f huniv hs.1.le hs.2.1.le t (by omega) (mem_Icc.mpr ⟨by omega, by omega⟩)
  have hbad : ∀ y < 46, 33 ≤ y → ∃ t < 5, y + t ∈ ({37, 41, 43, 46, 47} : Finset ℕ) := by
    decide
  obtain ⟨t, ht, hmem⟩ := hbad (3 + ∑ J ∈ (univ : Finset (Fin 3)).ssubsets.filter (·.Nonempty),
      C (A univ) (prodI J f)) (by omega) (by omega)
  obtain ⟨d, hd, hdu⟩ := fast_dvd (mem_Icc.mpr ⟨by omega, by omega⟩) (hfast t ht)
  have hno : ∀ d ∈ ({3,4,5,7,14,17,19} : Finset ℕ), ∀ u ∈ ({37, 41, 43, 46, 47} : Finset ℕ),
      ¬ d ∣ u := by decide
  exact hno d (hD hd) _ hmem hdu

end A124056Seven

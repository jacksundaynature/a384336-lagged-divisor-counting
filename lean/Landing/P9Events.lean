import Landing.P9Window

/-!
# The events of Lemma 7 (notes/11_nine.md, §3), finitary form

Part of the Lean proof that 9 occurs infinitely often in A124056 (modules P9Fast to P9Final): notes/11_nine.md
of the repository factor-counting-sequence. It uses the lemmas of `Landing.P7Port`, which are adapted from pull
request lefttosolve2/open-math-agents#281431 by @Valdemar1703 (credits there), and those of `Landing.P8Fast` to
`Landing.P8Final`. The comparison of time intervals with sizes of primes and the forced consecutive outputs of a
product of primes come from the argument of @Valdemar1703 for 7.

A sample `f : ι → ℕ` has the sub-products `∏_{i ∈ I} f i` and the level sums
`σ_I(f) = ∑_{i ∈ I} lv i (f i)`. The cell of the note is replaced by `σ_I(f)`: the times are
`T σ_I(f)` (before) and `T (σ_I(f) + K)` (after), for an increasing sequence `T`.

* `ev_gen`: if the bad samples with `σ_I = σ` have their product in a set `S σ` that is small
  compared with `2^(E σ)`, they have small weight. This gives (a), (b) and (d).
* `ev_c`: (c), by `sum_level`.
-/
open Finset

namespace A124056Seven

/-- The number of positions `n < N` whose output is in `V`. -/
lemma outputs_count (N : ℕ) (V : Finset ℕ) :
    #((range N).filter (fun n => a (n+1) ∈ V)) ≤ ∑ v ∈ V, C (N+1) v := by
  classical
  have e : (range N).filter (fun n => a (n+1) ∈ V) =
      V.biUnion (fun v => (range N).filter (fun n => a (n+1) = v)) := by
    ext n; simp only [mem_filter, mem_biUnion]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨_, h2, h1, rfl⟩
    · rintro ⟨v, hv, h1, rfl⟩; exact ⟨h1, hv⟩
  rw [e]
  apply card_biUnion_le.trans
  apply sum_le_sum
  intro v _
  rw [hits hC]
  have : ((range N).filter (fun n => a (n+1) = v)).map ⟨(· + 1), add_left_injective 1⟩ ⊆
      (range (N+1)).filter (fun i => a i = v) := by
    intro i hi
    simp only [mem_map, mem_filter, mem_range, Function.Embedding.coeFn_mk] at hi ⊢
    obtain ⟨n, ⟨h1, h2⟩, rfl⟩ := hi
    exact ⟨by omega, h2⟩
  simpa using card_le_card this

lemma frac_le {s G E K0 : ℕ} (h : s * 2^G * 2^K0 ≤ 2^E) :
    (s:ℝ) * ((2:ℝ)^G / 2^E) ≤ 1 / 2^K0 := by
  have h' : (s:ℝ) * 2^G * 2^K0 ≤ 2^E := by exact_mod_cast h
  rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

section Events
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The level sum of a sample. -/
def sig (lv : ι → ℕ → ℕ) (I : Finset ι) (f : ι → ℕ) : ℕ := ∑ i ∈ I, lv i (f i)

/-- The `I`-product of a sample. -/
def prodI (I : Finset ι) (f : ι → ℕ) : ℕ := ∏ i ∈ I, f i

variable {Ω : ι → Finset ℕ} {w : ι → ℕ → ℝ} {lv : ι → ℕ → ℕ}

lemma exists_good (hw1 : ∀ i, ∑ x ∈ Ω i, w i x = 1) (bad : (ι → ℕ) → Prop) [DecidablePred bad]
    (h : ∑ f ∈ (Fintype.piFinset Ω).filter bad, Wt w f < 1) :
    ∃ f ∈ Fintype.piFinset Ω, ¬ bad f := by
  by_contra! hc
  rw [filter_true_of_mem hc, total_one hw1] at h
  exact lt_irrefl _ h

lemma sum_or_le (hw0 : ∀ i x, 0 ≤ w i x) (p q : (ι → ℕ) → Prop) [DecidablePred p]
    [DecidablePred q] :
    ∑ f ∈ (Fintype.piFinset Ω).filter (fun f => p f ∨ q f), Wt w f ≤
      ∑ f ∈ (Fintype.piFinset Ω).filter p, Wt w f +
        ∑ f ∈ (Fintype.piFinset Ω).filter q, Wt w f := by
  rw [filter_or]
  calc _ ≤ ∑ f ∈ (Fintype.piFinset Ω).filter p ∪ (Fintype.piFinset Ω).filter q, Wt w f +
        ∑ f ∈ (Fintype.piFinset Ω).filter p ∩ (Fintype.piFinset Ω).filter q, Wt w f :=
          le_add_of_nonneg_right (sum_nonneg fun f _ => Wt_nonneg hw0 f)
    _ = _ := sum_union_inter

lemma sum_exists_le (hw0 : ∀ i x, 0 ≤ w i x) {β : Type*} (V : Finset β)
    (p : β → (ι → ℕ) → Prop) [∀ v, DecidablePred (p v)] [DecidablePred (fun f => ∃ v ∈ V, p v f)] :
    ∑ f ∈ (Fintype.piFinset Ω).filter (fun f => ∃ v ∈ V, p v f), Wt w f ≤
      ∑ v ∈ V, ∑ f ∈ (Fintype.piFinset Ω).filter (p v), Wt w f := by
  classical
  have e : (Fintype.piFinset Ω).filter (fun f => ∃ v ∈ V, p v f) =
      V.biUnion (fun v => (Fintype.piFinset Ω).filter (p v)) := by
    ext f; simp only [mem_filter, mem_biUnion]
    constructor
    · rintro ⟨h1, v, hv, h2⟩; exact ⟨v, hv, h1, h2⟩
    · rintro ⟨v, hv, h1, h2⟩; exact ⟨h1, v, hv, h2⟩
  rw [e]
  exact sum_biUnion_le_of_nonneg (fun f => Wt_nonneg hw0 f)

/-- The general bound behind (a), (b) and (d). -/
lemma ev_gen (hw0 : ∀ i x, 0 ≤ w i x) (hw1 : ∀ i, ∑ x ∈ Ω i, w i x = 1) (I : Finset ι)
    (hinj : ∀ f ∈ Fintype.piFinset Ω, ∀ g ∈ Fintype.piFinset Ω,
      ∏ i ∈ I, f i = ∏ i ∈ I, g i → ∀ i ∈ I, f i = g i)
    {M G K0 : ℕ} {E : ℕ → ℕ} (S : ℕ → Finset ℕ) (bad : (ι → ℕ) → Prop) [DecidablePred bad]
    (hwB : ∀ f ∈ Fintype.piFinset Ω, ∏ i ∈ I, w i (f i) ≤ 2^G / 2^(E (sig lv I f)))
    (hbad : ∀ f ∈ Fintype.piFinset Ω, bad f → sig lv I f < M ∧ prodI I f ∈ S (sig lv I f))
    (hS : ∀ σ < M, #(S σ) * 2^G * 2^K0 ≤ 2^(E σ)) :
    ∑ f ∈ (Fintype.piFinset Ω).filter bad, Wt w f ≤ M / 2^K0 := by
  classical
  have cover : (Fintype.piFinset Ω).filter bad ⊆ (range M).biUnion (fun σ =>
      (Fintype.piFinset Ω).filter (fun f => sig lv I f = σ ∧ ∏ i ∈ I, f i ∈ S σ)) := by
    intro f hf
    obtain ⟨hf1, hf2⟩ := mem_filter.mp hf
    obtain ⟨h1, h2⟩ := hbad f hf1 hf2
    exact mem_biUnion.mpr ⟨_, mem_range.mpr h1, mem_filter.mpr ⟨hf1, rfl, h2⟩⟩
  calc _ ≤ ∑ f ∈ (range M).biUnion (fun σ => (Fintype.piFinset Ω).filter
          (fun f => sig lv I f = σ ∧ ∏ i ∈ I, f i ∈ S σ)), Wt w f :=
        sum_le_sum_of_subset_of_nonneg cover (fun f _ _ => Wt_nonneg hw0 f)
    _ ≤ ∑ σ ∈ range M, ∑ f ∈ (Fintype.piFinset Ω).filter
          (fun f => sig lv I f = σ ∧ ∏ i ∈ I, f i ∈ S σ), Wt w f :=
        sum_biUnion_le_of_nonneg (fun f => Wt_nonneg hw0 f)
    _ ≤ ∑ σ ∈ range M, (1 / 2^K0 : ℝ) := by
        apply sum_le_sum
        intro σ hσ
        apply (sum_F hw0 hw1 I (S σ) (fun f => sig lv I f = σ) hinj
          (B := 2^G / 2^(E σ)) (fun f hf hR _ => hR ▸ hwB f hf) (by positivity)).trans
        exact frac_le (hS σ (mem_range.mp hσ))
    _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]; ring

/-- (a): the product has no visit before time `T σ`. -/
lemma ev_a (hw0 : ∀ i x, 0 ≤ w i x) (hw1 : ∀ i, ∑ x ∈ Ω i, w i x = 1) (I : Finset ι)
    (hinj : ∀ f ∈ Fintype.piFinset Ω, ∀ g ∈ Fintype.piFinset Ω,
      ∏ i ∈ I, f i = ∏ i ∈ I, g i → ∀ i ∈ I, f i = g i)
    {M G K0 : ℕ} {E U : ℕ → ℕ} (T : ℕ → ℕ)
    (hM : ∀ f ∈ Fintype.piFinset Ω, sig lv I f < M)
    (hwB : ∀ f ∈ Fintype.piFinset Ω, ∏ i ∈ I, w i (f i) ≤ 2^G / 2^(E (sig lv I f)))
    (hU : ∀ σ < M, ∀ v ∈ Icc 1 999, C (T σ + 1) v ≤ 2^(U σ))
    (hfirst : ∀ f ∈ Fintype.piFinset Ω, ∀ n, a n = prodI I f → C n (prodI I f) = 0 →
      1 ≤ a (n+1) ∧ a (n+1) ≤ 999)
    (hsm : ∀ σ < M, U σ + G + 10 + K0 ≤ E σ) :
    ∑ f ∈ (Fintype.piFinset Ω).filter (fun f => 0 < C (T (sig lv I f)) (prodI I f)), Wt w f ≤
      M / 2^K0 := by
  classical
  apply ev_gen hw0 hw1 I hinj (fun σ => ((range (T σ)).filter (fun n => a (n+1) ∈ Icc 1 999)).image a)
    _ hwB
  · intro f hf hb
    refine ⟨hM f hf, ?_⟩
    obtain ⟨n, hn, en, rn⟩ := visit hC hb
    exact mem_image.mpr ⟨n, mem_filter.mpr ⟨mem_range.mpr hn,
      mem_Icc.mpr (hfirst f hf n en rn)⟩, en⟩
  · intro σ hσ
    have h1 := card_image_le (s := (range (T σ)).filter (fun n => a (n+1) ∈ Icc 1 999)) (f := a)
    have h2 := outputs_count (T σ) (Icc 1 999)
    have h3 : ∑ v ∈ Icc 1 999, C (T σ + 1) v ≤ 999 * 2^(U σ) := by
      calc _ ≤ ∑ _v ∈ Icc 1 999, 2^(U σ) := sum_le_sum fun v hv => hU σ hσ v hv
        _ = _ := by simp
    have h4 := hsm σ hσ
    calc _ ≤ 999 * 2^(U σ) * 2^G * 2^K0 := by
          apply Nat.mul_le_mul_right; apply Nat.mul_le_mul_right; omega
      _ ≤ 2^10 * 2^(U σ) * 2^G * 2^K0 := by
          apply Nat.mul_le_mul_right; apply Nat.mul_le_mul_right
          exact Nat.mul_le_mul_right _ (by norm_num)
      _ = 2^(U σ + G + 10 + K0) := by rw [pow_add, pow_add, pow_add]; ring
      _ ≤ _ := Nat.pow_le_pow_right (by decide) h4

open Classical in
/-- (b): `v` outputs the product before time `T (σ + K)`. -/
lemma ev_b (hw0 : ∀ i x, 0 ≤ w i x) (hw1 : ∀ i, ∑ x ∈ Ω i, w i x = 1) (I : Finset ι)
    (hinj : ∀ f ∈ Fintype.piFinset Ω, ∀ g ∈ Fintype.piFinset Ω,
      ∏ i ∈ I, f i = ∏ i ∈ I, g i → ∀ i ∈ I, f i = g i)
    {M G K0 K v : ℕ} {E V : ℕ → ℕ} (T : ℕ → ℕ) (hv : 2 < v)
    (hM : ∀ f ∈ Fintype.piFinset Ω, sig lv I f < M)
    (hwB : ∀ f ∈ Fintype.piFinset Ω, ∏ i ∈ I, w i (f i) ≤ 2^G / 2^(E (sig lv I f)))
    (hdel : ∀ f ∈ Fintype.piFinset Ω, 1 ≤ prodI I f ∧
      prodI I f ≤ ∑ d ∈ v.divisors, C (T (sig lv I f + K)) d)
    (hV : ∀ σ < M, (∑ d ∈ v.divisors.erase v, C (T (σ + K)) d) + 1 ≤ 2^(V σ))
    (hsm : ∀ σ < M, V σ + G + K0 ≤ E σ) :
    ∑ f ∈ (Fintype.piFinset Ω).filter (fun f => ¬ ∃ i, i+1 < T (sig lv I f + K) ∧ a i = v ∧
      a (i+1) = prodI I f), Wt w f ≤ M / 2^K0 := by
  classical
  have hcov := fun σ => outputs_cover hC (v := v) (n := T (σ + K)) hv
    (Icc 1 (∑ d ∈ v.divisors, C (T (σ + K)) d)) (fun y hy => mem_Icc.mp hy)
  choose O hO1 hO2 using hcov
  apply ev_gen hw0 hw1 I hinj (fun σ => Icc 1 (∑ d ∈ v.divisors, C (T (σ + K)) d) \ O σ) _ hwB
  · intro f hf hb
    refine ⟨hM f hf, mem_sdiff.mpr ⟨mem_Icc.mpr (hdel f hf), fun hO => hb ?_⟩⟩
    obtain ⟨i, hi, ei, ei'⟩ := hO1 _ _ hO
    exact ⟨i, hi, ei, ei'⟩
  · intro σ hσ
    have h1 := card_sdiff_add_card_inter (Icc 1 (∑ d ∈ v.divisors, C (T (σ + K)) d)) (O σ)
    have h2 := hO2 σ
    have h3 := hV σ hσ
    have h4 := hsm σ hσ
    calc _ ≤ 2^(V σ) * 2^G * 2^K0 := by
          apply Nat.mul_le_mul_right; apply Nat.mul_le_mul_right; omega
      _ = 2^(V σ + G + K0) := by rw [pow_add, pow_add]
      _ ≤ _ := Nat.pow_le_pow_right (by decide) h4

/-- (d): the product does not output `v` before time `T (σ + K)`. -/
lemma ev_d (hw0 : ∀ i x, 0 ≤ w i x) (hw1 : ∀ i, ∑ x ∈ Ω i, w i x = 1) (I : Finset ι)
    (hinj : ∀ f ∈ Fintype.piFinset Ω, ∀ g ∈ Fintype.piFinset Ω,
      ∏ i ∈ I, f i = ∏ i ∈ I, g i → ∀ i ∈ I, f i = g i)
    {M G K0 K v : ℕ} {E V : ℕ → ℕ} (T : ℕ → ℕ)
    (hM : ∀ f ∈ Fintype.piFinset Ω, sig lv I f < M)
    (hwB : ∀ f ∈ Fintype.piFinset Ω, ∏ i ∈ I, w i (f i) ≤ 2^G / 2^(E (sig lv I f)))
    (hV : ∀ σ < M, C (T (σ + K) + 1) v ≤ 2^(V σ))
    (hsm : ∀ σ < M, V σ + G + K0 ≤ E σ) :
    ∑ f ∈ (Fintype.piFinset Ω).filter (fun f => ∃ n, n < T (sig lv I f + K) ∧ a n = prodI I f ∧
      a (n+1) = v), Wt w f ≤ M / 2^K0 := by
  classical
  apply ev_gen hw0 hw1 I hinj
    (fun σ => ((range (T (σ + K))).filter (fun n => a (n+1) ∈ ({v} : Finset ℕ))).image a) _ hwB
  · intro f hf ⟨n, hn, en, en'⟩
    exact ⟨hM f hf, mem_image.mpr ⟨n, mem_filter.mpr ⟨mem_range.mpr hn,
      mem_singleton.mpr en'⟩, en⟩⟩
  · intro σ hσ
    have h1 := card_image_le (s := (range (T (σ + K))).filter
      (fun n => a (n+1) ∈ ({v} : Finset ℕ))) (f := a)
    have h2 := outputs_count (T (σ + K)) {v}
    rw [sum_singleton] at h2
    have h3 := hV σ hσ
    have h4 := hsm σ hσ
    calc _ ≤ 2^(V σ) * 2^G * 2^K0 := by
          apply Nat.mul_le_mul_right; apply Nat.mul_le_mul_right; omega
      _ = 2^(V σ + G + K0) := by rw [pow_add, pow_add]
      _ ≤ _ := Nat.pow_le_pow_right (by decide) h4

/-- An increasing sequence meets `[T σ, T (σ + K))` for at most `K` values of `σ`. -/
lemma window_card {T : ℕ → ℕ} (hT : StrictMono T) (M n K : ℕ) :
    #((range M).filter (fun σ => T σ ≤ n ∧ n < T (σ + K))) ≤ K := by
  set s := (range M).filter (fun σ => T σ ≤ n ∧ n < T (σ + K))
  rcases s.eq_empty_or_nonempty with h|h
  · rw [h]; simp
  · have hsub : s ⊆ Ico (s.min' h) (s.min' h + K) := by
      intro σ hσ
      refine mem_Ico.mpr ⟨s.min'_le σ hσ, ?_⟩
      by_contra! hc
      have h1 := (mem_filter.mp (s.min'_mem h)).2.2
      have h2 := (mem_filter.mp hσ).2.1
      have := hT.monotone hc
      omega
    simpa using card_le_card hsub

open Classical in
/-- (c): the proper sub-product `∏_{I'}` has no visit in `[T σ, T (σ + K))`. -/
lemma ev_c (hw0 : ∀ i x, 0 ≤ w i x) (hw1 : ∀ i, ∑ x ∈ Ω i, w i x = 1) {L : ℕ} (hL : 0 < L)
    (hlevw : ∀ i (Λ : Finset ℕ), ∑ x ∈ (Ω i).filter (fun x => lv i x ∈ Λ), w i x ≤ #Λ / L)
    (I I' : Finset ι) {i0 : ι} (hi0 : i0 ∈ I) (hi0' : i0 ∉ I') {x0 : ℕ} (hx0 : x0 ∈ Ω i0)
    {M K Nmax : ℕ} {T : ℕ → ℕ} (hT : StrictMono T)
    (hM : ∀ f ∈ Fintype.piFinset Ω, sig lv I f < M) (hN : ∀ σ < M, T (σ + K) ≤ Nmax)
    (hvis : ∀ f ∈ Fintype.piFinset Ω, C Nmax (prodI I' f) ≤ 99) :
    ∑ f ∈ (Fintype.piFinset Ω).filter (fun f => ∃ n, T (sig lv I f) ≤ n ∧
      n < T (sig lv I f + K) ∧ a n = prodI I' f), Wt w f ≤ (99 * K : ℕ) / L := by
  classical
  let bads : (ι → ℕ) → Finset ℕ := fun f => (range M).filter (fun σ =>
    ∃ n ∈ (range Nmax).filter (fun n => a n = prodI I' f), T σ ≤ n ∧ n < T (σ + K))
  let Λ : (ι → ℕ) → Finset ℕ := fun f =>
    if C Nmax (prodI I' f) ≤ 99 then (bads f).image (fun σ => σ - sig lv (I.erase i0) f) else ∅
  have hsplit : ∀ f, sig lv I f = lv i0 (f i0) + sig lv (I.erase i0) f := fun f =>
    (add_sum_erase I (fun i => lv i (f i)) hi0).symm
  have hcard : ∀ f, #(Λ f) ≤ 99 * K := by
    intro f
    simp only [Λ]
    split_ifs with h
    · apply card_image_le.trans
      have hsub : bads f ⊆ ((range Nmax).filter (fun n => a n = prodI I' f)).biUnion
          (fun n => (range M).filter (fun σ => T σ ≤ n ∧ n < T (σ + K))) := by
        intro σ hσ
        obtain ⟨hσ1, n, hn, h1, h2⟩ := mem_filter.mp hσ
        exact mem_biUnion.mpr ⟨n, hn, mem_filter.mpr ⟨hσ1, h1, h2⟩⟩
      apply (card_le_card hsub).trans
      apply card_biUnion_le.trans
      calc _ ≤ ∑ _n ∈ (range Nmax).filter (fun n => a n = prodI I' f), K :=
            sum_le_sum fun n _ => window_card hT M n K
        _ = #((range Nmax).filter (fun n => a n = prodI I' f)) * K := by
            rw [sum_const, smul_eq_mul]
        _ ≤ 99 * K := by
            apply Nat.mul_le_mul_right
            rw [← hits hC]; exact h
    · simp
  have hΛ : ∀ f g, (∀ j, j ≠ i0 → f j = g j) → Λ f = Λ g := by
    intro f g hfg
    have e1 : prodI I' f = prodI I' g :=
      prod_congr rfl fun j hj => hfg j (fun h => hi0' (h ▸ hj))
    have e2 : sig lv (I.erase i0) f = sig lv (I.erase i0) g :=
      sum_congr rfl fun j hj => by rw [hfg j (ne_of_mem_erase hj)]
    simp only [Λ, bads, e1, e2]
  have hmain := sum_level hw0 hw1 i0 hx0 (lv i0) Λ hΛ
    (B := (99 * K : ℕ) / L) (fun f => ((hlevw i0 (Λ f)).trans
      (div_le_div_of_nonneg_right (by exact_mod_cast hcard f) (by positivity))))
  apply le_trans _ hmain
  apply sum_le_sum_of_subset_of_nonneg _ (fun f _ _ => Wt_nonneg hw0 f)
  intro f hf
  obtain ⟨hf1, n, h1, h2, h3⟩ := mem_filter.mp hf
  refine mem_filter.mpr ⟨hf1, ?_⟩
  simp only [Λ, if_pos (hvis f hf1)]
  refine mem_image.mpr ⟨sig lv I f, mem_filter.mpr ⟨mem_range.mpr (hM f hf1), n,
    mem_filter.mpr ⟨mem_range.mpr ?_, h3⟩, h1, h2⟩, by rw [hsplit f]; omega⟩
  exact lt_of_lt_of_le h2 (hN _ (hM f hf1))

end Events
end A124056Seven

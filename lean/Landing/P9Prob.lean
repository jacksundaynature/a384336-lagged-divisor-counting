import Landing.P9Good

/-!
# Random products without Mertens' theorem (notes/11_nine.md, §3)

Part of the Lean proof that 9 occurs infinitely often in A124056 (modules P9Fast to P9Final): notes/11_nine.md
of the repository factor-counting-sequence. It uses the lemmas of `Landing.P7Port`, which are adapted from pull
request lefttosolve2/open-math-agents#281431 by @Valdemar1703 (credits there), and those of `Landing.P8Fast` to
`Landing.P8Final`. The comparison of time intervals with sizes of primes and the forced consecutive outputs of a
product of primes come from the argument of @Valdemar1703 for 7.

The note chooses primes with probability proportional to `1/p`. Here a prime of window `i` is
chosen in two steps: a level `l < L` uniformly, then a prime of that level uniformly. A level is a
range of `Nat.log 2 p` of length `η m`. All that is used is:
* `wt_sum_one`: the weights of a window sum to 1;
* `wt_levels`: a set `T` of levels has weight at most `#T / L`;
* `wt_mul_pow`: `wt p · 2^(log₂ p) ≤ 2^(g+1)` with `g = O(√m)` (from a crude Chebyshev bound).

A sample is a function `f : ι → ℕ` in `Fintype.piFinset Ω`, with weight `∏ i, w i (f i)`.
`sum_F` bounds the weight of `{f : ∏_{i ∈ I} f i ∈ S}` by `#S · B`; `sum_level` bounds the weight
of the samples whose coordinate `i₀` has its level in a set that does not depend on `f i₀`.
-/
open Finset

namespace A124056Seven

/-- The weight of a union is at most the sum of the weights. -/
lemma sum_biUnion_le_of_nonneg {α β : Type*} [DecidableEq α] {s : Finset β} {t : β → Finset α}
    {g : α → ℝ} (hg : ∀ x, 0 ≤ g x) :
    ∑ x ∈ s.biUnion t, g x ≤ ∑ b ∈ s, ∑ x ∈ t b, g x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert b s hb ih =>
    rw [biUnion_insert, sum_insert hb]
    calc ∑ x ∈ t b ∪ s.biUnion t, g x
        ≤ ∑ x ∈ t b ∪ s.biUnion t, g x + ∑ x ∈ t b ∩ s.biUnion t, g x :=
          le_add_of_nonneg_right (sum_nonneg fun x _ => hg x)
      _ = ∑ x ∈ t b, g x + ∑ x ∈ s.biUnion t, g x := sum_union_inter
      _ ≤ _ := by linarith

section Prob
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The weight of a sample. -/
def Wt (w : ι → ℕ → ℝ) (f : ι → ℕ) : ℝ := ∏ i, w i (f i)

omit [DecidableEq ι] in
lemma Wt_nonneg {w : ι → ℕ → ℝ} (hw0 : ∀ i x, 0 ≤ w i x) (f : ι → ℕ) : 0 ≤ Wt w f :=
  prod_nonneg fun i _ => hw0 i (f i)

lemma box_sum (w : ι → ℕ → ℝ) (Ω : ι → Finset ℕ) :
    ∑ f ∈ Fintype.piFinset Ω, Wt w f = ∏ i, ∑ x ∈ Ω i, w i x :=
  (Finset.prod_univ_sum Ω (fun i x => w i x)).symm

lemma total_one {w : ι → ℕ → ℝ} {Ω : ι → Finset ℕ} (hw1 : ∀ i, ∑ x ∈ Ω i, w i x = 1) :
    ∑ f ∈ Fintype.piFinset Ω, Wt w f = 1 := by
  rw [box_sum]; simp [hw1]

/-- The samples that agree with `f₀` on `I` have total weight `∏_{i ∈ I} w i (f₀ i)`. -/
lemma fiber_sum {w : ι → ℕ → ℝ} {Ω : ι → Finset ℕ} (hw1 : ∀ i, ∑ x ∈ Ω i, w i x = 1)
    (I : Finset ι) {f0 : ι → ℕ} (hf0 : f0 ∈ Fintype.piFinset Ω) :
    ∑ f ∈ (Fintype.piFinset Ω).filter (fun f => ∀ i ∈ I, f i = f0 i), Wt w f =
      ∏ i ∈ I, w i (f0 i) := by
  have e : (Fintype.piFinset Ω).filter (fun f => ∀ i ∈ I, f i = f0 i) =
      Fintype.piFinset (fun i => if i ∈ I then {f0 i} else Ω i) := by
    ext f
    simp only [mem_filter, Fintype.mem_piFinset]
    constructor
    · rintro ⟨h1, h2⟩ i
      split_ifs with h
      · exact mem_singleton.mpr (h2 i h)
      · exact h1 i
    · intro h
      refine ⟨fun i => ?_, fun i hi => ?_⟩
      · have := h i
        split_ifs at this with hi
        · rw [mem_singleton.mp this]; exact Fintype.mem_piFinset.mp hf0 i
        · exact this
      · have := h i
        rw [if_pos hi] at this
        exact mem_singleton.mp this
  rw [e, box_sum]
  calc ∏ i, ∑ x ∈ (if i ∈ I then {f0 i} else Ω i), w i x
      = ∏ i, (if i ∈ I then w i (f0 i) else 1) := by
        apply prod_congr rfl
        intro i _
        split_ifs <;> simp [hw1]
    _ = _ := by simp

/-- The weight of the samples with `R f` whose `I`-product lies in `S`. -/
lemma sum_F {w : ι → ℕ → ℝ} {Ω : ι → Finset ℕ} (hw0 : ∀ i x, 0 ≤ w i x)
    (hw1 : ∀ i, ∑ x ∈ Ω i, w i x = 1) (I : Finset ι) (S : Finset ℕ) (R : (ι → ℕ) → Prop)
    [DecidablePred R] {B : ℝ}
    (hinj : ∀ f ∈ Fintype.piFinset Ω, ∀ g ∈ Fintype.piFinset Ω,
      ∏ i ∈ I, f i = ∏ i ∈ I, g i → ∀ i ∈ I, f i = g i)
    (hB : ∀ f ∈ Fintype.piFinset Ω, R f → ∏ i ∈ I, f i ∈ S → ∏ i ∈ I, w i (f i) ≤ B)
    (hB0 : 0 ≤ B) :
    ∑ f ∈ (Fintype.piFinset Ω).filter (fun f => R f ∧ ∏ i ∈ I, f i ∈ S), Wt w f ≤ #S * B := by
  have hfib := sum_fiberwise_of_maps_to (s := (Fintype.piFinset Ω).filter
    (fun f => R f ∧ ∏ i ∈ I, f i ∈ S)) (g := fun f => ∏ i ∈ I, f i) (t := S) (f := Wt w)
    (fun f hf => (mem_filter.mp hf).2.2)
  rw [← hfib]
  rw [show (#S : ℝ) * B = ∑ _P ∈ S, B by rw [sum_const, nsmul_eq_mul]]
  apply sum_le_sum
  intro P hP
  by_cases hne : ∃ f0 ∈ Fintype.piFinset Ω, R f0 ∧ ∏ i ∈ I, f0 i = P
  · obtain ⟨f0, hf0, hR0, e0⟩ := hne
    calc _ ≤ ∑ f ∈ (Fintype.piFinset Ω).filter (fun f => ∀ i ∈ I, f i = f0 i), Wt w f := by
          apply sum_le_sum_of_subset_of_nonneg
          · intro f hf
            simp only [mem_filter] at hf ⊢
            exact ⟨hf.1.1, hinj f hf.1.1 f0 hf0 (hf.2.trans e0.symm)⟩
          · intro f _ _; exact Wt_nonneg hw0 f
      _ = _ := fiber_sum hw1 I hf0
      _ ≤ B := hB f0 hf0 hR0 (e0 ▸ hP)
  · push Not at hne
    rw [sum_eq_zero]
    · exact hB0
    · intro f hf
      simp only [mem_filter] at hf
      exact absurd hf.2 (hne f hf.1.1 hf.1.2.1)

/-- The weight of the samples whose coordinate `i₀` has its level in `Λ f`, where `Λ f` does not
depend on `f i₀`. -/
lemma sum_level {w : ι → ℕ → ℝ} {Ω : ι → Finset ℕ} (hw0 : ∀ i x, 0 ≤ w i x)
    (hw1 : ∀ i, ∑ x ∈ Ω i, w i x = 1) (i0 : ι) {x0 : ℕ} (hx0 : x0 ∈ Ω i0) (lev : ℕ → ℕ)
    (Λ : (ι → ℕ) → Finset ℕ) (hΛ : ∀ f g, (∀ j, j ≠ i0 → f j = g j) → Λ f = Λ g)
    {B : ℝ}
    (hlev : ∀ f, ∑ x ∈ (Ω i0).filter (fun x => lev x ∈ Λ f), w i0 x ≤ B) :
    ∑ f ∈ (Fintype.piFinset Ω).filter (fun f => lev (f i0) ∈ Λ f), Wt w f ≤ B := by
  classical
  let Ω' : ι → Finset ℕ := fun j => if j = i0 then {x0} else Ω j
  let w' : ι → ℕ → ℝ := fun j x => if j = i0 then 1 else w j x
  let box : (ι → ℕ) → Finset (ι → ℕ) := fun g => Fintype.piFinset
    (fun j => if j = i0 then (Ω i0).filter (fun x => lev x ∈ Λ g) else {g j})
  have cover : (Fintype.piFinset Ω).filter (fun f => lev (f i0) ∈ Λ f) ⊆
      (Fintype.piFinset Ω').biUnion box := by
    intro f hf
    simp only [mem_filter, Fintype.mem_piFinset] at hf
    simp only [mem_biUnion]
    refine ⟨Function.update f i0 x0, ?_, ?_⟩
    · simp only [Fintype.mem_piFinset, Ω']
      intro j
      by_cases hj : j = i0
      · subst hj; simp
      · rw [if_neg hj, Function.update_of_ne hj]; exact hf.1 j
    · simp only [box, Fintype.mem_piFinset]
      intro j
      by_cases hj : j = i0
      · subst hj
        rw [if_pos rfl, mem_filter]
        refine ⟨hf.1 j, ?_⟩
        rw [hΛ (Function.update f j x0) f (fun k hk => Function.update_of_ne hk _ _)]
        exact hf.2
      · rw [if_neg hj, Function.update_of_ne hj]; exact mem_singleton_self _
  have hbox : ∀ g, ∑ f ∈ box g, Wt w f ≤ B * Wt w' g := by
    intro g
    simp only [box]
    rw [box_sum]
    simp only [Wt]
    rw [← mul_prod_erase univ _ (mem_univ i0), ← mul_prod_erase univ _ (mem_univ i0)]
    simp only [if_pos rfl, w', one_mul, if_true]
    have e : ∏ x ∈ univ.erase i0,
        ∑ y ∈ (if x = i0 then (Ω i0).filter (fun x => lev x ∈ Λ g) else {g x}), w x y =
        ∏ x ∈ univ.erase i0, (if x = i0 then 1 else w x (g x)) := by
      apply prod_congr rfl
      intro j hj
      rw [if_neg (ne_of_mem_erase hj), if_neg (ne_of_mem_erase hj), sum_singleton]
    rw [e]
    apply mul_le_mul_of_nonneg_right (hlev g)
    apply prod_nonneg
    intro j _
    split_ifs
    · norm_num
    · exact hw0 j (g j)
  calc _ ≤ ∑ f ∈ (Fintype.piFinset Ω').biUnion box, Wt w f :=
        sum_le_sum_of_subset_of_nonneg cover (fun f _ _ => Wt_nonneg hw0 f)
    _ ≤ ∑ g ∈ Fintype.piFinset Ω', ∑ f ∈ box g, Wt w f :=
        sum_biUnion_le_of_nonneg (fun f => Wt_nonneg hw0 f)
    _ ≤ ∑ g ∈ Fintype.piFinset Ω', B * Wt w' g := sum_le_sum fun g _ => hbox g
    _ = B := by
        rw [← mul_sum, box_sum]
        have : ∏ i, ∑ x ∈ Ω' i, w' i x = 1 := by
          apply prod_eq_one
          intro j _
          by_cases hj : j = i0
          · subst hj; simp [Ω', w']
          · simp only [Ω', w', if_neg hj]; exact hw1 j
        rw [this, mul_one]

end Prob

end A124056Seven

import Landing.P10Conseq
import Landing.P9Final

/-!
# Proposition 1: `D(s)` at every good point (notes/12_ten.md, §3)

Part of the Lean proof that 10 occurs infinitely often in A124056 (modules P10Fast to P10Final): notes/12_ten.md
of the repository factor-counting-sequence. It uses the lemmas of `Landing.P7Port`, which are adapted from pull
request lefttosolve2/open-math-agents#281431 by @Valdemar1703 (credits there), and those of `Landing.P8Fast` to
`Landing.P9Final`. The comparison of time intervals with sizes of primes and the forced consecutive outputs of a
product of primes come from the argument of @Valdemar1703 for 7.

If 10 is finite, then at every good `s` in `(0, 4)`, `D(s) = A₅ = {3, 4, 5, 7, 17}` or
`D(s) = A₆ = {3, 4, 5, 7, 17, 19}`.

* `pair_comb10`: the case analysis on `r = |D(s)|` and `σ = C(p) + C(q)`.
* `pair_stage10`: the data, from the picture with `k = 2`, `b = (b₁, s − b₁)`:
  - `C(p), C(q) ≤ 7`;
  - `C(q) ≥ r` (every element of `D(s)` has delivered `q`);
  - `C(p) ≥ #S` for every set `S ⊆ D(s)` of primes and 4 (Lemma P);
  - if `r = 7`, every element of `D(s)` is an emitter, so `C(p) ≥ 7` (Lemma K: an emitter that is
    a proper divisor of an element of `D(s)` would deliver `q` as an eighth value);
  - if 7 is slow at `s`, then `C(q) ≤ 4` (Lemma N (ii)).
-/
open Finset Filter MeasureTheory

namespace A124056Seven

/-- The case analysis of §3. -/
lemma pair_comb10 {D : Finset ℕ} {Fst : ℕ → Prop}
    (h345 : ({3,4,5} : Finset ℕ) ⊆ D)
    (hpr : ∀ p, p.Prime → 3 ≤ p → p ≤ 400 → Fst p → p ∈ D)
    (h14 : Fst 14 → 7 ∈ D ∨ 14 ∈ D) (h22 : Fst 22 → 11 ∈ D ∨ 22 ∈ D) (h10 : ¬ Fst 10)
    {cp cq : ℕ} (hcp : cp ≤ 7) (hcq : cq ≤ 7) (hr : #D ≤ cq)
    (hkp : ∀ S ⊆ D, (∀ x ∈ S, x = 4 ∨ x.Prime) → #S ≤ cp)
    (hr7 : #D = 7 → 7 ≤ cp) (h7 : 7 ∉ D → cq ≤ 4)
    (hseq : ∀ t < #D, Fst (3 + cp + cq + t)) :
    D = {3,4,5,7,17} ∨ D = {3,4,5,7,17,19} := by
  have h3 : 3 ∈ D := h345 (by simp)
  have h4 : 4 ∈ D := h345 (by simp)
  have h5 : 5 ∈ D := h345 (by simp)
  have Fu : ∀ t < #D, ∀ u, 3 + (cp + cq) + t = u → Fst u := fun t ht u hu => by
    have := hseq t ht; rwa [show 3 + cp + cq + t = u by omega] at this
  have hk3 : 3 ≤ cp := by
    have := hkp {3,4,5} h345 (by
      intro x hx; simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl|rfl|rfl <;> norm_num)
    have e : #({3,4,5} : Finset ℕ) = 3 := by decide
    omega
  obtain ⟨σ, hσ⟩ : ∃ σ, cp + cq = σ := ⟨_, rfl⟩
  rw [hσ] at Fu
  have P : ∀ p, p.Prime → 3 ≤ p → p ≤ 400 → ∀ t < #D, 3 + σ + t = p → p ∈ D :=
    fun p hp h3p h4p t ht e => hpr p hp h3p h4p (Fu t ht p e)
  obtain ⟨r, hrD⟩ : ∃ r, #D = r := ⟨_, rfl⟩
  rw [hrD] at P Fu hr hr7
  have X : ∀ l : List ℕ, l.Nodup → (∀ x ∈ l, x ∈ D) → r < l.length → False :=
    fun l hl h hlt => by have := len_le (D := D) l hl h; omega
  have hr3 : 3 ≤ r := by
    by_contra h
    exact X [3,4,5] (by decide) (by simp [h3, h4, h5]) (by simp; omega)
  have EQ : ∀ S : Finset ℕ, S ⊆ D → #S = r → D = S := fun S hS hc =>
    (eq_of_subset_of_card_le hS (by omega)).symm
  by_cases h7D : 7 ∈ D
  · have hk4 : 4 ≤ cp := by
      have := hkp {3,4,5,7} (by simp [insert_subset_iff, h3, h4, h5, h7D]) (by
        intro x hx; simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl|rfl|rfl|rfl <;> norm_num)
      have e : #({3,4,5,7} : Finset ℕ) = 4 := by decide
      omega
    have hr4 : 4 ≤ r := by
      by_contra h
      exact X [3,4,5,7] (by decide) (by simp [h3, h4, h5, h7D]) (by simp; omega)
    have hr7' : r ≤ 7 := by omega
    interval_cases r
    · exfalso
      have : 8 ≤ σ := by omega
      have : σ ≤ 14 := by omega
      interval_cases σ
      · have := P 11 (by norm_num) (by norm_num) (by norm_num) 0 (by omega) rfl
        exact X [3,4,5,7,11] (by decide) (by simp [h3, h4, h5, h7D, this]) (by simp)
      · have := P 13 (by norm_num) (by norm_num) (by norm_num) 1 (by omega) rfl
        exact X [3,4,5,7,13] (by decide) (by simp [h3, h4, h5, h7D, this]) (by simp)
      · have := P 13 (by norm_num) (by norm_num) (by norm_num) 0 (by omega) rfl
        exact X [3,4,5,7,13] (by decide) (by simp [h3, h4, h5, h7D, this]) (by simp)
      · have := P 17 (by norm_num) (by norm_num) (by norm_num) 3 (by omega) rfl
        exact X [3,4,5,7,17] (by decide) (by simp [h3, h4, h5, h7D, this]) (by simp)
      · have := P 17 (by norm_num) (by norm_num) (by norm_num) 2 (by omega) rfl
        exact X [3,4,5,7,17] (by decide) (by simp [h3, h4, h5, h7D, this]) (by simp)
      · have := P 17 (by norm_num) (by norm_num) (by norm_num) 1 (by omega) rfl
        exact X [3,4,5,7,17] (by decide) (by simp [h3, h4, h5, h7D, this]) (by simp)
      · have := P 17 (by norm_num) (by norm_num) (by norm_num) 0 (by omega) rfl
        exact X [3,4,5,7,17] (by decide) (by simp [h3, h4, h5, h7D, this]) (by simp)
    · have : 9 ≤ σ := by omega
      have : σ ≤ 14 := by omega
      interval_cases σ
      · exfalso
        have h13 := P 13 (by norm_num) (by norm_num) (by norm_num) 1 (by omega) rfl
        have := hkp {3,4,5,7,13} (by simp [insert_subset_iff, h3, h4, h5, h7D, h13]) (by
          intro x hx; simp only [mem_insert, mem_singleton] at hx
          rcases hx with rfl|rfl|rfl|rfl|rfl <;> norm_num)
        have e : #({3,4,5,7,13} : Finset ℕ) = 5 := by decide
        omega
      · exfalso
        have h13 := P 13 (by norm_num) (by norm_num) (by norm_num) 0 (by omega) rfl
        have h17 := P 17 (by norm_num) (by norm_num) (by norm_num) 4 (by omega) rfl
        exact X [3,4,5,7,13,17] (by decide) (by simp [h3, h4, h5, h7D, h13, h17]) (by simp)
      · left
        have h17 := P 17 (by norm_num) (by norm_num) (by norm_num) 3 (by omega) rfl
        exact EQ _ (by simp [insert_subset_iff, h3, h4, h5, h7D, h17]) (by decide)
      · exfalso
        have h17 := P 17 (by norm_num) (by norm_num) (by norm_num) 2 (by omega) rfl
        have h19 := P 19 (by norm_num) (by norm_num) (by norm_num) 4 (by omega) rfl
        exact X [3,4,5,7,17,19] (by decide) (by simp [h3, h4, h5, h7D, h17, h19]) (by simp)
      · exfalso
        have h17 := P 17 (by norm_num) (by norm_num) (by norm_num) 1 (by omega) rfl
        have h19 := P 19 (by norm_num) (by norm_num) (by norm_num) 3 (by omega) rfl
        exact X [3,4,5,7,17,19] (by decide) (by simp [h3, h4, h5, h7D, h17, h19]) (by simp)
      · exfalso
        have h17 := P 17 (by norm_num) (by norm_num) (by norm_num) 0 (by omega) rfl
        have h19 := P 19 (by norm_num) (by norm_num) (by norm_num) 2 (by omega) rfl
        exact X [3,4,5,7,17,19] (by decide) (by simp [h3, h4, h5, h7D, h17, h19]) (by simp)
    · have : 10 ≤ σ := by omega
      have : σ ≤ 14 := by omega
      interval_cases σ
      · exfalso
        have h13 := P 13 (by norm_num) (by norm_num) (by norm_num) 0 (by omega) rfl
        have h17 := P 17 (by norm_num) (by norm_num) (by norm_num) 4 (by omega) rfl
        have := hkp {3,4,5,7,13,17} (by simp [insert_subset_iff, h3, h4, h5, h7D, h13, h17]) (by
          intro x hx; simp only [mem_insert, mem_singleton] at hx
          rcases hx with rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num)
        have e : #({3,4,5,7,13,17} : Finset ℕ) = 6 := by decide
        omega
      · exfalso
        have h17 := P 17 (by norm_num) (by norm_num) (by norm_num) 3 (by omega) rfl
        have h19 := P 19 (by norm_num) (by norm_num) (by norm_num) 5 (by omega) rfl
        have := hkp {3,4,5,7,17,19} (by simp [insert_subset_iff, h3, h4, h5, h7D, h17, h19]) (by
          intro x hx; simp only [mem_insert, mem_singleton] at hx
          rcases hx with rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num)
        have e : #({3,4,5,7,17,19} : Finset ℕ) = 6 := by decide
        omega
      · right
        have h17 := P 17 (by norm_num) (by norm_num) (by norm_num) 2 (by omega) rfl
        have h19 := P 19 (by norm_num) (by norm_num) (by norm_num) 4 (by omega) rfl
        exact EQ _ (by simp [insert_subset_iff, h3, h4, h5, h7D, h17, h19]) (by decide)
      · right
        have h17 := P 17 (by norm_num) (by norm_num) (by norm_num) 1 (by omega) rfl
        have h19 := P 19 (by norm_num) (by norm_num) (by norm_num) 3 (by omega) rfl
        exact EQ _ (by simp [insert_subset_iff, h3, h4, h5, h7D, h17, h19]) (by decide)
      · exfalso
        have h17 := P 17 (by norm_num) (by norm_num) (by norm_num) 0 (by omega) rfl
        have h19 := P 19 (by norm_num) (by norm_num) (by norm_num) 2 (by omega) rfl
        rcases h22 (Fu 5 (by omega) 22 rfl) with h|h
        · exact X [3,4,5,7,17,19,11] (by decide) (by simp [h3, h4, h5, h7D, h17, h19, h])
            (by simp)
        · exact X [3,4,5,7,17,19,22] (by decide) (by simp [h3, h4, h5, h7D, h17, h19, h])
            (by simp)
    · exfalso
      have := hr7 rfl
      have hσ14 : σ = 14 := by omega
      subst hσ14
      have h17 := P 17 (by norm_num) (by norm_num) (by norm_num) 0 (by omega) rfl
      have h19 := P 19 (by norm_num) (by norm_num) (by norm_num) 2 (by omega) rfl
      have h23 := P 23 (by norm_num) (by norm_num) (by norm_num) 6 (by omega) rfl
      rcases h22 (Fu 5 (by omega) 22 rfl) with h|h
      · exact X [3,4,5,7,17,19,23,11] (by decide) (by simp [h3, h4, h5, h7D, h17, h19, h23, h])
          (by simp)
      · exact X [3,4,5,7,17,19,23,22] (by decide) (by simp [h3, h4, h5, h7D, h17, h19, h23, h])
          (by simp)
  · exfalso
    have hq4 := h7 h7D
    have hr4 : r ≤ 4 := by omega
    interval_cases r
    · have : 6 ≤ σ := by omega
      have : σ ≤ 11 := by omega
      interval_cases σ
      · exact h10 (Fu 1 (by omega) 10 rfl)
      · exact h10 (Fu 0 (by omega) 10 rfl)
      · have := P 11 (by norm_num) (by norm_num) (by norm_num) 0 (by omega) rfl
        exact X [3,4,5,11] (by decide) (by simp [h3, h4, h5, this]) (by simp)
      · have := P 13 (by norm_num) (by norm_num) (by norm_num) 1 (by omega) rfl
        exact X [3,4,5,13] (by decide) (by simp [h3, h4, h5, this]) (by simp)
      · have := P 13 (by norm_num) (by norm_num) (by norm_num) 0 (by omega) rfl
        exact X [3,4,5,13] (by decide) (by simp [h3, h4, h5, this]) (by simp)
      · rcases h14 (Fu 0 (by omega) 14 rfl) with h|h
        · exact h7D h
        · exact X [3,4,5,14] (by decide) (by simp [h3, h4, h5, h]) (by simp)
    · have : 7 ≤ σ := by omega
      have : σ ≤ 11 := by omega
      interval_cases σ
      · exact h10 (Fu 0 (by omega) 10 rfl)
      · have h11 := P 11 (by norm_num) (by norm_num) (by norm_num) 0 (by omega) rfl
        have h13 := P 13 (by norm_num) (by norm_num) (by norm_num) 2 (by omega) rfl
        exact X [3,4,5,11,13] (by decide) (by simp [h3, h4, h5, h11, h13]) (by simp)
      · have h13 := P 13 (by norm_num) (by norm_num) (by norm_num) 1 (by omega) rfl
        rcases h14 (Fu 2 (by omega) 14 rfl) with h|h
        · exact h7D h
        · exact X [3,4,5,13,14] (by decide) (by simp [h3, h4, h5, h13, h]) (by simp)
      · have h13 := P 13 (by norm_num) (by norm_num) (by norm_num) 0 (by omega) rfl
        rcases h14 (Fu 1 (by omega) 14 rfl) with h|h
        · exact h7D h
        · exact X [3,4,5,13,14] (by decide) (by simp [h3, h4, h5, h13, h]) (by simp)
      · have h17 := P 17 (by norm_num) (by norm_num) (by norm_num) 3 (by omega) rfl
        rcases h14 (Fu 0 (by omega) 14 rfl) with h|h
        · exact h7D h
        · exact X [3,4,5,14,17] (by decide) (by simp [h3, h4, h5, h17, h]) (by simp)

/-- The emitters up to 400 deliver every large integer. -/
lemma emitters_deliver : ∃ Y, ∀ e, e ≤ 400 → Emitter e → ∀ y ≥ Y, ∃ i, a i = e ∧ a (i+1) = y := by
  classical
  set E := (Icc 3 400).filter Emitter
  have h : ∀ e ∈ E, ∃ Y0, ∀ y ≥ Y0, ∃ i, a i = e ∧ a (i+1) = y :=
    fun e he => emitter_delivers hC (mem_filter.mp he).2
  choose! Y hY using h
  refine ⟨E.sup Y, fun e he4 he y hy => ?_⟩
  have heE : e ∈ E := mem_filter.mpr ⟨mem_Icc.mpr ⟨he.1, he4⟩, he⟩
  exact hY e heE y (le_trans (le_sup heE) hy)

/-- The pair stage: `D(s)` is `A₅` or `A₆`. -/
theorem pair_stage10 (h35 : ∀ d, 3 ≤ d → d ≤ 5 → {i : ℕ | a i = d}.Infinite) (h7 : Inf 7)
    (h10 : {i : ℕ | a i = 10}.Finite) {s b1 : ℝ} (hs : Good s) (hb1 : 0 < b1) (hb12 : b1 < s/2)
    (hg1 : Good b1) (hg2 : Good (s - b1)) (hgap : ∀ d ∈ Slow s, Phi d s < s - b1) :
    Dset s = {3,4,5,7,17} ∨ Dset s = {3,4,5,7,17,19} := by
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
  set F : Finset (Finset (Fin 2)) := {{0}, {1}, univ} with hFdef
  have hFne : ∀ I ∈ F, I.Nonempty := by decide
  have hF3 : ∀ I ∈ F, #I ≤ 3 := by decide
  have hcov : ∀ i, ∃ I ∈ F, i ∈ I := by decide
  have hgood : ∀ I ∈ F, Good (sI b I) := by
    intro I hI
    simp only [hFdef, mem_insert, mem_singleton] at hI
    rcases hI with rfl|rfl|rfl
    · rwa [hsI0]
    · rwa [hsI1]
    · rwa [hsIu]
  have h0F : ({0} : Finset (Fin 2)) ∈ F := by simp [hFdef]
  have h1F : ({1} : Finset (Fin 2)) ∈ F := by simp [hFdef]
  have huF : (univ : Finset (Fin 2)) ∈ F := by simp [hFdef]
  obtain ⟨Y, hY⟩ := emitters_deliver
  obtain ⟨B7, hB7⟩ := prime_le7 h10
  obtain ⟨f, A, B, N0, hP, hbig, -⟩ :=
    pic_exists' h35 h10 le_rfl b hb0 hbinj F hFne hF3 hcov hgood (B7 + Y + 3) 0
  have hs0 : 0 ≤ s := hs.1.le
  have hs4 : s ≤ 4 := hs.2.1.le
  have hc0 := hB7 _ (by have := hbig 0; omega) (hP.prime 0) (A univ)
  have hc1 := hB7 _ (by have := hbig 1; omega) (hP.prime 1) (A univ)
  have hsm := small_mem10 h35 h7 h10 hs0 hs4
  have hcard2 : 2 ≤ #(univ : Finset (Fin 2)) := by decide
  -- every element of `D(s)` delivers `q = f 1` before the window
  have hdel1 : ∀ v ∈ Dset s, ∃ n, n+1 < N0 univ ∧ a n = v ∧ a (n+1) = f 1 := by
    intro v hv
    apply hP.early univ huF hcard2 1 (mem_univ _) v (by rwa [hsIu])
    intro d hd h3 hlt
    rw [hsIu]
    simpa [hbdef] using hgap d (slow_of_proper hs0 hs4 hv hd h3 hlt)
  have hr : #(Dset s) ≤ C (A univ) (f 1) :=
    (visits_lb hdel1).trans (C_mono (hP.n0 univ huF) _)
  -- Lemma P for primes and 4
  have hearly0 : ∀ S ⊆ Dset s, (∀ v ∈ S, ∀ d ∈ v.divisors, 3 ≤ d → d < v → ¬ Inf d) →
      #S ≤ C (A univ) (f 0) := by
    intro S hS hfin
    refine (visits_lb (D := S) (fun v hv => ?_)).trans (C_mono (hP.n0 univ huF) _)
    apply hP.early univ huF hcard2 0 (mem_univ _) v (by rw [hsIu]; exact hS hv)
    intro d hd h3 hlt
    rw [Phi_fin (fin_of_not_inf (hfin v hv d hd h3 hlt))]
    simpa [hbdef] using hb1
  have hkp : ∀ S ⊆ Dset s, (∀ x ∈ S, x = 4 ∨ x.Prime) → #S ≤ C (A univ) (f 0) := by
    intro S hS hx
    apply hearly0 S hS
    intro v hv d hd h3 hlt
    exfalso
    have hdv := Nat.dvd_of_mem_divisors hd
    rcases hx v hv with rfl|hp
    · have : d ≤ 4 := Nat.le_of_dvd (by norm_num) hdv
      interval_cases d; omega
    · rcases (Nat.dvd_prime hp).mp hdv with rfl|rfl <;> omega
  -- Lemma K: if `r = 7`, all elements of `D(s)` are emitters
  have hr7 : #(Dset s) = 7 → 7 ≤ C (A univ) (f 0) := by
    intro h7c
    rw [← h7c]
    apply hearly0 _ subset_rfl
    intro v hv d hd h3 hlt hinf
    obtain ⟨e, he, hed⟩ := emitter_dvd h3 hinf
    have hdv := Nat.dvd_of_mem_divisors hd
    obtain ⟨hvI, -, hvd⟩ := Dset_mem hv
    have hev : e ∣ v := hed.trans hdv
    have hed' : e ≤ d := Nat.le_of_dvd (by omega) hed
    have heD : e ∉ Dset s := fun h =>
      hvd e (Nat.mem_divisors.mpr ⟨hev, by have := (mem_Icc.mp hvI).1; omega⟩) he.1
        (by omega) (Dset_mem h).2.1
    have hS : ∀ w ∈ insert e (Dset s), ∃ n, a n = w ∧ a (n+1) = f 1 := by
      intro w hw
      rcases mem_insert.mp hw with rfl|hw
      · exact hY w (by have := (mem_Icc.mp hvI).2; omega) he (f 1) (by have := hbig 1; omega)
      · obtain ⟨n, -, h1, h2⟩ := hdel1 w hw
        exact ⟨n, h1, h2⟩
    have := outs_card hS (hB7 _ (by have := hbig 1; omega) (hP.prime 1))
    rw [card_insert_of_notMem heD] at this
    omega
  -- Lemma N (ii): if 7 is slow, `q` has at most 4 visits
  have h7q : ¬ Fast 7 s → C (A univ) (f 1) ≤ 4 := by
    intro hn7
    by_contra hc
    push Not at hc
    have h7I : (7:ℕ) ∈ Icc 3 400 := by simp
    have hle := Phi_le (v := 7) (by norm_num) (by norm_num) hs0 hs4
    have hsl : (7:ℕ) ∈ Slow (sI b univ) := by
      rw [hsIu]; unfold Slow; exact mem_filter.mpr ⟨h7I, lt_of_le_of_ne hle hn7⟩
    have hlt : Phi 7 (sI b univ) < sI b {1} := by
      rw [hsIu, hsI1]
      exact hgap 7 (by rw [← hsIu]; exact hsl)
    obtain ⟨i, hi, ei, ci⟩ := visit hC (show 4 < C (A univ) (f 1) by omega)
    have h3D : 3 ∈ Dset (sI b univ) := by rw [hsIu]; exact hsm.1
    have hAB := hP.A_le_B huF h3D
    have ho := prime_out hC (hP.prime 1) (by have := hbig 1; omega) ei
    rw [ci] at ho
    exact hP.noslow {1} h1F univ huF 7 hsl hlt i (by omega) (by simp [prodI, ei]) ho
  -- the consecutive outputs
  have hseq : ∀ t < #(Dset s), Fast (3 + C (A univ) (f 0) + C (A univ) (f 1) + t) s := by
    intro t ht
    have h3f : ∀ i, 3 ≤ f i := fun i => by have := hbig i; omega
    have hss : (univ : Finset (Fin 2)).ssubsets.filter (·.Nonempty) = {{0}, {1}} := by decide
    have hout := hP.outputs h3f huF ⟨0, mem_univ _⟩ (by rw [hsIu]; exact hs0)
      (by rw [hsIu]; exact hs4) t (by rw [hsIu]; exact ht)
    rw [hss, sum_pair (by decide), show prodI {0} f = f 0 by simp [prodI],
      show prodI {1} f = f 1 by simp [prodI], hsIu] at hout
    have := hout (mem_Icc.mpr ⟨by omega, by omega⟩)
    rwa [show 3 + (C (A univ) (f 0) + C (A univ) (f 1)) + t =
      3 + C (A univ) (f 0) + C (A univ) (f 1) + t by ring] at this
  have hdiv : ∀ u, u ∈ Icc 3 400 → Fast u s → ∃ d ∈ Dset s, d ∣ u := fun u hu hf => fast_dvd hu hf
  exact pair_comb10 (D := Dset s) (Fst := fun u => Fast u s)
    (by intro x hx; simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl|rfl|rfl
        exacts [hsm.1, hsm.2.1, hsm.2.2])
    (fun p hp h3 h4 hf => prime_fast_mem hp h3 h4 hf)
    (fun hf => by
      obtain ⟨d, hd, hdu⟩ := hdiv 14 (by simp) hf
      have h3 := (mem_Icc.mp (Dset_mem hd).1).1
      have : d ≤ 14 := Nat.le_of_dvd (by norm_num) hdu
      interval_cases d <;> first | omega | (left; exact hd) | (right; exact hd))
    (fun hf => by
      obtain ⟨d, hd, hdu⟩ := hdiv 22 (by simp) hf
      have h3 := (mem_Icc.mp (Dset_mem hd).1).1
      have : d ≤ 22 := Nat.le_of_dvd (by norm_num) hdu
      interval_cases d <;> first | omega | (left; exact hd) | (right; exact hd))
    (fun hf => fast_inf hs.1 hf h10)
    hc0 hc1 hr hkp hr7 (fun h => h7q (fun hf => h (prime_fast_mem (by norm_num) (by norm_num)
      (by norm_num) hf))) hseq

/-- **Proposition 1** at a good point, with a pair chosen outside a null set. -/
theorem prop1 (h35 : ∀ d, 3 ≤ d → d ≤ 5 → {i : ℕ | a i = d}.Infinite) (h7 : Inf 7)
    (h10 : {i : ℕ | a i = 10}.Finite) {s : ℝ} (hs : Good s) {N : Set ℝ} (hN : volume N = 0)
    (hNg : ∀ t ∈ Set.Ioo (0:ℝ) 4, t ∉ N → Good t) :
    Dset s = {3,4,5,7,17} ∨ Dset s = {3,4,5,7,17,19} := by
  obtain ⟨c, hcs, hc⟩ := slow_gap hs.1
  have hpos : 0 < min (s/2) (s - c) := lt_min (by linarith [hs.1]) (by linarith)
  obtain ⟨b1, ⟨hb0, hb1⟩, hb1N, hb2N⟩ := pick_pair s hpos hN
  have hb12 : b1 < s/2 := lt_of_lt_of_le hb1 (min_le_left _ _)
  have hb1c : b1 < s - c := lt_of_lt_of_le hb1 (min_le_right _ _)
  have hs4 := hs.2.1
  have hg1 : Good b1 := hNg b1 ⟨hb0, by linarith⟩ hb1N
  have hg2 : Good (s - b1) := hNg (s - b1) ⟨by linarith, by linarith⟩ hb2N
  have hgap : ∀ d ∈ Slow s, Phi d s < s - b1 := fun d hd => by linarith [hc d hd]
  exact pair_stage10 h35 h7 h10 hs hb0 hb12 hg1 hg2 hgap

end A124056Seven

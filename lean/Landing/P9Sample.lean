import Landing.P9Events

/-!
# A sample avoiding all bad events (Lemma 7 of notes/11_nine.md, all sub-products at once)

Part of the Lean proof that 9 occurs infinitely often in A124056 (modules P9Fast to P9Final): notes/11_nine.md
of the repository factor-counting-sequence. It uses the lemmas of `Landing.P7Port`, which are adapted from pull
request lefttosolve2/open-math-agents#281431 by @Valdemar1703 (credits there), and those of `Landing.P8Fast` to
`Landing.P8Final`. The comparison of time intervals with sizes of primes and the forced consecutive outputs of a
product of primes come from the argument of @Valdemar1703 for 7.

The coordinates are `Fin k`; coordinate `i` is a prime of the window with base `b i`. For every
nonempty `I`, the sub-product `∏_{i ∈ I} f i` lives at the point `sI I = ∑_{i ∈ I} b i` with the
times `Tg I j` (time `sI I + (j − 1) η`). The bad events are
* (a) `badA`: the product has a visit before `Tg I σ`;
* (b) `badB`: some `v ∈ D(sI I)` has not output it before `Tg I (σ + K)`;
* (c) `badC`: a proper sub-product has a visit in `[Tg I σ, Tg I (σ + K))`;
* (d) `badD`: it outputs a value that is slow at `sI I` before `Tg I (σ + K)`;
* (b′) `badB'`: some `v ∈ D(sI univ)` whose proper divisors are below `b i` has not output the prime
  `f i` before `N0`.
`sample_exists` gives a sample that avoids all of them, under explicit bounds on counts.
-/
open Finset

namespace A124056Seven

open Classical in
/-- `D(s)`: the fast `v ≤ 400` without a fast proper divisor `≥ 3`. -/
noncomputable def Dset (s : ℝ) : Finset ℕ :=
  (Icc 3 400).filter (fun v => Fast v s ∧ ∀ d ∈ v.divisors, 3 ≤ d → d < v → ¬ Fast d s)

open Classical in
/-- The slow values `≤ 400`. -/
noncomputable def Slow (s : ℝ) : Finset ℕ := (Icc 3 400).filter (fun v => Phi v s < s)

lemma Dset_card (s : ℝ) : #(Dset s) ≤ 398 := by
  classical
  unfold Dset
  exact (card_filter_le _ _).trans (by simp)

lemma Slow_card (s : ℝ) : #(Slow s) ≤ 398 := by
  classical
  unfold Slow
  exact (card_filter_le _ _).trans (by simp)

section Sample
variable {k : ℕ} (b : Fin k → ℝ) (L m : ℕ) (η : ℝ)

/-- The windows. -/
noncomputable def Om (i : Fin k) : Finset ℕ := win m L (b i) η
/-- The weights. -/
noncomputable def We (i : Fin k) : ℕ → ℝ := wt m L (b i) η
/-- The levels. -/
noncomputable def Lv (i : Fin k) : ℕ → ℕ := lev m (b i) η
/-- The point of a sub-product. -/
def sI (I : Finset (Fin k)) : ℝ := ∑ i ∈ I, b i
/-- The grid times of a sub-product. -/
noncomputable def Tg (I : Finset (Fin k)) (j : ℕ) : ℕ := time m (sI b I + ((j:ℝ) - 1) * η)

/-- (a) -/
def badA (I : Finset (Fin k)) (f : Fin k → ℕ) : Prop :=
  0 < C (Tg b m η I (sig (Lv b m η) I f)) (prodI I f)
/-- (b) -/
def badB (I : Finset (Fin k)) (f : Fin k → ℕ) : Prop :=
  ∃ v ∈ Dset (sI b I), ¬ ∃ i, i+1 < Tg b m η I (sig (Lv b m η) I f + (k+3)) ∧ a i = v ∧
    a (i+1) = prodI I f
/-- (c) -/
def badC (I : Finset (Fin k)) (f : Fin k → ℕ) : Prop :=
  ∃ I' ∈ I.ssubsets, I'.Nonempty ∧ ∃ n, Tg b m η I (sig (Lv b m η) I f) ≤ n ∧
    n < Tg b m η I (sig (Lv b m η) I f + (k+3)) ∧ a n = prodI I' f
/-- (d) -/
def badD (I : Finset (Fin k)) (f : Fin k → ℕ) : Prop :=
  ∃ v ∈ Slow (sI b I), ∃ n, n < Tg b m η I (sig (Lv b m η) I f + (k+3)) ∧ a n = prodI I f ∧
    a (n+1) = v
/-- (b′) -/
def badB' (N0 : ℕ) (i : Fin k) (f : Fin k → ℕ) : Prop :=
  ∃ v ∈ Dset (sI b univ), (∀ d ∈ v.divisors, 3 ≤ d → d < v → Phi d (sI b univ) < b i) ∧
    ¬ ∃ n, n+1 < N0 ∧ a n = v ∧ a (n+1) = f i

variable {b L m η}

lemma inj_of_disj (hpr : ∀ i, ∀ p ∈ Om b L m η i, p.Prime)
    (hdisj : ∀ i j, i ≠ j → Disjoint (Om b L m η i) (Om b L m η j)) (I : Finset (Fin k)) :
    ∀ f ∈ Fintype.piFinset (Om b L m η), ∀ g ∈ Fintype.piFinset (Om b L m η),
      ∏ i ∈ I, f i = ∏ i ∈ I, g i → ∀ i ∈ I, f i = g i := by
  intro f hf g hg e i hi
  rw [Fintype.mem_piFinset] at hf hg
  have hp := hpr i (f i) (hf i)
  have hd : f i ∣ ∏ j ∈ I, g j := e ▸ dvd_prod_of_mem f hi
  obtain ⟨j, hj, hdj⟩ := (hp.prime.dvd_finsetProd_iff g).mp hd
  have e' := (Nat.prime_dvd_prime_iff_eq hp (hpr j (g j) (hg j))).mp hdj
  by_cases hij : i = j
  · subst hij; exact e'
  · exact absurd (hdisj i j hij) (Finset.not_disjoint_iff.mpr ⟨f i, hf i, e' ▸ hg j⟩)

lemma sig_lt (hk : 0 < k) (hL : 0 < L) (I : Finset (Fin k)) {f : Fin k → ℕ}
    (hf : f ∈ Fintype.piFinset (Om b L m η)) : sig (Lv b m η) I f < k * L := by
  rw [Fintype.mem_piFinset] at hf
  have h1 : ∀ i ∈ I, Lv b m η i (f i) ≤ L - 1 := fun i _ => by
    have := (mem_win (m := m) (L := L) (lo := b i) (η := η) (hf i)).2.2; unfold Lv; omega
  have h2 : sig (Lv b m η) I f ≤ #I * (L - 1) := by
    unfold sig
    calc _ ≤ ∑ _i ∈ I, (L - 1) := sum_le_sum h1
      _ = _ := by rw [sum_const, smul_eq_mul]
  have h3 : #I ≤ k := by simpa using card_le_univ I
  have h4 : #I * (L-1) ≤ k * (L-1) := Nat.mul_le_mul_right _ h3
  have : k * (L-1) < k * L := Nat.mul_lt_mul_of_pos_left (by omega) hk
  omega

lemma sum_log_ge (hm : 0 < m) (hη : 0 < η) (I : Finset (Fin k)) {f : Fin k → ℕ}
    (hf : f ∈ Fintype.piFinset (Om b L m η)) :
    ⌈(sI b I + sig (Lv b m η) I f * η) * m⌉₊ ≤ ∑ i ∈ I, Nat.log 2 (f i) := by
  rw [Fintype.mem_piFinset] at hf
  apply Nat.ceil_le.mpr
  push_cast
  unfold sI sig Lv
  push_cast
  rw [add_mul, sum_mul, sum_mul, sum_mul, ← sum_add_distrib]
  apply sum_le_sum
  intro i _
  have := (lev_spec hm hη (mem_win (hf i)).2.1).1
  linarith

lemma prodI_le (hm : 0 < m) (hη : 0 < η) (I : Finset (Fin k)) {f : Fin k → ℕ}
    (hf : f ∈ Fintype.piFinset (Om b L m η)) :
    prodI I f ≤ 2^(⌈(sI b I + (sig (Lv b m η) I f + k) * η) * m⌉₊ + k) := by
  rw [Fintype.mem_piFinset] at hf
  have h1 : prodI I f ≤ ∏ i ∈ I, 2^(Nat.log 2 (f i) + 1) :=
    prod_le_prod' fun i _ => (Nat.lt_pow_succ_log_self (by decide) (f i)).le
  rw [prod_pow_eq_pow_sum, sum_add_distrib, sum_const, smul_eq_mul, mul_one] at h1
  apply h1.trans (Nat.pow_le_pow_right (by decide) _)
  have h3 : #I ≤ k := by simpa using card_le_univ I
  have h2 : ∑ i ∈ I, Nat.log 2 (f i) ≤ ⌈(sI b I + (sig (Lv b m η) I f + k) * η) * m⌉₊ := by
    have hr : ((∑ i ∈ I, Nat.log 2 (f i) : ℕ) : ℝ) ≤
        (sI b I + (sig (Lv b m η) I f + k) * η) * m := by
      have hI : ((#I : ℕ) : ℝ) ≤ k := by exact_mod_cast h3
      have hm' : (0:ℝ) ≤ m := by positivity
      have e : ∑ i ∈ I, (b i + ((Lv b m η i (f i) : ℝ) + 1) * η) * m =
          (sI b I + ((sig (Lv b m η) I f : ℝ) + #I) * η) * m := by
        simp only [sI, sig, Nat.cast_sum, add_mul, sum_add_distrib, sum_mul, sum_const,
          nsmul_eq_mul, one_mul]
        ring
      push_cast
      calc ∑ i ∈ I, (Nat.log 2 (f i) : ℝ)
          ≤ ∑ i ∈ I, (b i + ((Lv b m η i (f i) : ℝ) + 1) * η) * m :=
            sum_le_sum fun i _ => (lev_spec hm hη (mem_win (hf i)).2.1).2.le
        _ = _ := e
        _ ≤ _ := by
            have : ((#I : ℕ) : ℝ) * η * m ≤ k * η * m := by
              apply mul_le_mul_of_nonneg_right _ hm'
              exact mul_le_mul_of_nonneg_right hI hη.le
            nlinarith
    exact_mod_cast hr.trans (Nat.le_ceil _)
  omega

lemma prod_wt_le (hm : 0 < m) (hη : 0 < η) {g : ℕ}
    (hwt : ∀ i, ∀ p ∈ Om b L m η i, We b L m η i p * 2^(Nat.log 2 p) ≤ 2^(g+1))
    (I : Finset (Fin k)) {f : Fin k → ℕ} (hf : f ∈ Fintype.piFinset (Om b L m η)) :
    ∏ i ∈ I, We b L m η i (f i) ≤
      2^(k*(g+1)) / 2^(⌈(sI b I + sig (Lv b m η) I f * η) * m⌉₊) := by
  have hf' := Fintype.mem_piFinset.mp hf
  have h1 : ∏ i ∈ I, We b L m η i (f i) ≤ ∏ i ∈ I, ((2:ℝ)^(g+1) / 2^(Nat.log 2 (f i))) := by
    apply prod_le_prod (fun i _ => wt_nonneg _)
    intro i _
    rw [le_div_iff₀ (by positivity)]
    exact hwt i (f i) (hf' i)
  rw [prod_div_distrib, prod_const, prod_pow_eq_pow_sum] at h1
  apply h1.trans
  have h3 : #I ≤ k := by simpa using card_le_univ I
  have h4 := sum_log_ge hm hη I hf
  rw [← pow_mul]
  apply div_le_div₀ (by positivity)
  · exact pow_le_pow_right₀ (by norm_num) (by nlinarith)
  · positivity
  · exact pow_le_pow_right₀ (by norm_num) h4

lemma We_sum (hL : 0 < L) (hne : ∀ i, ∀ l < L, (levset m L (b i) η l).Nonempty) (i : Fin k) :
    ∑ x ∈ Om b L m η i, We b L m η i x = 1 :=
  wt_sum_one hL (hne i)

lemma We_levels (i : Fin k) (Λ : Finset ℕ) :
    ∑ x ∈ (Om b L m η i).filter (fun x => Lv b m η i x ∈ Λ), We b L m η i x ≤ #Λ / L :=
  wt_levels Λ

end Sample
end A124056Seven

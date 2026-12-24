import Landing.P9Sample

/-!
# `sample_exists`: one sample avoids all bad events

Part of the Lean proof that 9 occurs infinitely often in A124056 (modules P9Fast to P9Final): notes/11_nine.md
of the repository factor-counting-sequence. It uses the lemmas of `Landing.P7Port`, which are adapted from pull
request lefttosolve2/open-math-agents#281431 by @Valdemar1703 (credits there), and those of `Landing.P8Fast` to
`Landing.P8Final`. The comparison of time intervals with sizes of primes and the forced consecutive outputs of a
product of primes come from the argument of @Valdemar1703 for 7.

The weights of the bad events add up to at most
`2^k (797 kL / 2^K0 + 2^k · 99 (k+3) / L) + 398 k L / 2^K0 < 1`.
-/
open Finset

namespace A124056Seven

variable {k : ℕ} {b : Fin k → ℝ} {L m : ℕ} {η : ℝ}

local notation "Ωₛ" => Om b L m η
local notation "wₛ" => We b L m η
local notation "lvₛ" => Lv b m η

lemma sum_filter_congr' {α : Type*} {s : Finset α} {p q : α → Prop} [DecidablePred p]
    [DecidablePred q] (h : ∀ x, p x ↔ q x) (g : α → ℝ) :
    ∑ x ∈ s.filter p, g x = ∑ x ∈ s.filter q, g x := by
  congr 1; exact filter_congr (fun x _ => h x)

theorem sample_exists (hk : 0 < k) (hm : 0 < m) (hη : 0 < η) (hL : 0 < L) {g K0 N0 : ℕ}
    (hne : ∀ i, ∀ l < L, (levset m L (b i) η l).Nonempty)
    (hwt : ∀ i, ∀ p ∈ Om b L m η i, We b L m η i p * 2^(Nat.log 2 p) ≤ 2^(g+1))
    (hdisj : ∀ i j, i ≠ j → Disjoint (Om b L m η i) (Om b L m η j))
    (U V : Finset (Fin k) → ℕ → ℕ)
    (hT : ∀ I : Finset (Fin k), I.Nonempty → StrictMono (Tg b m η I))
    (hU : ∀ I : Finset (Fin k), I.Nonempty → ∀ σ < k*L, ∀ v ∈ Icc 1 999,
      C (Tg b m η I σ + 1) v ≤ 2^(U I σ))
    (hUs : ∀ I : Finset (Fin k), I.Nonempty → ∀ σ < k*L,
      U I σ + k*(g+1) + 10 + K0 ≤ ⌈(sI b I + σ*η)*m⌉₊)
    (hdel : ∀ I : Finset (Fin k), I.Nonempty → ∀ σ < k*L, ∀ v ∈ Dset (sI b I),
      2^(⌈(sI b I + (σ + k)*η)*m⌉₊ + k) ≤ C (Tg b m η I (σ + (k+3))) v)
    (hV : ∀ I : Finset (Fin k), I.Nonempty → ∀ σ < k*L, ∀ v ∈ Dset (sI b I),
      (∑ d ∈ v.divisors.erase v, C (Tg b m η I (σ + (k+3))) d) + 1 ≤ 2^(V I σ))
    (hVD : ∀ I : Finset (Fin k), I.Nonempty → ∀ σ < k*L, ∀ v ∈ Slow (sI b I),
      C (Tg b m η I (σ + (k+3)) + 1) v ≤ 2^(V I σ))
    (hVs : ∀ I : Finset (Fin k), I.Nonempty → ∀ σ < k*L,
      V I σ + k*(g+1) + K0 ≤ ⌈(sI b I + σ*η)*m⌉₊)
    (hvis : ∀ f ∈ Fintype.piFinset (Om b L m η), ∀ I' : Finset (Fin k), I'.Nonempty → #I' < k →
      ∀ N, C N (prodI I' f) ≤ 99)
    (hfirst : ∀ f ∈ Fintype.piFinset (Om b L m η), ∀ I : Finset (Fin k), I.Nonempty →
      ∀ n, a n = prodI I f → C n (prodI I f) = 0 → 1 ≤ a (n+1) ∧ a (n+1) ≤ 999)
    (W' : Fin k → ℕ → ℕ)
    (hdel' : ∀ i, ∀ v ∈ Dset (sI b univ), 2^(⌈(b i + (L + k)*η)*m⌉₊ + k) ≤ C N0 v)
    (hV' : ∀ i, ∀ v ∈ Dset (sI b univ), (∀ d ∈ v.divisors, 3 ≤ d → d < v → Phi d (sI b univ) < b i) →
      (∑ d ∈ v.divisors.erase v, C N0 d) + 1 ≤ 2^(W' i v))
    (hVs' : ∀ i, ∀ v ∈ Dset (sI b univ), (∀ d ∈ v.divisors, 3 ≤ d → d < v → Phi d (sI b univ) < b i) →
      W' i v + k*(g+1) + K0 ≤ ⌈b i * m⌉₊)
    (hLbig : 4^k * 99 * (k+3) * 4 ≤ L)
    (hK0 : 4 * (2^k * 797 * (k*L) + k * 398 * L) ≤ 2^K0) :
    ∃ f ∈ Fintype.piFinset (Om b L m η),
      (∀ I : Finset (Fin k), I.Nonempty →
        ¬ badA b m η I f ∧ ¬ badB b m η I f ∧ ¬ badC b m η I f ∧ ¬ badD b m η I f) ∧
      ∀ i, ¬ badB' b N0 i f := by
  classical
  have hw0 : ∀ i x, 0 ≤ wₛ i x := fun i x => wt_nonneg x
  have hw1 : ∀ i, ∑ x ∈ Ωₛ i, wₛ i x = 1 := We_sum hL hne
  have hpr : ∀ i, ∀ p ∈ Ωₛ i, p.Prime := fun i p hp => (mem_win hp).1
  have hinj := inj_of_disj hpr hdisj
  have hM : ∀ I : Finset (Fin k), ∀ f ∈ Fintype.piFinset Ωₛ, sig lvₛ I f < k*L :=
    fun I f hf => sig_lt hk hL I hf
  have hwB : ∀ I : Finset (Fin k), ∀ f ∈ Fintype.piFinset Ωₛ,
      ∏ i ∈ I, wₛ i (f i) ≤ 2^(k*(g+1)) / 2^((fun σ => ⌈(sI b I + σ*η)*m⌉₊) (sig lvₛ I f)) :=
    fun I f hf => prod_wt_le hm hη hwt I hf
  have hK0R : (4:ℝ) * (2^k * 797 * (k*L) + k * 398 * L) ≤ 2^K0 := by exact_mod_cast hK0
  have hLR : (4:ℝ)^k * 99 * (k+3) * 4 ≤ L := by exact_mod_cast hLbig
  have hLpos : (0:ℝ) < L := by exact_mod_cast hL
  have hK0pos : (0:ℝ) < 2^K0 := by positivity
  -- the bound for each sub-product
  have hA : ∀ I : Finset (Fin k), I.Nonempty →
      ∑ f ∈ (Fintype.piFinset Ωₛ).filter (badA b m η I), Wt wₛ f ≤ (k*L : ℕ) / 2^K0 := by
    intro I hI
    have := ev_a hw0 hw1 I (hinj I) (Tg b m η I) (hM I) (hwB I) (hU I hI) (hfirst · · I hI)
      (hUs I hI)
    rw [sum_filter_congr' (p := badA b m η I) (q := fun f => 0 < C (Tg b m η I (sig lvₛ I f)) (prodI I f))
      (fun f => Iff.rfl)]
    exact this
  have hB : ∀ I : Finset (Fin k), I.Nonempty →
      ∑ f ∈ (Fintype.piFinset Ωₛ).filter (badB b m η I), Wt wₛ f ≤ 398 * ((k*L : ℕ) / 2^K0) := by
    intro I hI
    rw [sum_filter_congr' (p := badB b m η I) (q := fun f => ∃ v ∈ Dset (sI b I), ¬ ∃ i, i+1 <
      Tg b m η I (sig lvₛ I f + (k+3)) ∧ a i = v ∧ a (i+1) = prodI I f) (fun f => Iff.rfl)]
    apply (sum_exists_le hw0 (Dset (sI b I)) _).trans
    calc _ ≤ ∑ v ∈ Dset (sI b I), ((k*L : ℕ) / 2^K0 : ℝ) := by
          apply sum_le_sum
          intro v hv
          have hv3 : 2 < v := by
            have := (mem_filter.mp hv).1; rw [mem_Icc] at this; omega
          exact ev_b hw0 hw1 I (hinj I) (K := k+3) (Tg b m η I) hv3 (hM I) (hwB I)
            (fun f hf => ⟨Nat.one_le_iff_ne_zero.mpr (by
                unfold prodI
                exact prod_ne_zero_iff.mpr fun i _ =>
                  (hpr i (f i) (Fintype.mem_piFinset.mp hf i)).ne_zero),
              (prodI_le hm hη I hf).trans ((hdel I hI _ (hM I f hf) v hv).trans
                (single_le_sum (fun d _ => Nat.zero_le _)
                  (Nat.mem_divisors_self v (by omega))))⟩)
            (hV I hI · · v hv) (hVs I hI)
      _ ≤ _ := by
          rw [sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast Dset_card _) (by positivity)
  have hC : ∀ I : Finset (Fin k), I.Nonempty →
      ∑ f ∈ (Fintype.piFinset Ωₛ).filter (badC b m η I), Wt wₛ f ≤
        2^k * ((99 * (k+3) : ℕ) / L) := by
    intro I hI
    rw [sum_filter_congr' (p := badC b m η I) (q := fun f => ∃ I' ∈ I.ssubsets, I'.Nonempty ∧ ∃ n,
      Tg b m η I (sig lvₛ I f) ≤ n ∧ n < Tg b m η I (sig lvₛ I f + (k+3)) ∧ a n = prodI I' f)
      (fun f => Iff.rfl)]
    apply (sum_exists_le hw0 I.ssubsets _).trans
    calc _ ≤ ∑ I' ∈ I.ssubsets, ((99 * (k+3) : ℕ) / L : ℝ) := by
          apply sum_le_sum
          intro I' hI'
          rw [mem_ssubsets] at hI'
          by_cases hne' : I'.Nonempty
          · obtain ⟨i0, hi0, hi0'⟩ := exists_of_ssubset hI'
            obtain ⟨x0, hx0⟩ := hne i0 0 hL
            have hx0' : x0 ∈ Ωₛ i0 := (mem_filter.mp hx0).1
            have hcard : #I' < k := lt_of_lt_of_le (card_lt_card hI') (by simpa using card_le_univ I)
            have := ev_c hw0 hw1 hL We_levels I I' hi0 hi0' hx0' (K := k+3)
              (Nmax := Tg b m η I (k*L + (k+3))) (hT I hI) (hM I)
              (fun σ hσ => (hT I hI).monotone (by omega))
              (fun f hf => hvis f hf I' hne' hcard _)
            apply le_trans _ this
            apply sum_le_sum_of_subset_of_nonneg _ (fun f _ _ => Wt_nonneg hw0 f)
            intro f hf
            simp only [mem_filter] at hf ⊢
            exact ⟨hf.1, hf.2.2⟩
          · rw [sum_eq_zero]
            · positivity
            · intro f hf
              simp only [mem_filter] at hf
              exact absurd hf.2.1 hne'
      _ ≤ _ := by
          rw [sum_const, nsmul_eq_mul]
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          have h1 : #I.ssubsets ≤ #I.powerset :=
            card_le_card (fun t ht => mem_powerset.mpr (mem_ssubsets.mp ht).1)
          rw [card_powerset] at h1
          have : #I ≤ k := by simpa using card_le_univ I
          have h2 : 2^#I ≤ 2^k := Nat.pow_le_pow_right (by decide) this
          exact_mod_cast h1.trans h2
  have hD : ∀ I : Finset (Fin k), I.Nonempty →
      ∑ f ∈ (Fintype.piFinset Ωₛ).filter (badD b m η I), Wt wₛ f ≤ 398 * ((k*L : ℕ) / 2^K0) := by
    intro I hI
    rw [sum_filter_congr' (p := badD b m η I) (q := fun f => ∃ v ∈ Slow (sI b I), ∃ n, n <
      Tg b m η I (sig lvₛ I f + (k+3)) ∧ a n = prodI I f ∧ a (n+1) = v) (fun f => Iff.rfl)]
    apply (sum_exists_le hw0 (Slow (sI b I)) _).trans
    calc _ ≤ ∑ v ∈ Slow (sI b I), ((k*L : ℕ) / 2^K0 : ℝ) := by
          apply sum_le_sum
          intro v hv
          exact ev_d hw0 hw1 I (hinj I) (K := k+3) (Tg b m η I) (hM I) (hwB I)
            (hVD I hI · · v hv) (hVs I hI)
      _ ≤ _ := by
          rw [sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast Slow_card _) (by positivity)
  have hB' : ∀ i, ∑ f ∈ (Fintype.piFinset Ωₛ).filter (badB' b N0 i), Wt wₛ f ≤
      398 * (L / 2^K0) := by
    intro i
    rw [sum_filter_congr' (p := badB' b N0 i) (q := fun f => ∃ v ∈ Dset (sI b univ),
      (∀ d ∈ v.divisors, 3 ≤ d → d < v → Phi d (sI b univ) < b i) ∧
      ¬ ∃ n, n+1 < N0 ∧ a n = v ∧ a (n+1) = f i) (fun f => Iff.rfl)]
    apply (sum_exists_le hw0 (Dset (sI b univ)) _).trans
    calc _ ≤ ∑ v ∈ Dset (sI b univ), ((L : ℕ) / 2^K0 : ℝ) := by
          apply sum_le_sum
          intro v hv
          by_cases hcond : ∀ d ∈ v.divisors, 3 ≤ d → d < v → Phi d (sI b univ) < b i
          · have hv3 : 2 < v := by
              have := (mem_filter.mp hv).1; rw [mem_Icc] at this; omega
            have hsig : ∀ f ∈ Fintype.piFinset Ωₛ, sig lvₛ {i} f < L := by
              intro f hf
              unfold sig; rw [sum_singleton]
              exact (mem_win (Fintype.mem_piFinset.mp hf i)).2.2
            have := ev_b hw0 hw1 {i} (hinj {i}) (K := 0)
              (E := fun σ => ⌈(sI b {i} + σ*η)*m⌉₊) (fun _ => N0) hv3 hsig (hwB {i})
              (fun f hf => by
                have hfi := Fintype.mem_piFinset.mp hf i
                have hp := (hpr i (f i) hfi)
                have h1 := prodI_le hm hη {i} hf
                simp only [prodI, prod_singleton, sI, sig, sum_singleton] at h1 ⊢
                refine ⟨hp.one_lt.le, h1.trans ?_⟩
                apply le_trans _ ((hdel' i v hv).trans (single_le_sum (fun d _ => Nat.zero_le _)
                  (Nat.mem_divisors_self v (by omega))))
                apply Nat.pow_le_pow_right (by decide)
                have hl := (mem_win hfi).2.2
                have hk1 : 1 ≤ k := hk
                have : ⌈(b i + ((lvₛ i (f i) : ℝ) + k) * η) * m⌉₊ ≤
                    ⌈(b i + ((L : ℝ) + k) * η) * m⌉₊ := by
                  apply Nat.ceil_mono
                  have h0 : (lvₛ i (f i) : ℝ) ≤ L := by exact_mod_cast hl.le
                  have hm' : (0:ℝ) ≤ m := by positivity
                  have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h0 hη.le) hm'
                  nlinarith
                have hk' : #({i} : Finset (Fin k)) = 1 := card_singleton i
                omega)
              (fun σ _ => hV' i v hv hcond)
              (fun σ _ => (hVs' i v hv hcond).trans (by
                apply Nat.ceil_mono
                rw [show sI b {i} = b i from sum_singleton _ _]
                have hm' : (0:ℝ) ≤ m := by positivity
                have : (0:ℝ) ≤ σ * η * m := by positivity
                nlinarith))
            apply le_trans _ this
            apply sum_le_sum_of_subset_of_nonneg _ (fun f _ _ => Wt_nonneg hw0 f)
            intro f hf
            simp only [mem_filter] at hf ⊢
            refine ⟨hf.1, ?_⟩
            have h2 := hf.2.2
            simpa [prodI] using h2
          · rw [sum_eq_zero]
            · positivity
            · intro f hf
              simp only [mem_filter] at hf
              exact absurd hf.2.1 hcond
      _ ≤ _ := by
          rw [sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast Dset_card _) (by positivity)
  -- all together
  let bad : (Fin k → ℕ) → Prop := fun f =>
    (∃ I ∈ univ.filter (fun I : Finset (Fin k) => I.Nonempty),
      (badA b m η I f ∨ badB b m η I f) ∨ (badC b m η I f ∨ badD b m η I f)) ∨
    (∃ i ∈ (univ : Finset (Fin k)), badB' b N0 i f)
  have htot : ∑ f ∈ (Fintype.piFinset Ωₛ).filter bad, Wt wₛ f < 1 := by
    apply lt_of_le_of_lt (sum_or_le (Ω := Om b L m η) hw0 _ _)
    have h1 := sum_exists_le (Ω := Om b L m η) hw0 (univ.filter (fun I : Finset (Fin k) => I.Nonempty))
      (fun I f => (badA b m η I f ∨ badB b m η I f) ∨ (badC b m η I f ∨ badD b m η I f))
    have h2 := sum_exists_le (Ω := Om b L m η) hw0 (univ : Finset (Fin k)) (fun i f => badB' b N0 i f)
    have h3 : ∀ I ∈ univ.filter (fun I : Finset (Fin k) => I.Nonempty),
        ∑ f ∈ (Fintype.piFinset Ωₛ).filter
          (fun f => (badA b m η I f ∨ badB b m η I f) ∨ (badC b m η I f ∨ badD b m η I f)),
          Wt wₛ f ≤ 797 * ((k*L : ℕ) / 2^K0) + 2^k * ((99 * (k+3) : ℕ) / L) := by
      intro I hI
      have hI' := (mem_filter.mp hI).2
      apply (sum_or_le (Ω := Om b L m η) hw0 _ _).trans
      have := add_le_add (sum_or_le (Ω := Om b L m η) hw0 (badA b m η I) (badB b m η I))
        (sum_or_le (Ω := Om b L m η) hw0 (badC b m η I) (badD b m η I))
      apply this.trans
      have := add_le_add (add_le_add (hA I hI') (hB I hI')) (add_le_add (hC I hI') (hD I hI'))
      apply this.trans
      apply le_of_eq; ring
    have h4 : ∑ I ∈ univ.filter (fun I : Finset (Fin k) => I.Nonempty),
        (797 * ((k*L : ℕ) / 2^K0) + 2^k * ((99 * (k+3) : ℕ) / L) : ℝ) ≤
        2^k * (797 * ((k*L : ℕ) / 2^K0) + 2^k * ((99 * (k+3) : ℕ) / L)) := by
      rw [sum_const, nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      have : #(univ.filter (fun I : Finset (Fin k) => I.Nonempty)) ≤ 2^k := by
        apply (card_filter_le _ _).trans
        simp
      exact_mod_cast this
    have h5 : ∑ i ∈ (univ : Finset (Fin k)), ∑ f ∈ (Fintype.piFinset Ωₛ).filter (badB' b N0 i),
        Wt wₛ f ≤ k * (398 * (L / 2^K0)) := by
      calc _ ≤ ∑ _i ∈ (univ : Finset (Fin k)), (398 * (L / 2^K0) : ℝ) := sum_le_sum fun i _ => hB' i
        _ = _ := by simp
    have hfin : (2:ℝ)^k * (797 * ((k*L : ℕ) / 2^K0) + 2^k * ((99 * (k+3) : ℕ) / L)) +
        k * (398 * (L / 2^K0)) < 1 := by
      push_cast
      have e1 : (2:ℝ)^k * (797 * (k*L / 2^K0)) + k * (398 * (L / 2^K0)) =
          (2^k * 797 * (k*L) + k * 398 * L) / 2^K0 := by ring
      have e2 : (2:ℝ)^k * (2^k * (99 * (k+3) / L)) = (4:ℝ)^k * 99 * (k+3) / L := by
        rw [show (4:ℝ)^k = 2^k * 2^k by rw [← mul_pow]; norm_num]; ring
      have h6 : (2^k * 797 * (k*L) + k * 398 * L : ℝ) / 2^K0 ≤ 1/4 := by
        rw [div_le_iff₀ hK0pos]; linarith
      have h7 : (4:ℝ)^k * 99 * (k+3) / L ≤ 1/4 := by
        rw [div_le_iff₀ hLpos]; linarith
      nlinarith
    calc _ ≤ _ := add_le_add h1 h2
      _ ≤ _ := add_le_add ((sum_le_sum h3).trans h4) h5
      _ < 1 := hfin
  obtain ⟨f, hf, hgood⟩ := exists_good hw1 bad htot
  refine ⟨f, hf, fun I hI => ?_, fun i hi => hgood (Or.inr ⟨i, mem_univ i, hi⟩)⟩
  refine ⟨fun h => hgood (Or.inl ⟨I, mem_filter.mpr ⟨mem_univ I, hI⟩, Or.inl (Or.inl h)⟩),
    fun h => hgood (Or.inl ⟨I, mem_filter.mpr ⟨mem_univ I, hI⟩, Or.inl (Or.inr h)⟩),
    fun h => hgood (Or.inl ⟨I, mem_filter.mpr ⟨mem_univ I, hI⟩, Or.inr (Or.inl h)⟩),
    fun h => hgood (Or.inl ⟨I, mem_filter.mpr ⟨mem_univ I, hI⟩, Or.inr (Or.inr h)⟩)⟩

end A124056Seven

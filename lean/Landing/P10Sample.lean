import Landing.P10Params
import Landing.P9SampleMain

/-!
# One sample avoids all bad events, for a family of sub-products

Part of the Lean proof that 10 occurs infinitely often in A124056 (modules P10Fast to P10Final): notes/12_ten.md
of the repository factor-counting-sequence. It uses the lemmas of `Landing.P7Port`, which are adapted from pull
request lefttosolve2/open-math-agents#281431 by @Valdemar1703 (credits there), and those of `Landing.P8Fast` to
`Landing.P9Final`. The comparison of time intervals with sizes of primes and the forced consecutive outputs of a
product of primes come from the argument of @Valdemar1703 for 7.

As `sample_exists` (P9SampleMain), with these changes:
* the events (a), (b), (c) are asked only for the sub-products `I` of a family `F`
  (members have at most three elements, so the proper sub-products are primes and pairs);
* (d) becomes `badDx J I`: for `I, J ∈ F`, the product `P_I` outputs, before the end `Tg J (kL + k + 3)`
  of all windows of `J`, a value `v` that is slow at `s_J` with `φ_v(s_J) < s_I`;
* (b′) becomes `badBx J i`: for `J ∈ F` with at least two elements and `i ∈ J`, some `v ∈ D(s_J)`
  whose proper divisors `d ≥ 3` have `φ_d(s_J) < b_i` has not output `f i` before `Tg J 0`.
The weights add up to at most
`4^k · 99 (k+3) / L + (2^k · 399 kL + 4^k · 398 kL + 2^k · 398 kL) / 2^K0`.
-/
open Finset

namespace A124056Seven

section
variable {k : ℕ} (b : Fin k → ℝ) (L m : ℕ) (η : ℝ)

/-- (d), extended -/
def badDx (J I : Finset (Fin k)) (f : Fin k → ℕ) : Prop :=
  ∃ v ∈ Slow (sI b J), Phi v (sI b J) < sI b I ∧ ∃ n, n < Tg b m η J (k*L + (k+3)) ∧
    a n = prodI I f ∧ a (n+1) = v

/-- (b′), extended -/
def badBx (J : Finset (Fin k)) (i : Fin k) (f : Fin k → ℕ) : Prop :=
  ∃ v ∈ Dset (sI b J), (∀ d ∈ v.divisors, 3 ≤ d → d < v → Phi d (sI b J) < b i) ∧
    ¬ ∃ n, n+1 < Tg b m η J 0 ∧ a n = v ∧ a (n+1) = f i
end

variable {k : ℕ} {b : Fin k → ℝ} {L m : ℕ} {η : ℝ}

local notation "Ωₛ" => Om b L m η
local notation "wₛ" => We b L m η
local notation "lvₛ" => Lv b m η

theorem sample_exists' (hk : 0 < k) (hm : 0 < m) (hη : 0 < η) (hL : 0 < L) {g K0 : ℕ}
    (F : Finset (Finset (Fin k)))
    (hne : ∀ i, ∀ l < L, (levset m L (b i) η l).Nonempty)
    (hwt : ∀ i, ∀ p ∈ Om b L m η i, We b L m η i p * 2^(Nat.log 2 p) ≤ 2^(g+1))
    (hdisj : ∀ i j, i ≠ j → Disjoint (Om b L m η i) (Om b L m η j))
    (U V : Finset (Fin k) → ℕ → ℕ)
    (hT : ∀ I ∈ F, StrictMono (Tg b m η I))
    (hU : ∀ I ∈ F, ∀ σ < k*L, ∀ v ∈ Icc 1 999, C (Tg b m η I σ + 1) v ≤ 2^(U I σ))
    (hUs : ∀ I ∈ F, ∀ σ < k*L, U I σ + k*(g+1) + 10 + K0 ≤ ⌈(sI b I + σ*η)*m⌉₊)
    (hdel : ∀ I ∈ F, ∀ σ < k*L, ∀ v ∈ Dset (sI b I),
      2^(⌈(sI b I + (σ + k)*η)*m⌉₊ + k) ≤ C (Tg b m η I (σ + (k+3))) v)
    (hV : ∀ I ∈ F, ∀ σ < k*L, ∀ v ∈ Dset (sI b I),
      (∑ d ∈ v.divisors.erase v, C (Tg b m η I (σ + (k+3))) d) + 1 ≤ 2^(V I σ))
    (hVD : ∀ I ∈ F, ∀ J ∈ F, ∀ σ < k*L, ∀ v ∈ Slow (sI b J), Phi v (sI b J) < sI b I →
      C (Tg b m η J (k*L + (k+3)) + 1) v ≤ 2^(V I σ))
    (hVs : ∀ I ∈ F, ∀ σ < k*L, V I σ + k*(g+1) + K0 ≤ ⌈(sI b I + σ*η)*m⌉₊)
    (hvis : ∀ f ∈ Fintype.piFinset (Om b L m η), ∀ I' : Finset (Fin k), I'.Nonempty → #I' ≤ 2 →
      ∀ N, C N (prodI I' f) ≤ 99)
    (hF3 : ∀ I ∈ F, #I ≤ 3)
    (hfirst : ∀ f ∈ Fintype.piFinset (Om b L m η), ∀ I ∈ F,
      ∀ n, a n = prodI I f → C n (prodI I f) = 0 → 1 ≤ a (n+1) ∧ a (n+1) ≤ 999)
    (W' : Finset (Fin k) → Fin k → ℕ)
    (hdel' : ∀ J ∈ F, 2 ≤ #J → ∀ i ∈ J, ∀ v ∈ Dset (sI b J),
      2^(⌈(b i + (L + k)*η)*m⌉₊ + k) ≤ C (Tg b m η J 0) v)
    (hV' : ∀ J ∈ F, 2 ≤ #J → ∀ i ∈ J, ∀ v ∈ Dset (sI b J),
      (∀ d ∈ v.divisors, 3 ≤ d → d < v → Phi d (sI b J) < b i) →
      (∑ d ∈ v.divisors.erase v, C (Tg b m η J 0) d) + 1 ≤ 2^(W' J i))
    (hVs' : ∀ J ∈ F, 2 ≤ #J → ∀ i ∈ J, W' J i + k*(g+1) + K0 ≤ ⌈b i * m⌉₊)
    (hLbig : 4^k * 99 * (k+3) * 4 ≤ L)
    (hK0 : 4 * (2^k * 399 * (k*L) + 4^k * 398 * (k*L) + 2^k * 398 * (k*L)) ≤ 2^K0) :
    ∃ f ∈ Fintype.piFinset (Om b L m η),
      (∀ I ∈ F, ¬ badA b m η I f ∧ ¬ badB b m η I f ∧ ¬ badC b m η I f) ∧
      (∀ I ∈ F, ∀ J ∈ F, ¬ badDx b L m η J I f) ∧
      (∀ J ∈ F, 2 ≤ #J → ∀ i ∈ J, ¬ badBx b m η J i f) := by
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
  have hK0R : (4:ℝ) * (2^k * 399 * (k*L) + 4^k * 398 * (k*L) + 2^k * 398 * (k*L)) ≤ 2^K0 := by
    exact_mod_cast hK0
  have hLR : (4:ℝ)^k * 99 * (k+3) * 4 ≤ L := by exact_mod_cast hLbig
  have hLpos : (0:ℝ) < L := by exact_mod_cast hL
  have hK0pos : (0:ℝ) < 2^K0 := by positivity
  have hFc : #F ≤ 2^k := by
    have := card_le_univ F
    simpa using this
  have hFcR : (#F : ℝ) ≤ 2^k := by exact_mod_cast hFc
  -- the bound for each sub-product
  have hA : ∀ I ∈ F,
      ∑ f ∈ (Fintype.piFinset Ωₛ).filter (badA b m η I), Wt wₛ f ≤ (k*L : ℕ) / 2^K0 := by
    intro I hI
    have := ev_a hw0 hw1 I (hinj I) (Tg b m η I) (hM I) (hwB I) (hU I hI) (hfirst · · I hI)
      (hUs I hI)
    rw [sum_filter_congr' (p := badA b m η I) (q := fun f => 0 < C (Tg b m η I (sig lvₛ I f)) (prodI I f))
      (fun f => Iff.rfl)]
    exact this
  have hB : ∀ I ∈ F,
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
  have hC : ∀ I ∈ F,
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
            have hcard : #I' ≤ 2 := by have := card_lt_card hI'; have := hF3 I hI; omega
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
  have hD : ∀ I ∈ F, ∀ J ∈ F,
      ∑ f ∈ (Fintype.piFinset Ωₛ).filter (badDx b L m η J I), Wt wₛ f ≤
        398 * ((k*L : ℕ) / 2^K0) := by
    intro I hI J hJ
    rw [sum_filter_congr' (p := badDx b L m η J I) (q := fun f => ∃ v ∈ Slow (sI b J),
      Phi v (sI b J) < sI b I ∧ ∃ n, n < Tg b m η J (k*L + (k+3)) ∧ a n = prodI I f ∧
        a (n+1) = v) (fun f => Iff.rfl)]
    apply (sum_exists_le hw0 (Slow (sI b J)) _).trans
    calc _ ≤ ∑ v ∈ Slow (sI b J), ((k*L : ℕ) / 2^K0 : ℝ) := by
          apply sum_le_sum
          intro v hv
          by_cases hlt : Phi v (sI b J) < sI b I
          · have := ev_d hw0 hw1 I (hinj I) (K := 0) (v := v)
              (fun _ => Tg b m η J (k*L + (k+3))) (hM I) (hwB I)
              (fun σ hσ => hVD I hI J hJ σ hσ v hv hlt) (hVs I hI)
            apply le_trans _ this
            apply sum_le_sum_of_subset_of_nonneg _ (fun f _ _ => Wt_nonneg hw0 f)
            intro f hf
            simp only [mem_filter] at hf ⊢
            exact ⟨hf.1, hf.2.2⟩
          · rw [sum_eq_zero]
            · positivity
            · intro f hf
              simp only [mem_filter] at hf
              exact absurd hf.2.1 hlt
      _ ≤ _ := by
          rw [sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast Slow_card _) (by positivity)
  have hB' : ∀ J ∈ F, 2 ≤ #J → ∀ i ∈ J, ∑ f ∈ (Fintype.piFinset Ωₛ).filter (badBx b m η J i),
      Wt wₛ f ≤ 398 * (L / 2^K0) := by
    intro J hJ hJ2 i hi
    rw [sum_filter_congr' (p := badBx b m η J i) (q := fun f => ∃ v ∈ Dset (sI b J),
      (∀ d ∈ v.divisors, 3 ≤ d → d < v → Phi d (sI b J) < b i) ∧
      ¬ ∃ n, n+1 < Tg b m η J 0 ∧ a n = v ∧ a (n+1) = f i) (fun f => Iff.rfl)]
    apply (sum_exists_le hw0 (Dset (sI b J)) _).trans
    calc _ ≤ ∑ v ∈ Dset (sI b J), ((L : ℕ) / 2^K0 : ℝ) := by
          apply sum_le_sum
          intro v hv
          by_cases hcond : ∀ d ∈ v.divisors, 3 ≤ d → d < v → Phi d (sI b J) < b i
          · have hv3 : 2 < v := by
              have := (mem_filter.mp hv).1; rw [mem_Icc] at this; omega
            have hsig : ∀ f ∈ Fintype.piFinset Ωₛ, sig lvₛ {i} f < L := by
              intro f hf
              unfold sig; rw [sum_singleton]
              exact (mem_win (Fintype.mem_piFinset.mp hf i)).2.2
            have := ev_b hw0 hw1 {i} (hinj {i}) (K := 0)
              (E := fun σ => ⌈(sI b {i} + σ*η)*m⌉₊) (fun _ => Tg b m η J 0) hv3 hsig (hwB {i})
              (fun f hf => by
                have hfi := Fintype.mem_piFinset.mp hf i
                have hp := (hpr i (f i) hfi)
                have h1 := prodI_le hm hη {i} hf
                simp only [prodI, prod_singleton, sI, sig, sum_singleton] at h1 ⊢
                refine ⟨hp.one_lt.le, h1.trans ?_⟩
                apply le_trans _ ((hdel' J hJ hJ2 i hi v hv).trans (single_le_sum
                  (fun d _ => Nat.zero_le _) (Nat.mem_divisors_self v (by omega))))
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
              (fun σ _ => hV' J hJ hJ2 i hi v hv hcond)
              (fun σ _ => (hVs' J hJ hJ2 i hi).trans (by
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
  let FJ : Finset (Finset (Fin k) × Fin k) := (F.filter (fun J => 2 ≤ #J)).biUnion
    (fun J => J.image (fun i => (J, i)))
  have hFJc : #FJ ≤ 2^k * k := by
    apply (card_biUnion_le).trans
    calc _ ≤ ∑ _J ∈ F.filter (fun J => 2 ≤ #J), k := by
          apply sum_le_sum
          intro J _
          exact card_image_le.trans (by simpa using card_le_univ J)
      _ ≤ _ := by
          rw [sum_const, smul_eq_mul]
          exact Nat.mul_le_mul_right _ ((card_filter_le _ _).trans hFc)
  have hFJcR : (#FJ : ℝ) ≤ 2^k * k := by exact_mod_cast hFJc
  let bad : (Fin k → ℕ) → Prop := fun f =>
    ((∃ I ∈ F, (badA b m η I f ∨ badB b m η I f) ∨ badC b m η I f) ∨
      (∃ p ∈ F ×ˢ F, badDx b L m η p.2 p.1 f)) ∨
    (∃ p ∈ FJ, badBx b m η p.1 p.2 f)
  have htot : ∑ f ∈ (Fintype.piFinset Ωₛ).filter bad, Wt wₛ f < 1 := by
    apply lt_of_le_of_lt (sum_or_le (Ω := Om b L m η) hw0 _ _)
    have h0 := sum_or_le (Ω := Om b L m η) hw0
      (fun f => ∃ I ∈ F, (badA b m η I f ∨ badB b m η I f) ∨ badC b m η I f)
      (fun f => ∃ p ∈ F ×ˢ F, badDx b L m η p.2 p.1 f)
    have h1 := sum_exists_le (Ω := Om b L m η) hw0 F
      (fun I f => (badA b m η I f ∨ badB b m η I f) ∨ badC b m η I f)
    have h1' := sum_exists_le (Ω := Om b L m η) hw0 (F ×ˢ F)
      (fun p f => badDx b L m η p.2 p.1 f)
    have h2 := sum_exists_le (Ω := Om b L m η) hw0 FJ (fun p f => badBx b m η p.1 p.2 f)
    have h3 : ∀ I ∈ F,
        ∑ f ∈ (Fintype.piFinset Ωₛ).filter
          (fun f => (badA b m η I f ∨ badB b m η I f) ∨ badC b m η I f),
          Wt wₛ f ≤ 399 * ((k*L : ℕ) / 2^K0) + 2^k * ((99 * (k+3) : ℕ) / L) := by
      intro I hI
      apply (sum_or_le (Ω := Om b L m η) hw0 _ _).trans
      have := add_le_add (sum_or_le (Ω := Om b L m η) hw0 (badA b m η I) (badB b m η I))
        (hC I hI)
      apply this.trans
      have := add_le_add (add_le_add (hA I hI) (hB I hI)) (le_refl (2^k * ((99 * (k+3) : ℕ) / L : ℝ)))
      apply this.trans
      apply le_of_eq; ring
    have h4 : ∑ I ∈ F, (399 * ((k*L : ℕ) / 2^K0) + 2^k * ((99 * (k+3) : ℕ) / L) : ℝ) ≤
        2^k * (399 * ((k*L : ℕ) / 2^K0) + 2^k * ((99 * (k+3) : ℕ) / L)) := by
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hFcR (by positivity)
    have h4' : ∑ p ∈ F ×ˢ F, ∑ f ∈ (Fintype.piFinset Ωₛ).filter (badDx b L m η p.2 p.1),
        Wt wₛ f ≤ 2^k * 2^k * (398 * ((k*L : ℕ) / 2^K0)) := by
      calc _ ≤ ∑ _p ∈ F ×ˢ F, (398 * ((k*L : ℕ) / 2^K0) : ℝ) := by
            apply sum_le_sum
            intro p hp
            obtain ⟨h1, h2⟩ := mem_product.mp hp
            exact hD p.1 h1 p.2 h2
        _ = #(F ×ˢ F) * (398 * ((k*L : ℕ) / 2^K0)) := by rw [sum_const, nsmul_eq_mul]
        _ ≤ _ := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            rw [card_product]; push_cast
            exact mul_le_mul hFcR hFcR (by positivity) (by positivity)
    have h5 : ∑ p ∈ FJ, ∑ f ∈ (Fintype.piFinset Ωₛ).filter (badBx b m η p.1 p.2),
        Wt wₛ f ≤ 2^k * k * (398 * (L / 2^K0)) := by
      calc _ ≤ ∑ _p ∈ FJ, (398 * (L / 2^K0) : ℝ) := by
            apply sum_le_sum
            intro p hp
            obtain ⟨J, hJ, hp'⟩ := mem_biUnion.mp hp
            obtain ⟨i, hi, rfl⟩ := mem_image.mp hp'
            obtain ⟨hJF, hJ2⟩ := mem_filter.mp hJ
            exact hB' J hJF hJ2 i hi
        _ = #FJ * (398 * (L / 2^K0)) := by rw [sum_const, nsmul_eq_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_right hFJcR (by positivity)
    have hfin : (2:ℝ)^k * (399 * ((k*L : ℕ) / 2^K0) + 2^k * ((99 * (k+3) : ℕ) / L)) +
        2^k * 2^k * (398 * ((k*L : ℕ) / 2^K0)) + 2^k * k * (398 * (L / 2^K0)) < 1 := by
      push_cast
      have e4 : (4:ℝ)^k = 2^k * 2^k := by rw [← mul_pow]; norm_num
      have e1 : (2:ℝ)^k * (399 * (k*L / 2^K0)) + 2^k * 2^k * (398 * (k*L / 2^K0)) +
          2^k * k * (398 * (L / 2^K0)) =
          (2^k * 399 * (k*L) + 4^k * 398 * (k*L) + 2^k * 398 * (k*L)) / 2^K0 := by
        rw [e4]; ring
      have e2 : (2:ℝ)^k * (2^k * (99 * (k+3) / L)) = (4:ℝ)^k * 99 * (k+3) / L := by
        rw [e4]; ring
      have h6 : (2^k * 399 * (k*L) + 4^k * 398 * (k*L) + 2^k * 398 * (k*L) : ℝ) / 2^K0 ≤ 1/4 := by
        rw [div_le_iff₀ hK0pos]; linarith
      have h7 : (4:ℝ)^k * 99 * (k+3) / L ≤ 1/4 := by
        rw [div_le_iff₀ hLpos]; linarith
      nlinarith
    calc _ ≤ _ := add_le_add (h0.trans (add_le_add h1 h1')) h2
      _ ≤ _ := add_le_add (add_le_add ((sum_le_sum h3).trans h4) h4') h5
      _ < 1 := hfin
  obtain ⟨f, hf, hgood⟩ := exists_good hw1 bad htot
  refine ⟨f, hf, fun I hI => ?_, fun I hI J hJ h =>
    hgood (Or.inl (Or.inr ⟨(I, J), mem_product.mpr ⟨hI, hJ⟩, h⟩)),
    fun J hJ hJ2 i hi h => hgood (Or.inr ⟨(J, i), mem_biUnion.mpr ⟨J, mem_filter.mpr ⟨hJ, hJ2⟩,
      mem_image.mpr ⟨i, hi, rfl⟩⟩, h⟩)⟩
  exact ⟨fun h => hgood (Or.inl (Or.inl ⟨I, hI, Or.inl (Or.inl h)⟩)),
    fun h => hgood (Or.inl (Or.inl ⟨I, hI, Or.inl (Or.inr h)⟩)),
    fun h => hgood (Or.inl (Or.inl ⟨I, hI, Or.inr h⟩))⟩

end A124056Seven

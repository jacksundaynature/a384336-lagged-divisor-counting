import Landing.P9Asym
import Landing.P9SampleMain
import Landing.P9Deter

/-!
# The picture at a good point (notes/11_nine.md, §3: Lemma 7 for `k = 2, 3`)

Part of the Lean proof that 9 occurs infinitely often in A124056 (modules P9Fast to P9Final): notes/11_nine.md
of the repository factor-counting-sequence. It uses the lemmas of `Landing.P7Port`, which are adapted from pull
request lefttosolve2/open-math-agents#281431 by @Valdemar1703 (credits there), and those of `Landing.P8Fast` to
`Landing.P8Final`. The comparison of time intervals with sizes of primes and the forced consecutive outputs of a
product of primes come from the argument of @Valdemar1703 for 7.

Let `b₁, …, b_k` (`k = 2, 3`) be different positive numbers whose partial sums are all good. Then
there are distinct large primes `f i` (`log₂ f i ≈ b_i m`) and, for every nonempty `I`, a window
`[A I, B I)` of positions such that, with `P_I = ∏_{i ∈ I} f i`:
* `P_I` has no visit before `A I` (Lemma 7 (a));
* every `v ∈ D(s_I)` outputs `P_I` before `B I` (b);
* no proper sub-product visits in `[A I, B I)` (c);
* no slow `v` is output by `P_I` before `B I` (d);
* `B I' ≤ A I` for `I' ⊂ I`;
* (for §5) every `v ∈ D(s)` whose proper divisors have `φ_d(s) < b_i` outputs `f i` before
  `N0 ≤ A univ`;
* (for §5) if `φ_7(s) < b_i`, then `C_{B univ}(7) + K7 ≤ f i`.

The parameters are chosen in the order `L`, `κ`, `ε₁`, `η` (`exists_params`), then `K0`, `ε₂`,
and finally `m` along the ultrafilter (`conv_all`, `ev_gw`).
-/
open Finset Filter

namespace A124056Seven

section
variable {k : ℕ} {b : Fin k → ℝ}

lemma sI_nonneg (hb : ∀ i, 0 ≤ b i) (I : Finset (Fin k)) : 0 ≤ sI b I :=
  sum_nonneg fun i _ => hb i

lemma sI_mono (hb : ∀ i, 0 ≤ b i) {I J : Finset (Fin k)} (h : I ⊆ J) : sI b I ≤ sI b J :=
  sum_le_sum_of_subset_of_nonneg h fun i _ _ => hb i

lemma sI_ge {c : ℝ} (hb : ∀ i, c ≤ b i) (hb0 : ∀ i, 0 ≤ b i) {I : Finset (Fin k)}
    (hI : I.Nonempty) : c ≤ sI b I := by
  obtain ⟨i, hi⟩ := hI
  exact (hb i).trans (single_le_sum (fun j _ => hb0 j) hi)

lemma sI_gap {c : ℝ} (hb : ∀ i, c ≤ b i) (hb0 : ∀ i, 0 ≤ b i) {I J : Finset (Fin k)}
    (h : I ⊂ J) : sI b I + c ≤ sI b J := by
  have e : sI b (J \ I) + sI b I = sI b J := sum_sdiff h.subset
  have hne : (J \ I).Nonempty := sdiff_nonempty.mpr (not_subset_of_ssubset h)
  have := sI_ge hb hb0 hne
  linarith

lemma sig_mono {lv : Fin k → ℕ → ℕ} {I J : Finset (Fin k)} (h : I ⊆ J) (f : Fin k → ℕ) :
    sig lv I f ≤ sig lv J f :=
  sum_le_sum_of_subset h

end

lemma C_one_le (n : ℕ) : C n 1 ≤ 2 :=
  (C_mono (Nat.le_add_right n 2) 1).trans (ones hC (by omega)).le

lemma C_two_le (n : ℕ) : C n 2 ≤ 1 :=
  (C_mono (Nat.le_add_right n 3) 2).trans (twos hC (by omega)).le

lemma win_range {m L : ℕ} {lo η : ℝ} (hm : 0 < m) (hη : 0 < η) {p : ℕ}
    (hp : p ∈ win m L lo η) : lo*m ≤ Nat.log 2 p ∧ (Nat.log 2 p : ℝ) < (lo + L*η)*m := by
  obtain ⟨-, h1, h2⟩ := mem_win hp
  refine ⟨h1, (lev_spec hm hη h1).2.trans_le ?_⟩
  have : ((lev m lo η p : ℝ) + 1) ≤ L := by exact_mod_cast h2
  have hm' : (0:ℝ) ≤ m := Nat.cast_nonneg m
  have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right this hη.le) hm'
  linarith

lemma small_div_le (n d E : ℕ) (hE : 1 ≤ E) (h1 : 1 ≤ d) (h3 : d < 3) : C n d ≤ 2^E := by
  have h2E : 2 ≤ 2^E := by
    calc 2 = 2^1 := rfl
      _ ≤ 2^E := Nat.pow_le_pow_right (by decide) hE
  interval_cases d
  · exact (C_one_le n).trans h2E
  · exact (C_two_le n).trans (by omega)

lemma proper_sum_le (n v E : ℕ) (hE : 1 ≤ E) (hv : v ≤ 400)
    (h : ∀ d ∈ v.divisors.erase v, 3 ≤ d → C n d ≤ 2^E) :
    (∑ d ∈ v.divisors.erase v, C n d) + 1 ≤ 2^(E+9) := by
  apply sum_proper_le hv
  intro d hd
  by_cases h3 : 3 ≤ d
  · exact h d hd h3
  · exact small_div_le n d E hE (Nat.pos_of_mem_divisors (mem_of_mem_erase hd)) (by omega)

set_option maxHeartbeats 4000000 in
theorem picture (h35 : ∀ d, 3 ≤ d → d ≤ 5 → {i : ℕ | a i = d}.Infinite)
    (h9 : {i : ℕ | a i = 9}.Finite)
    {k : ℕ} (hk : 2 ≤ k) (hk3 : k ≤ 3) (b : Fin k → ℝ) (hb0 : ∀ i, 0 < b i)
    (hbinj : Function.Injective b) (hgood : ∀ I : Finset (Fin k), I.Nonempty → Good (sI b I))
    (B0 K7 : ℕ) :
    ∃ (f : Fin k → ℕ) (A B : Finset (Fin k) → ℕ) (N0 : ℕ),
      (∀ i, (f i).Prime ∧ B0 ≤ f i) ∧ Function.Injective f ∧
      (∀ I : Finset (Fin k), I.Nonempty → C (A I) (prodI I f) = 0) ∧
      (∀ I : Finset (Fin k), I.Nonempty → ∀ v ∈ Dset (sI b I),
        ∃ n, n+1 < B I ∧ a n = v ∧ a (n+1) = prodI I f) ∧
      (∀ I : Finset (Fin k), I.Nonempty → ∀ I' ⊂ I, I'.Nonempty →
        ∀ n, A I ≤ n → n < B I → a n ≠ prodI I' f) ∧
      (∀ I : Finset (Fin k), I.Nonempty → ∀ v ∈ Slow (sI b I), ∀ n < B I,
        a n = prodI I f → a (n+1) ≠ v) ∧
      (∀ i, ∀ v ∈ Dset (sI b univ),
        (∀ d ∈ v.divisors, 3 ≤ d → d < v → Phi d (sI b univ) < b i) →
        ∃ n, n+1 < N0 ∧ a n = v ∧ a (n+1) = f i) ∧
      (∀ I : Finset (Fin k), I.Nonempty → ∀ I' ⊂ I, I'.Nonempty → B I' ≤ A I) ∧
      N0 ≤ A univ ∧
      (∀ i, Phi 7 (sI b univ) < b i → C (B univ) 7 + K7 ≤ f i) := by
  classical
  have hk0 : 0 < k := by omega
  set L : ℕ := 4^k * 99 * (k+3) * 4 with hLdef
  set J := k*L + (k+3) with hJdef
  set D : ℕ := J + 2 with hDdef
  have hL : 0 < L := by positivity
  obtain ⟨κ, ε₁, η, hκ, hε₁, hη, hκD, hε₁1, hslow, hgap, hnear, hbη, h4η, hdη, hb4⟩ :=
    exists_params hk b hb0 hbinj hgood L D
  set K0 : ℕ := 4 * (2^k * 797 * (k*L) + k * 398 * L) with hK0def
  have hK0 : K0 ≤ 2^K0 := Nat.lt_two_pow_self.le
  set ε₂ : ℝ := min (η/8) ε₁ with hε₂def
  have hε₂ : 0 < ε₂ := lt_min (by positivity) hε₁
  have hε₂η : ε₂ ≤ η/8 := min_le_left _ _
  have hε₂ε : ε₂ ≤ ε₁ := min_le_right _ _
  set s := sI b univ with hsdef
  have hb0' : ∀ i, 0 ≤ b i := fun i => (hb0 i).le
  set X : Finset ℝ := (univ : Finset (Finset (Fin k))).biUnion
    (fun I => (range (J+1)).image (fun j : ℕ => sI b I + ((j:ℝ) - 1) * η)) with hXdef
  set dd : ℕ := ⌈40/η⌉₊ + 1 with hdddef
  obtain ⟨Kd, hKd⟩ := upper_lin 999 dd
  obtain ⟨B6, hB6⟩ := prime_le6 h9
  obtain ⟨B99, hB99⟩ := pair99 h35 h9
  set Bb := B0 + B6 + B99 + 3 with hBbdef
  have hev := (conv_all X (Icc 3 400) hε₂).and (eventually_UF ((eventually_gt_atTop 0).and
    ((ev_gw (c := η/2) (by positivity) (Kd + 17 + K0 + k) (k+1)).and
     (ev_gw (c := ε₁) hε₁ (11 + k + K0 + K7 + Bb) k))))
  obtain ⟨m, hconv, hm, hE2, hE3⟩ := hev.exists
  set g := gw m with hgdef
  have hmR : (0:ℝ) < m := by exact_mod_cast hm
  have hm1 : (1:ℝ) ≤ m := by exact_mod_cast hm
  push_cast at hE2 hE3
  have hJR : (J:ℝ) = k*L + k + 3 := by rw [hJdef]; push_cast; ring
  have hDR : (D:ℝ) = k*L + k + 5 := by rw [hDdef]; push_cast; rw [hJR]; ring
  have hg0 : (0:ℝ) ≤ g := Nat.cast_nonneg _
  have hkg : (0:ℝ) ≤ k*g := by positivity
  have hK0R : (0:ℝ) ≤ K0 := Nat.cast_nonneg _
  have hKdR : (0:ℝ) ≤ Kd := Nat.cast_nonneg _
  have hK7R : (0:ℝ) ≤ K7 := Nat.cast_nonneg _
  have hBbR : (0:ℝ) ≤ Bb := Nat.cast_nonneg _
  have ekg : ((k:ℝ)+1)*g = k*g + g := by ring
  have ekg' : (k:ℝ)*(g+1) = k*g + k := by ring
  have hkR : (2:ℝ) ≤ k := by exact_mod_cast hk
  have hLR : (1:ℝ) ≤ L := by exact_mod_cast hL
  have hkLR : (L:ℝ) ≤ k*L := by nlinarith
  have hηm : (g:ℝ) + 4 ≤ η*m := by linarith
  have hηm2 : (k:ℝ) + 1 ≤ η*m/2 := by linarith
  have hε₁m : (11:ℝ) + k*(g+1) + K0 + K7 + Bb ≤ ε₁*m := by linarith
  -- the grid
  have hyX : ∀ I : Finset (Fin k), ∀ j ≤ J, sI b I + ((j:ℝ) - 1) * η ∈ X := fun I j hj =>
    mem_biUnion.mpr ⟨I, mem_univ _, mem_image.mpr ⟨j, mem_range.mpr (by omega), rfl⟩⟩
  have hsIη : ∀ I : Finset (Fin k), I.Nonempty → (D+3)*η ≤ sI b I :=
    fun I hI => sI_ge hbη hb0' hI
  have hsI4 : ∀ I : Finset (Fin k), sI b I ≤ s := fun I => sI_mono hb0' (subset_univ I)
  have hy0 : ∀ I : Finset (Fin k), I.Nonempty → ∀ j : ℕ, 0 ≤ sI b I + ((j:ℝ) - 1) * η := by
    intro I hI j
    have h1 := hsIη I hI
    have : (0:ℝ) ≤ j := Nat.cast_nonneg j
    have : (0:ℝ) ≤ D := Nat.cast_nonneg D
    nlinarith
  have hyd : ∀ I : Finset (Fin k), ∀ j ≤ J, |sI b I + ((j:ℝ) - 1) * η - sI b I| ≤ D * η := by
    intro I j hj
    have hjR : (j:ℝ) ≤ J := by exact_mod_cast hj
    have hj0 : (0:ℝ) ≤ j := Nat.cast_nonneg j
    rw [show sI b I + ((j:ℝ) - 1) * η - sI b I = ((j:ℝ) - 1) * η by ring, abs_mul,
      abs_of_pos hη]
    apply mul_le_mul_of_nonneg_right _ hη.le
    rw [abs_le]; constructor <;> linarith
  have hy4 : ∀ I : Finset (Fin k), ∀ j ≤ J, sI b I + ((j:ℝ) - 1) * η ≤ 4 := by
    intro I j hj
    have h1 := hsI4 I
    have hjR : (j:ℝ) ≤ J := by exact_mod_cast hj
    have : ((j:ℝ) - 1) * η ≤ (D+1)*η := mul_le_mul_of_nonneg_right (by linarith) hη.le
    linarith
  have hnear' : ∀ I : Finset (Fin k), I.Nonempty → ∀ j ≤ J, ∀ v ∈ Icc 3 400,
      Phi v (sI b I + ((j:ℝ) - 1) * η) ≤ Phi v (sI b I) + ε₁ ∧
      (Fast v (sI b I) → sI b I + ((j:ℝ) - 1) * η - η/4 ≤ Phi v (sI b I + ((j:ℝ) - 1) * η)) := by
    intro I hI j hj v hv
    have hd := hyd I j hj
    obtain ⟨h1, h2⟩ := hnear I hI _ (by linarith) v hv
    refine ⟨h1, fun hf => le_trans ?_ (h2 hf)⟩
    have : κ * |sI b I + ((j:ℝ) - 1) * η - sI b I| ≤ η/4 := by
      calc κ * |sI b I + ((j:ℝ) - 1) * η - sI b I| ≤ κ * (D*η) :=
            mul_le_mul_of_nonneg_left hd hκ.le
        _ ≤ κ * ((D+1)*η) := by gcongr; linarith
        _ = (κ*(D+1))*η := by ring
        _ ≤ (1/4)*η := mul_le_mul_of_nonneg_right hκD hη.le
        _ = η/4 := by ring
    linarith
  have hconv' : ∀ I : Finset (Fin k), ∀ j ≤ J, ∀ v ∈ Icc 3 400,
      |psi m v (sI b I + ((j:ℝ) - 1) * η) - Phi v (sI b I + ((j:ℝ) - 1) * η)| < ε₂ :=
    fun I j hj v hv => hconv _ (hyX I j hj) v hv
  have hPhi_le : ∀ I : Finset (Fin k), I.Nonempty → ∀ j ≤ J, ∀ v ∈ Icc 3 400,
      Phi v (sI b I + ((j:ℝ) - 1) * η) ≤ 4 := by
    intro I hI j hj v hv
    have := mem_Icc.mp hv
    exact (Phi_le (by omega) this.2 (hy0 I hI j) (hy4 I j hj)).trans (hy4 I j hj)
  have hupper : ∀ I : Finset (Fin k), I.Nonempty → ∀ j ≤ J, ∀ v ∈ Icc 3 400, ∀ E : ℕ,
      (Phi v (sI b I + ((j:ℝ) - 1) * η) + ε₂) * m + 1 ≤ E → C (Tg b m η I j) v ≤ 2^E := by
    intro I hI j hj v hv E hE
    exact C_le_conv hm (hconv' I j hj v hv) (by linarith [hPhi_le I hI j hj v hv]) hE
  have hlower : ∀ I : Finset (Fin k), I.Nonempty → ∀ j ≤ J, ∀ v ∈ Icc 3 400, ∀ E : ℕ, 1 ≤ E →
      (E:ℝ) ≤ (Phi v (sI b I + ((j:ℝ) - 1) * η) - ε₂) * m → 2^E ≤ C (Tg b m η I j) v :=
    fun I hI j hj v hv E h1 hE => C_ge_conv hm (hconv' I j hj v hv) h1 hE
  have hslowC : ∀ I : Finset (Fin k), I.Nonempty → ∀ j ≤ J, ∀ d ∈ Icc 3 400,
      Phi d (sI b I) < sI b I → C (Tg b m η I j) d ≤ 2^(⌈(sI b I - 2*ε₁)*m⌉₊ + 1) := by
    intro I hI j hj d hd hlt
    have hsl := hslow I hI d (by unfold Slow; exact mem_filter.mpr ⟨hd, hlt⟩)
    have hn := (hnear' I hI j hj d hd).1
    apply hupper I hI j hj d hd
    have := Nat.le_ceil ((sI b I - 2*ε₁)*m)
    push_cast
    nlinarith
  have hsI_lt4 : ∀ I : Finset (Fin k), I.Nonempty → sI b I < 4 := fun I hI => (hgood I hI).2.1
  have hsI_ε : ∀ I : Finset (Fin k), I.Nonempty → 4*ε₁ ≤ sI b I := fun I hI => sI_ge hb4 hb0' hI
  -- the windows
  have hbs : ∀ i, b i ≤ s := fun i => single_le_sum (fun j _ => hb0' j) (mem_univ i)
  have hbig : ∀ i, ∀ p ∈ Om b L m η i, p.Prime ∧ Bb ≤ p ∧ 2^⌈b i * m⌉₊ ≤ p := by
    intro i p hp
    obtain ⟨hpr, h1, -⟩ := mem_win hp
    have h2 := prime_big hpr h1
    refine ⟨hpr, ?_, h2⟩
    have h3 : (Bb:ℝ) ≤ b i * m := by nlinarith [hb4 i]
    have h4 : Bb ≤ ⌈b i * m⌉₊ := by
      have := Nat.le_ceil (b i * m)
      exact_mod_cast h3.trans this
    exact h4.trans ((Nat.lt_two_pow_self).le.trans h2)
  have hdisj : ∀ i j, i ≠ j → Disjoint (Om b L m η i) (Om b L m η j) := by
    intro i j hij
    rw [disjoint_left]
    intro p hpi hpj
    obtain ⟨h1, h2⟩ := win_range hm hη hpi
    obtain ⟨h3, h4⟩ := win_range hm hη hpj
    have h5 : |b i - b j| < L*η := by
      rw [abs_sub_lt_iff]
      constructor
      · have : (b i - b j) * m < (L*η) * m := by nlinarith
        exact lt_of_mul_lt_mul_right this hmR.le
      · have : (b j - b i) * m < (L*η) * m := by nlinarith
        exact lt_of_mul_lt_mul_right this hmR.le
    have := hdη i j hij
    nlinarith
  have hg : ∀ i, ∀ l < L, 4*Nat.sqrt (⌈(b i + (l+1)*η)*m⌉₊ - 1) + 10 ≤ g := by
    intro i l hl
    have hlR : (l:ℝ) + 1 ≤ L := by exact_mod_cast hl
    have h1 : (b i + (l+1)*η)*m ≤ ((5*m+5 : ℕ) : ℝ) := by
      push_cast
      have : b i + (l+1)*η ≤ 4 := by nlinarith [hbs i]
      nlinarith
    have h2 : ⌈(b i + (l+1)*η)*m⌉₊ - 1 ≤ 5*m+5 := by
      have := Nat.ceil_le.mpr h1; omega
    have := Nat.sqrt_le_sqrt h2
    simp only [hgdef, gw]
    omega
  have hgapw : ∀ i, ∀ l < L, ⌈(b i + l*η)*m⌉₊ + g + 3 ≤ ⌈(b i + (l+1)*η)*m⌉₊ := by
    intro i l hl
    have : ⌈(b i + l*η)*m⌉₊ + (g + 3) ≤ ⌈(b i + (l+1)*η)*m⌉₊ := by
      apply ceil_add_le (mul_nonneg (add_nonneg (hb0' i) (by positivity)) (Nat.cast_nonneg _))
      push_cast
      nlinarith
    omega
  have hne : ∀ i, ∀ l < L, (levset m L (b i) η l).Nonempty :=
    fun i l hl => levset_ne hm hη hl (hg i l hl) (hgapw i l hl)
  have hwt : ∀ i, ∀ p ∈ Om b L m η i, We b L m η i p * 2^(Nat.log 2 p) ≤ 2^(g+1) :=
    fun i p hp => wt_mul_pow hm hη hL (hg i) (hgapw i) hp
  -- (a)
  set U : Finset (Fin k) → ℕ → ℕ := fun I σ => ⌈(sI b I + σ*η)*m⌉₊ - (k*(g+1) + 10 + K0)
    with hUdef
  have hcU : ∀ I : Finset (Fin k), I.Nonempty → ∀ σ : ℕ,
      (k*(g+1) + 10 + K0 : ℝ) + η*m/2 ≤ (sI b I + σ*η)*m := by
    intro I hI σ
    have h1 := hsIη I hI
    have : (0:ℝ) ≤ σ*η*m := by positivity
    have : (0:ℝ) ≤ D := Nat.cast_nonneg D
    nlinarith
  have hcU' : ∀ I : Finset (Fin k), I.Nonempty → ∀ σ : ℕ,
      k*(g+1) + 10 + K0 ≤ ⌈(sI b I + σ*η)*m⌉₊ := by
    intro I hI σ
    have h1 := hcU I hI σ
    have h2 := Nat.le_ceil ((sI b I + σ*η)*m)
    have : ((k*(g+1) + 10 + K0 : ℕ) : ℝ) ≤ ⌈(sI b I + σ*η)*m⌉₊ := by
      push_cast; nlinarith
    exact_mod_cast this
  have hT : ∀ I : Finset (Fin k), I.Nonempty → StrictMono (Tg b m η I) := by
    intro I hI
    apply strictMono_nat_of_lt_succ
    intro j
    apply time_strict (hy0 I hI j)
    push_cast
    nlinarith
  have hU : ∀ I : Finset (Fin k), I.Nonempty → ∀ σ < k*L, ∀ v ∈ Icc 1 999,
      C (Tg b m η I σ + 1) v ≤ 2^(U I σ) := by
    intro I hI σ hσ v hv
    have hj : σ ≤ J := by omega
    set x := sI b I + ((σ:ℝ) - 1) * η with hx
    set n := Tg b m η I σ
    have hK := hKd (n+1) v (mem_Icc.mp hv).1 (mem_Icc.mp hv).2
    have hls := log_succ_le n
    have htu : (Nat.log 2 (C n 3) : ℝ) < x * m + 1 := time_upper (hy0 I hI σ)
    have hx4 : x ≤ 4 := hy4 I σ hj
    have hx0 : 0 ≤ x := hy0 I hI σ
    have hddη : 40 ≤ (dd:ℝ) * η := by
      have h1 := Nat.le_ceil (40/η)
      have h2 : (40/η : ℝ) + 1 ≤ dd := by simp only [hdddef]; push_cast; linarith
      have h3 : 40/η * η = 40 := by field_simp
      nlinarith
    have hdd : (1:ℝ) ≤ dd := by simp only [hdddef]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) ⌈40/η⌉₊]
    have hKR : (dd:ℝ) * Nat.log 2 (C (n+1) v) ≤ (dd+1) * Nat.log 2 (C (n+1) 3) + Kd := by
      exact_mod_cast hK
    have hlsR : (Nat.log 2 (C (n+1) 3) : ℝ) ≤ Nat.log 2 (C n 3) + 1 := by exact_mod_cast hls
    set Lv := (Nat.log 2 (C (n+1) v) : ℝ)
    set L3 := (Nat.log 2 (C (n+1) 3) : ℝ)
    have hL3 : L3 ≤ x * m + 2 := by linarith
    have hL3' : L3 ≤ 4 * m + 2 := by nlinarith
    have hL30 : 0 ≤ L3 := Nat.cast_nonneg _
    have hKd0 : (0:ℝ) ≤ Kd := Nat.cast_nonneg _
    have hmain : (dd:ℝ) * Lv ≤ dd * (x * m + 2 + η*m/4 + Kd) := by
      have : (dd:ℝ) * Lv ≤ dd * L3 + L3 + Kd := by linarith
      have : L3 ≤ dd * (η*m/4) := by nlinarith
      have : (Kd:ℝ) ≤ dd * Kd := by nlinarith
      nlinarith
    have hLv : Lv ≤ x * m + 2 + η*m/4 + Kd := le_of_mul_le_mul_left hmain (by linarith)
    apply le_pow_of_log
    have hcast : ((U I σ : ℕ) : ℝ) = (⌈(sI b I + σ*η)*m⌉₊ : ℝ) - (k*(g+1) + 10 + K0) := by
      simp only [hUdef]
      rw [Nat.cast_sub (hcU' I hI σ)]; push_cast; ring
    rw [hcast]
    have h1 := Nat.le_ceil ((sI b I + σ*η)*m)
    have hxe : (sI b I + σ*η)*m = x*m + η*m := by rw [hx]; ring
    nlinarith
  have hUs : ∀ I : Finset (Fin k), I.Nonempty → ∀ σ < k*L,
      U I σ + k*(g+1) + 10 + K0 ≤ ⌈(sI b I + σ*η)*m⌉₊ := by
    intro I hI σ _
    have := hcU' I hI σ
    simp only [hUdef]; omega
  -- (b), (d)
  set V : Finset (Fin k) → ℕ → ℕ := fun I σ => ⌈(sI b I + σ*η)*m⌉₊ - (k*(g+1) + K0) with hVdef
  have hEV : ∀ I : Finset (Fin k), I.Nonempty → ∀ σ : ℕ,
      ⌈(sI b I - 2*ε₁)*m⌉₊ + 1 + 9 ≤ V I σ := by
    intro I hI σ
    have h1 : ⌈(sI b I - 2*ε₁)*m⌉₊ + (10 + k*(g+1) + K0) ≤ ⌈(sI b I + σ*η)*m⌉₊ := by
      apply ceil_add_le
      · have := hsI_ε I hI; nlinarith
      · have : (0:ℝ) ≤ σ*η*m := by positivity
        push_cast; nlinarith
    simp only [hVdef]; omega
  have hdel : ∀ I : Finset (Fin k), I.Nonempty → ∀ σ < k*L, ∀ v ∈ Dset (sI b I),
      2^(⌈(sI b I + (σ + k)*η)*m⌉₊ + k) ≤ C (Tg b m η I (σ + (k+3))) v := by
    intro I hI σ hσ v hv
    have hj : σ + (k+3) ≤ J := by omega
    obtain ⟨hvI, hvf, -⟩ := Dset_mem hv
    apply hlower I hI _ hj v hvI _ (by omega)
    have hf := (hnear' I hI _ hj v hvI).2 hvf
    have hz : 0 ≤ (sI b I + (σ + k)*η)*m :=
      mul_nonneg (add_nonneg (sI_nonneg hb0' I) (by positivity)) (Nat.cast_nonneg _)
    have h1 := Nat.ceil_lt_add_one hz
    have hcast : (((σ + (k+3) : ℕ) : ℝ) - 1) = σ + k + 2 := by push_cast; ring
    rw [hcast] at hf ⊢
    have key : sI b I + (σ + k)*η + 13/8*η ≤ Phi v (sI b I + ((σ:ℝ) + k + 2) * η) - ε₂ := by
      linarith
    have h2 := mul_le_mul_of_nonneg_right key (Nat.cast_nonneg m : (0:ℝ) ≤ m)
    rw [Nat.cast_add]
    linarith
  have hV : ∀ I : Finset (Fin k), I.Nonempty → ∀ σ < k*L, ∀ v ∈ Dset (sI b I),
      (∑ d ∈ v.divisors.erase v, C (Tg b m η I (σ + (k+3))) d) + 1 ≤ 2^(V I σ) := by
    intro I hI σ hσ v hv
    have hj : σ + (k+3) ≤ J := by omega
    obtain ⟨hvI, -, hvd⟩ := Dset_mem hv
    refine (proper_sum_le _ v _ (by omega) (mem_Icc.mp hvI).2 fun d hd h3 => ?_).trans
      (Nat.pow_le_pow_right (by decide) (hEV I hI σ))
    have hdv := mem_erase.mp hd
    have hdlt : d < v := lt_of_le_of_ne (Nat.divisor_le hdv.2) hdv.1
    have hdI : d ∈ Icc 3 400 := mem_Icc.mpr ⟨h3, by have := (mem_Icc.mp hvI).2; omega⟩
    have hnf := hvd d hdv.2 h3 hdlt
    have hle := Phi_le (v := d) (by omega) (by have := (mem_Icc.mp hvI).2; omega)
      (sI_nonneg hb0' I) (hsI_lt4 I hI).le
    exact hslowC I hI _ hj d hdI (lt_of_le_of_ne hle hnf)
  have hVD : ∀ I : Finset (Fin k), I.Nonempty → ∀ σ < k*L, ∀ v ∈ Slow (sI b I),
      C (Tg b m η I (σ + (k+3)) + 1) v ≤ 2^(V I σ) := by
    intro I hI σ hσ v hv
    have hj : σ + (k+3) ≤ J := by omega
    have hv' : v ∈ Icc 3 400 ∧ Phi v (sI b I) < sI b I := by
      unfold Slow at hv; exact mem_filter.mp hv
    have h1 := hslowC I hI _ hj v hv'.1 hv'.2
    have h2 := add_visit hC (Tg b m η I (σ + (k+3))) v
    have h3 := hEV I hI σ
    have h4 : 2^(⌈(sI b I - 2*ε₁)*m⌉₊ + 1) + 1 ≤ 2^(V I σ) := by
      have : 2^(⌈(sI b I - 2*ε₁)*m⌉₊ + 1) * 2 ≤ 2^(V I σ) := by
        rw [← pow_succ]; exact Nat.pow_le_pow_right (by decide) (by omega)
      have : 1 ≤ 2^(⌈(sI b I - 2*ε₁)*m⌉₊ + 1) := Nat.one_le_two_pow
      omega
    split at h2 <;> omega
  have hVs : ∀ I : Finset (Fin k), I.Nonempty → ∀ σ < k*L,
      V I σ + k*(g+1) + K0 ≤ ⌈(sI b I + σ*η)*m⌉₊ := by
    intro I hI σ _
    have := hcU' I hI σ
    simp only [hVdef]; omega
  -- (c) and the first output
  have hvis : ∀ f ∈ Fintype.piFinset (Om b L m η), ∀ I' : Finset (Fin k), I'.Nonempty →
      #I' < k → ∀ N, C N (prodI I' f) ≤ 99 := by
    intro f hf I' hI' hc N
    have hfm := Fintype.mem_piFinset.mp hf
    have hc2 : #I' = 1 ∨ #I' = 2 := by have := hI'.card_pos; omega
    rcases hc2 with h1|h2
    · obtain ⟨i, rfl⟩ := card_eq_one.mp h1
      simp only [prodI, prod_singleton]
      have := hbig i (f i) (hfm i)
      exact (hB6 (f i) (by omega) this.1 N).trans (by norm_num)
    · obtain ⟨i, j, hij, rfl⟩ := card_eq_two.mp h2
      simp only [prodI, prod_pair hij]
      have hi := hbig i (f i) (hfm i)
      have hj := hbig j (f j) (hfm j)
      have hne : f i ≠ f j := fun e =>
        disjoint_left.mp (hdisj i j hij) (hfm i) (e ▸ hfm j)
      exact hB99 (f i) (f j) hi.1 hj.1 hne (by omega) (by omega) N
  have hfirst : ∀ f ∈ Fintype.piFinset (Om b L m η), ∀ I : Finset (Fin k), I.Nonempty →
      ∀ n, a n = prodI I f → C n (prodI I f) = 0 → 1 ≤ a (n+1) ∧ a (n+1) ≤ 999 := by
    intro f hf I hI n he h0
    have hfm := Fintype.mem_piFinset.mp hf
    have hpr : ∀ i ∈ I, (f i).Prime := fun i _ => (hbig i (f i) (hfm i)).1
    have h3 : ∀ i ∈ I, 3 ≤ f i := fun i _ => by have := (hbig i (f i) (hfm i)).2.1; omega
    have hinj : Set.InjOn f I := by
      intro i _ j _ e
      by_contra hij
      exact disjoint_left.mp (hdisj i j hij) (hfm i) (e ▸ hfm j)
    rw [out_prodI hI hpr h3 hinj he, h0]
    have hs : ∑ J ∈ I.ssubsets.filter (·.Nonempty), C n (prodI J f) ≤ 8 * 99 := by
      calc _ ≤ ∑ _J ∈ I.ssubsets.filter (·.Nonempty), 99 := by
            apply sum_le_sum
            intro J hJ
            obtain ⟨hJs, hJn⟩ := mem_filter.mp hJ
            have hJI := mem_ssubsets.mp hJs
            exact hvis f hf J hJn (lt_of_lt_of_le (card_lt_card hJI)
              (by simpa using card_le_univ I)) n
        _ = #(I.ssubsets.filter (·.Nonempty)) * 99 := by rw [sum_const, smul_eq_mul]
        _ ≤ 8 * 99 := by
            apply Nat.mul_le_mul_right
            have h1 : #(I.ssubsets.filter (·.Nonempty)) ≤ #I.powerset :=
              (card_filter_le _ _).trans (card_le_card fun t ht =>
                mem_powerset.mpr (mem_ssubsets.mp ht).1)
            rw [card_powerset] at h1
            have : #I ≤ 3 := (by simpa using card_le_univ I : #I ≤ k).trans hk3
            have : 2^#I ≤ 2^3 := Nat.pow_le_pow_right (by decide) this
            omega
    omega
  -- (b′)
  have hsb : ∀ i, b i + (D+3)*η ≤ s := by
    intro i
    have e : b i + sI b (univ.erase i) = s := add_sum_erase _ _ (mem_univ i)
    obtain ⟨j, hj⟩ : ∃ j : Fin k, j ≠ i := by
      by_cases h : i.val = 0
      · exact ⟨⟨1, by omega⟩, fun e => by simp [Fin.ext_iff] at e; omega⟩
      · exact ⟨⟨0, by omega⟩, fun e => by simp [Fin.ext_iff] at e; omega⟩
    have := sI_ge hbη hb0' (I := univ.erase i) ⟨j, mem_erase.mpr ⟨hj, mem_univ j⟩⟩
    linarith
  have huniv : (univ : Finset (Fin k)).Nonempty := ⟨⟨0, hk0⟩, mem_univ _⟩
  set W' : Fin k → ℕ → ℕ := fun i _ => ⌈b i * m⌉₊ - (k*(g+1) + K0) with hW'def
  have hcW : ∀ i, k*(g+1) + K0 ≤ ⌈b i * m⌉₊ := by
    intro i
    have h1 : ((k*(g+1) + K0 : ℕ) : ℝ) ≤ b i * m := by push_cast; nlinarith [hb4 i]
    exact_mod_cast h1.trans (Nat.le_ceil _)
  have hEW : ∀ i, ⌈(b i - 2*ε₁)*m⌉₊ + 1 + 9 ≤ ⌈b i * m⌉₊ - (k*(g+1) + K0) := by
    intro i
    have h1 : ⌈(b i - 2*ε₁)*m⌉₊ + (10 + k*(g+1) + K0) ≤ ⌈b i * m⌉₊ := by
      apply ceil_add_le
      · have := hb4 i; nlinarith
      · push_cast; nlinarith
    omega
  have hdel' : ∀ i, ∀ v ∈ Dset (sI b univ),
      2^(⌈(b i + (L + k)*η)*m⌉₊ + k) ≤ C (Tg b m η univ 0) v := by
    intro i v hv
    obtain ⟨hvI, hvf, -⟩ := Dset_mem hv
    apply hlower univ huniv 0 (by omega) v hvI _ (by omega)
    have hf := (hnear' univ huniv 0 (by omega) v hvI).2 hvf
    have hz : 0 ≤ (b i + (L + k)*η)*m :=
      mul_nonneg (add_nonneg (hb0' i) (by positivity)) (Nat.cast_nonneg _)
    have h1 := Nat.ceil_lt_add_one hz
    have h2 := hsb i
    have hLD : (L:ℝ) + k + 8 ≤ D + 3 := by rw [hDR]; linarith
    have hLD' := mul_le_mul_of_nonneg_right hLD hη.le
    have key : b i + (L + k)*η + 6*η ≤
        Phi v (sI b univ + (((0:ℕ):ℝ) - 1) * η) - ε₂ := by
      have hy : sI b univ + (((0:ℕ):ℝ) - 1) * η = sI b univ - η := by push_cast; ring
      rw [hy] at hf ⊢
      rw [hsdef] at h2
      have e1 : ((L:ℝ) + k + 8) * η = L*η + k*η + 8*η := by ring
      have e2 : ((L:ℝ) + k) * η = L*η + k*η := by ring
      have e3 : ((D:ℝ) + 3) * η = D*η + 3*η := by ring
      linarith [hε₂η, hη]
    have h3 := mul_le_mul_of_nonneg_right key (Nat.cast_nonneg m : (0:ℝ) ≤ m)
    rw [Nat.cast_add]
    linarith
  have hV' : ∀ i, ∀ v ∈ Dset (sI b univ),
      (∀ d ∈ v.divisors, 3 ≤ d → d < v → Phi d (sI b univ) < b i) →
      (∑ d ∈ v.divisors.erase v, C (Tg b m η univ 0) d) + 1 ≤ 2^(W' i v) := by
    intro i v hv hcond
    obtain ⟨hvI, -, -⟩ := Dset_mem hv
    refine (proper_sum_le _ v _ (by omega) (mem_Icc.mp hvI).2 fun d hd h3 => ?_).trans
      (Nat.pow_le_pow_right (by decide) (hEW i))
    have hdv := mem_erase.mp hd
    have hdlt : d < v := lt_of_le_of_ne (Nat.divisor_le hdv.2) hdv.1
    have hdI : d ∈ Icc 3 400 := mem_Icc.mpr ⟨h3, by have := (mem_Icc.mp hvI).2; omega⟩
    have hlt := hcond d hdv.2 h3 hdlt
    have hgp := hgap i d hdI hlt
    have hmono : Phi d (sI b univ + (((0:ℕ):ℝ) - 1) * η) ≤ Phi d s :=
      Phi_mono d (by push_cast; linarith)
    apply hupper univ huniv 0 (by omega) d hdI
    have key : Phi d (sI b univ + (((0:ℕ):ℝ) - 1) * η) + ε₂ ≤ b i - 2*ε₁ := by linarith
    have h1 := mul_le_mul_of_nonneg_right key (Nat.cast_nonneg m : (0:ℝ) ≤ m)
    have h2 := Nat.le_ceil ((b i - 2*ε₁)*m)
    rw [Nat.cast_add, Nat.cast_one]
    linarith
  have hVs' : ∀ i, ∀ v ∈ Dset (sI b univ),
      (∀ d ∈ v.divisors, 3 ≤ d → d < v → Phi d (sI b univ) < b i) →
      W' i v + k*(g+1) + K0 ≤ ⌈b i * m⌉₊ := by
    intro i v _ _
    have := hcW i
    simp only [hW'def]; omega
  -- the sample
  obtain ⟨f, hf, hgI, hgB'⟩ := sample_exists (b := b) (L := L) (m := m) (η := η) hk0 hm hη hL
    (g := g) (K0 := K0) (N0 := Tg b m η univ 0) hne hwt hdisj U V hT hU hUs hdel hV hVD hVs hvis
    hfirst W' hdel' hV' hVs' le_rfl hK0
  have hfm := Fintype.mem_piFinset.mp hf
  refine ⟨f, fun I => Tg b m η I (sig (Lv b m η) I f),
    fun I => Tg b m η I (sig (Lv b m η) I f + (k+3)), Tg b m η univ 0,
    fun i => ⟨(hbig i (f i) (hfm i)).1, by have := (hbig i (f i) (hfm i)).2.1; omega⟩,
    fun i j e => by
      by_contra hij
      exact disjoint_left.mp (hdisj i j hij) (hfm i) (e ▸ hfm j),
    fun I hI => by
      have := (hgI I hI).1
      unfold badA at this
      exact Nat.eq_zero_of_not_pos this,
    fun I hI v hv => by
      have := (hgI I hI).2.1
      unfold badB at this
      push Not at this
      exact this v hv,
    fun I hI I' hI' hne n h1 h2 e => (hgI I hI).2.2.1 ⟨I', mem_ssubsets.mpr hI', hne, n, h1, h2, e⟩,
    fun I hI v hv n hn e e' => (hgI I hI).2.2.2 ⟨v, hv, n, hn, e, e'⟩,
    fun i v hv hc => by
      have := hgB' i
      unfold badB' at this
      push Not at this
      exact this v hv hc,
    fun I hI I' hI' hne => ?_, ?_, fun i hi => ?_⟩
  · -- the order of the windows
    apply time_mono
    have h1 := sI_gap hbη hb0' hI'
    have h2 : (sig (Lv b m η) I' f : ℝ) ≤ sig (Lv b m η) I f := by
      exact_mod_cast sig_mono hI'.subset f
    have : (k:ℝ) ≤ D := by rw [hDR]; nlinarith
    push_cast
    nlinarith
  · apply time_mono
    have : (0:ℝ) ≤ sig (Lv b m η) univ f := Nat.cast_nonneg _
    push_cast
    nlinarith
  · -- 7
    have hσ := sig_lt hk0 hL univ (f := f) hf
    have hj : sig (Lv b m η) univ f + (k+3) ≤ J := by omega
    have h7I : (7:ℕ) ∈ Icc 3 400 := by simp
    have hgp := hgap i 7 h7I hi
    have hn := (hnear' univ huniv _ hj 7 h7I).1
    set E := ⌈(b i - 2*ε₁)*m⌉₊ + 1 with hE
    have hC7 : C (Tg b m η univ (sig (Lv b m η) univ f + (k+3))) 7 ≤ 2^E := by
      apply hupper univ huniv _ hj 7 h7I
      have key : Phi 7 (sI b univ + (((sig (Lv b m η) univ f + (k+3) : ℕ) : ℝ) - 1) * η) + ε₂ ≤
          b i - 2*ε₁ := by linarith
      have h1 := mul_le_mul_of_nonneg_right key (Nat.cast_nonneg m : (0:ℝ) ≤ m)
      have h2 := Nat.le_ceil ((b i - 2*ε₁)*m)
      have hEc : (E:ℝ) = ⌈(b i - 2*ε₁)*m⌉₊ + 1 := by rw [hE]; push_cast; ring
      rw [hEc]
      push_cast at h1 ⊢
      linarith
    have hK7 : K7 ≤ 2^E := by
      have h1 : (K7:ℝ) ≤ (b i - 2*ε₁)*m := by
        have := mul_le_mul_of_nonneg_right (show 2*ε₁ ≤ b i - 2*ε₁ by linarith [hb4 i])
          (Nat.cast_nonneg m : (0:ℝ) ≤ m)
        linarith
      have h2 : K7 ≤ E := by
        have := Nat.le_ceil ((b i - 2*ε₁)*m)
        have : (K7:ℝ) ≤ ⌈(b i - 2*ε₁)*m⌉₊ := h1.trans this
        have : K7 ≤ ⌈(b i - 2*ε₁)*m⌉₊ := by exact_mod_cast this
        omega
      exact h2.trans Nat.lt_two_pow_self.le
    have hEb : E + 1 ≤ ⌈b i * m⌉₊ := by
      have : ⌈(b i - 2*ε₁)*m⌉₊ + 2 ≤ ⌈b i * m⌉₊ := by
        apply ceil_add_le
        · exact mul_nonneg (by linarith [hb4 i]) (Nat.cast_nonneg _)
        · push_cast; linarith
      omega
    have hpow : 2^E + 2^E ≤ 2^⌈b i * m⌉₊ := by
      have : 2^E * 2 ≤ 2^⌈b i * m⌉₊ := by
        rw [← pow_succ]; exact Nat.pow_le_pow_right (by decide) hEb
      omega
    have := (hbig i (f i) (hfm i)).2.2
    show C (Tg b m η univ (sig (Lv b m η) univ f + (k+3))) 7 + K7 ≤ f i
    omega

end A124056Seven

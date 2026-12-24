import Landing.P10Sample
import Landing.P9Choose

/-!
# The picture for a family of sub-products (notes/12_ten.md, §2 and §4)

Part of the Lean proof that 10 occurs infinitely often in A124056 (modules P10Fast to P10Final): notes/12_ten.md
of the repository factor-counting-sequence. It uses the lemmas of `Landing.P7Port`, which are adapted from pull
request lefttosolve2/open-math-agents#281431 by @Valdemar1703 (credits there), and those of `Landing.P8Fast` to
`Landing.P9Final`. The comparison of time intervals with sizes of primes and the forced consecutive outputs of a
product of primes come from the argument of @Valdemar1703 for 7.

As `picture` (P9Choose), for a family `F` of nonempty sets `I ⊆ Fin k` of size at most 3 that
covers every index, and with partial sums good for `I ∈ F` only. For `I ∈ F` there is a window
`[A I, B I)` such that, with `P_I = ∏_{i ∈ I} f i`:
* `P_I` has no visit before `A I` (a);
* every `v ∈ D(s_I)` outputs `P_I` before `B I` (b);
* no proper sub-product visits in `[A I, B I)` (c);
* (d, extended) for `I, J ∈ F`, no `v` slow at `s_J` with `φ_v(s_J) < s_I` is output by `P_I`
  before `B J`;
* (b′) for `J ∈ F` with `#J ≥ 2` and `i ∈ J`, every `v ∈ D(s_J)` whose proper divisors `d ≥ 3`
  have `φ_d(s_J) < b_i` outputs `f i` before `N0 J ≤ A J`;
* windows are ordered by the size of the partial sums: `s_{I'} < s_I → B I' ≤ A I`;
* (K) for `J ∈ F`, if `v ≤ 400` and `φ_v(s_J) < b_i`, then `C_{B J}(v) + K7 ≤ f i`.
-/
open Finset Filter

namespace A124056Seven

set_option maxHeartbeats 4000000 in
theorem picture' (h35 : ∀ d, 3 ≤ d → d ≤ 5 → {i : ℕ | a i = d}.Infinite)
    (h10 : {i : ℕ | a i = 10}.Finite)
    {k : ℕ} (hk : 2 ≤ k) (b : Fin k → ℝ) (hb0 : ∀ i, 0 < b i)
    (hbinj : Function.Injective b) (F : Finset (Finset (Fin k)))
    (hFne : ∀ I ∈ F, I.Nonempty) (hF3 : ∀ I ∈ F, #I ≤ 3) (hcov : ∀ i, ∃ I ∈ F, i ∈ I)
    (hgood : ∀ I ∈ F, Good (sI b I)) (B0 K7 : ℕ) :
    ∃ (f : Fin k → ℕ) (A B N0 : Finset (Fin k) → ℕ),
      (∀ i, (f i).Prime ∧ B0 ≤ f i) ∧ Function.Injective f ∧
      (∀ I ∈ F, C (A I) (prodI I f) = 0) ∧
      (∀ I ∈ F, ∀ v ∈ Dset (sI b I), ∃ n, n+1 < B I ∧ a n = v ∧ a (n+1) = prodI I f) ∧
      (∀ I ∈ F, ∀ I' ⊂ I, I'.Nonempty → ∀ n, A I ≤ n → n < B I → a n ≠ prodI I' f) ∧
      (∀ I ∈ F, ∀ J ∈ F, ∀ v ∈ Slow (sI b J), Phi v (sI b J) < sI b I → ∀ n < B J,
        a n = prodI I f → a (n+1) ≠ v) ∧
      (∀ J ∈ F, 2 ≤ #J → ∀ i ∈ J, ∀ v ∈ Dset (sI b J),
        (∀ d ∈ v.divisors, 3 ≤ d → d < v → Phi d (sI b J) < b i) →
        ∃ n, n+1 < N0 J ∧ a n = v ∧ a (n+1) = f i) ∧
      (∀ I ∈ F, ∀ I' ∈ F, sI b I' < sI b I → B I' ≤ A I) ∧
      (∀ J ∈ F, N0 J ≤ A J) ∧
      (∀ J ∈ F, ∀ i, ∀ v ∈ Icc 3 400, Phi v (sI b J) < b i → C (B J) v + K7 ≤ f i) := by
  classical
  have hk0 : 0 < k := by omega
  set L : ℕ := 4^k * 99 * (k+3) * 4 with hLdef
  set J := k*L + (k+3) with hJdef
  set D : ℕ := J + 2 with hDdef
  have hL : 0 < L := by positivity
  obtain ⟨κ, ε₁, η, hκ, hε₁, hη, hκD, hε₁1, hslow, hgap, hgaps, hnear, hbη, h4η, hdη, hsη, hb4⟩ :=
    exists_params' hk b hb0 hbinj F hgood L D
  set K0 : ℕ := 4 * (2^k * 399 * (k*L) + 4^k * 398 * (k*L) + 2^k * 398 * (k*L)) with hK0def
  have hK0 : K0 ≤ 2^K0 := Nat.lt_two_pow_self.le
  set ε₂ : ℝ := min (η/8) ε₁ with hε₂def
  have hε₂ : 0 < ε₂ := lt_min (by positivity) hε₁
  have hε₂η : ε₂ ≤ η/8 := min_le_left _ _
  have hε₂ε : ε₂ ≤ ε₁ := min_le_right _ _
  have hb0' : ∀ i, 0 ≤ b i := fun i => (hb0 i).le
  set X : Finset ℝ := (univ : Finset (Finset (Fin k))).biUnion
    (fun I => (range (J+1)).image (fun j : ℕ => sI b I + ((j:ℝ) - 1) * η)) with hXdef
  set dd : ℕ := ⌈40/η⌉₊ + 1 with hdddef
  obtain ⟨Kd, hKd⟩ := upper_lin 999 dd
  obtain ⟨B6, hB6⟩ := prime_le7 h10
  obtain ⟨B99, hB99⟩ := pair99' h35 h10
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
  have hy4 : ∀ I ∈ F, ∀ j ≤ J, sI b I + ((j:ℝ) - 1) * η ≤ 4 := by
    intro I hI j hj
    have h1 := h4η I hI
    have hjR : (j:ℝ) ≤ J := by exact_mod_cast hj
    have : ((j:ℝ) - 1) * η ≤ (D+1)*η := mul_le_mul_of_nonneg_right (by linarith) hη.le
    linarith
  have hnear' : ∀ I ∈ F, ∀ j ≤ J, ∀ v ∈ Icc 3 400,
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
  have hPhi_le : ∀ I ∈ F, ∀ j ≤ J, ∀ v ∈ Icc 3 400,
      Phi v (sI b I + ((j:ℝ) - 1) * η) ≤ 4 := by
    intro I hI j hj v hv
    have := mem_Icc.mp hv
    exact (Phi_le (by omega) this.2 (hy0 I (hFne I hI) j) (hy4 I hI j hj)).trans (hy4 I hI j hj)
  have hupper : ∀ I ∈ F, ∀ j ≤ J, ∀ v ∈ Icc 3 400, ∀ E : ℕ,
      (Phi v (sI b I + ((j:ℝ) - 1) * η) + ε₂) * m + 1 ≤ E → C (Tg b m η I j) v ≤ 2^E := by
    intro I hI j hj v hv E hE
    exact C_le_conv hm (hconv' I j hj v hv) (by linarith [hPhi_le I hI j hj v hv]) hE
  have hlower : ∀ I ∈ F, ∀ j ≤ J, ∀ v ∈ Icc 3 400, ∀ E : ℕ, 1 ≤ E →
      (E:ℝ) ≤ (Phi v (sI b I + ((j:ℝ) - 1) * η) - ε₂) * m → 2^E ≤ C (Tg b m η I j) v :=
    fun I hI j hj v hv E h1 hE => C_ge_conv hm (hconv' I j hj v hv) h1 hE
  have hslowC : ∀ I ∈ F, ∀ j ≤ J, ∀ d ∈ Icc 3 400,
      Phi d (sI b I) < sI b I → C (Tg b m η I j) d ≤ 2^(⌈(sI b I - 2*ε₁)*m⌉₊ + 1) := by
    intro I hI j hj d hd hlt
    have hsl := hslow I hI d (by unfold Slow; exact mem_filter.mpr ⟨hd, hlt⟩)
    have hn := (hnear' I hI j hj d hd).1
    apply hupper I hI j hj d hd
    have := Nat.le_ceil ((sI b I - 2*ε₁)*m)
    push_cast
    nlinarith
  have hslowX : ∀ J' ∈ F, ∀ j ≤ J, ∀ d ∈ Icc 3 400, ∀ x : ℝ, Phi d (sI b J') + 4*ε₁ ≤ x →
      C (Tg b m η J' j) d ≤ 2^(⌈(x - 2*ε₁)*m⌉₊ + 1) := by
    intro J' hJ' j hj d hd x hx
    have hn := (hnear' J' hJ' j hj d hd).1
    apply hupper J' hJ' j hj d hd
    have := Nat.le_ceil ((x - 2*ε₁)*m)
    push_cast
    nlinarith
  have hsI_lt4 : ∀ I ∈ F, sI b I < 4 := fun I hI => (hgood I hI).2.1
  have hsI_ε : ∀ I : Finset (Fin k), I.Nonempty → 4*ε₁ ≤ sI b I := fun I hI => sI_ge hb4 hb0' hI
  -- the windows
  have hb4' : ∀ i, b i + (D+1)*η ≤ 4 := by
    intro i
    obtain ⟨I, hI, hi⟩ := hcov i
    have := single_le_sum (fun j _ => hb0' j) hi
    have := h4η I hI
    unfold sI at *
    linarith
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
      have : b i + (l+1)*η ≤ 4 := by
        have : ((l:ℝ)+1)*η ≤ (D+1)*η := mul_le_mul_of_nonneg_right (by rw [hDR]; nlinarith) hη.le
        linarith [hb4' i]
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
  have hcU : ∀ I ∈ F, ∀ σ : ℕ,
      (k*(g+1) + 10 + K0 : ℝ) + η*m/2 ≤ (sI b I + σ*η)*m := by
    intro I hI σ
    have h1 := hsIη I (hFne I hI)
    have : (0:ℝ) ≤ σ*η*m := by positivity
    have : (0:ℝ) ≤ D := Nat.cast_nonneg D
    nlinarith
  have hcU' : ∀ I ∈ F, ∀ σ : ℕ,
      k*(g+1) + 10 + K0 ≤ ⌈(sI b I + σ*η)*m⌉₊ := by
    intro I hI σ
    have h1 := hcU I hI σ
    have h2 := Nat.le_ceil ((sI b I + σ*η)*m)
    have : ((k*(g+1) + 10 + K0 : ℕ) : ℝ) ≤ ⌈(sI b I + σ*η)*m⌉₊ := by
      push_cast; nlinarith
    exact_mod_cast this
  have hT : ∀ I ∈ F, StrictMono (Tg b m η I) := by
    intro I hI
    apply strictMono_nat_of_lt_succ
    intro j
    apply time_strict (hy0 I (hFne I hI) j)
    push_cast
    nlinarith
  have hU : ∀ I ∈ F, ∀ σ < k*L, ∀ v ∈ Icc 1 999,
      C (Tg b m η I σ + 1) v ≤ 2^(U I σ) := by
    intro I hI σ hσ v hv
    have hj : σ ≤ J := by omega
    set x := sI b I + ((σ:ℝ) - 1) * η with hx
    set n := Tg b m η I σ
    have hK := hKd (n+1) v (mem_Icc.mp hv).1 (mem_Icc.mp hv).2
    have hls := log_succ_le n
    have htu : (Nat.log 2 (C n 3) : ℝ) < x * m + 1 := time_upper (hy0 I (hFne I hI) σ)
    have hx4 : x ≤ 4 := hy4 I hI σ hj
    have hx0 : 0 ≤ x := hy0 I (hFne I hI) σ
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
  have hUs : ∀ I ∈ F, ∀ σ < k*L,
      U I σ + k*(g+1) + 10 + K0 ≤ ⌈(sI b I + σ*η)*m⌉₊ := by
    intro I hI σ _
    have := hcU' I hI σ
    simp only [hUdef]; omega
  -- (b), (d)
  set V : Finset (Fin k) → ℕ → ℕ := fun I σ => ⌈(sI b I + σ*η)*m⌉₊ - (k*(g+1) + K0) with hVdef
  have hEV : ∀ I ∈ F, ∀ σ : ℕ,
      ⌈(sI b I - 2*ε₁)*m⌉₊ + 1 + 9 ≤ V I σ := by
    intro I hI σ
    have h1 : ⌈(sI b I - 2*ε₁)*m⌉₊ + (10 + k*(g+1) + K0) ≤ ⌈(sI b I + σ*η)*m⌉₊ := by
      apply ceil_add_le
      · have := hsI_ε I (hFne I hI); nlinarith
      · have : (0:ℝ) ≤ σ*η*m := by positivity
        push_cast; nlinarith
    simp only [hVdef]; omega
  have hdel : ∀ I ∈ F, ∀ σ < k*L, ∀ v ∈ Dset (sI b I),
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
  have hV : ∀ I ∈ F, ∀ σ < k*L, ∀ v ∈ Dset (sI b I),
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
  have hVD : ∀ I ∈ F, ∀ J' ∈ F, ∀ σ < k*L, ∀ v ∈ Slow (sI b J'), Phi v (sI b J') < sI b I →
      C (Tg b m η J' (k*L + (k+3)) + 1) v ≤ 2^(V I σ) := by
    intro I hI J' hJ' σ hσ v hv hlt
    have hv' : v ∈ Icc 3 400 ∧ Phi v (sI b J') < sI b J' := by
      unfold Slow at hv; exact mem_filter.mp hv
    have h1 := hslowX J' hJ' (k*L + (k+3)) (by omega) v hv'.1 _ (hgaps J' hJ' v hv'.1 I hlt)
    have h2 := add_visit hC (Tg b m η J' (k*L + (k+3))) v
    have h3 := hEV I hI σ
    have h4 : 2^(⌈(sI b I - 2*ε₁)*m⌉₊ + 1) + 1 ≤ 2^(V I σ) := by
      have : 2^(⌈(sI b I - 2*ε₁)*m⌉₊ + 1) * 2 ≤ 2^(V I σ) := by
        rw [← pow_succ]; exact Nat.pow_le_pow_right (by decide) (by omega)
      have : 1 ≤ 2^(⌈(sI b I - 2*ε₁)*m⌉₊ + 1) := Nat.one_le_two_pow
      omega
    split at h2 <;> omega
  have hVs : ∀ I ∈ F, ∀ σ < k*L,
      V I σ + k*(g+1) + K0 ≤ ⌈(sI b I + σ*η)*m⌉₊ := by
    intro I hI σ _
    have := hcU' I hI σ
    simp only [hVdef]; omega
  -- (c) and the first output
  have hvis : ∀ f ∈ Fintype.piFinset (Om b L m η), ∀ I' : Finset (Fin k), I'.Nonempty →
      #I' ≤ 2 → ∀ N, C N (prodI I' f) ≤ 99 := by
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
  have hfirst : ∀ f ∈ Fintype.piFinset (Om b L m η), ∀ I ∈ F,
      ∀ n, a n = prodI I f → C n (prodI I f) = 0 → 1 ≤ a (n+1) ∧ a (n+1) ≤ 999 := by
    intro f hf I hI n he h0
    have hfm := Fintype.mem_piFinset.mp hf
    have hpr : ∀ i ∈ I, (f i).Prime := fun i _ => (hbig i (f i) (hfm i)).1
    have h3 : ∀ i ∈ I, 3 ≤ f i := fun i _ => by have := (hbig i (f i) (hfm i)).2.1; omega
    have hinj : Set.InjOn f I := by
      intro i _ j _ e
      by_contra hij
      exact disjoint_left.mp (hdisj i j hij) (hfm i) (e ▸ hfm j)
    rw [out_prodI (hFne I hI) hpr h3 hinj he, h0]
    have hs : ∑ J ∈ I.ssubsets.filter (·.Nonempty), C n (prodI J f) ≤ 8 * 99 := by
      calc _ ≤ ∑ _J ∈ I.ssubsets.filter (·.Nonempty), 99 := by
            apply sum_le_sum
            intro J hJ
            obtain ⟨hJs, hJn⟩ := mem_filter.mp hJ
            have hJI := mem_ssubsets.mp hJs
            exact hvis f hf J hJn (by have := card_lt_card hJI; have := hF3 I hI; omega) n
        _ = #(I.ssubsets.filter (·.Nonempty)) * 99 := by rw [sum_const, smul_eq_mul]
        _ ≤ 8 * 99 := by
            apply Nat.mul_le_mul_right
            have h1 : #(I.ssubsets.filter (·.Nonempty)) ≤ #I.powerset :=
              (card_filter_le _ _).trans (card_le_card fun t ht =>
                mem_powerset.mpr (mem_ssubsets.mp ht).1)
            rw [card_powerset] at h1
            have : #I ≤ 3 := hF3 I hI
            have : 2^#I ≤ 2^3 := Nat.pow_le_pow_right (by decide) this
            omega
    omega
  -- (b′)
  have hsb : ∀ J' ∈ F, 2 ≤ #J' → ∀ i ∈ J', b i + (D+3)*η ≤ sI b J' := by
    intro J' _ h2 i hi
    have e : b i + sI b (J'.erase i) = sI b J' := add_sum_erase _ _ hi
    have hne : (J'.erase i).Nonempty := by
      rw [← card_pos, card_erase_of_mem hi]; omega
    have := sI_ge hbη hb0' hne
    linarith
  set W' : Finset (Fin k) → Fin k → ℕ := fun _ i => ⌈b i * m⌉₊ - (k*(g+1) + K0) with hW'def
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
  have hdel' : ∀ J' ∈ F, 2 ≤ #J' → ∀ i ∈ J', ∀ v ∈ Dset (sI b J'),
      2^(⌈(b i + (L + k)*η)*m⌉₊ + k) ≤ C (Tg b m η J' 0) v := by
    intro J' hJ' hJ2 i hi v hv
    obtain ⟨hvI, hvf, -⟩ := Dset_mem hv
    apply hlower J' hJ' 0 (by omega) v hvI _ (by omega)
    have hf := (hnear' J' hJ' 0 (by omega) v hvI).2 hvf
    have hz : 0 ≤ (b i + (L + k)*η)*m :=
      mul_nonneg (add_nonneg (hb0' i) (by positivity)) (Nat.cast_nonneg _)
    have h1 := Nat.ceil_lt_add_one hz
    have h2 := hsb J' hJ' hJ2 i hi
    have hLD : (L:ℝ) + k + 8 ≤ D + 3 := by rw [hDR]; linarith
    have hLD' := mul_le_mul_of_nonneg_right hLD hη.le
    have key : b i + (L + k)*η + 6*η ≤
        Phi v (sI b J' + (((0:ℕ):ℝ) - 1) * η) - ε₂ := by
      have hy : sI b J' + (((0:ℕ):ℝ) - 1) * η = sI b J' - η := by push_cast; ring
      rw [hy] at hf ⊢
      have e1 : ((L:ℝ) + k + 8) * η = L*η + k*η + 8*η := by ring
      have e2 : ((L:ℝ) + k) * η = L*η + k*η := by ring
      have e3 : ((D:ℝ) + 3) * η = D*η + 3*η := by ring
      linarith [hε₂η, hη]
    have h3 := mul_le_mul_of_nonneg_right key (Nat.cast_nonneg m : (0:ℝ) ≤ m)
    rw [Nat.cast_add]
    linarith
  have hV' : ∀ J' ∈ F, 2 ≤ #J' → ∀ i ∈ J', ∀ v ∈ Dset (sI b J'),
      (∀ d ∈ v.divisors, 3 ≤ d → d < v → Phi d (sI b J') < b i) →
      (∑ d ∈ v.divisors.erase v, C (Tg b m η J' 0) d) + 1 ≤ 2^(W' J' i) := by
    intro J' hJ' _ i _ v hv hcond
    obtain ⟨hvI, -, -⟩ := Dset_mem hv
    refine (proper_sum_le _ v _ (by omega) (mem_Icc.mp hvI).2 fun d hd h3 => ?_).trans
      (Nat.pow_le_pow_right (by decide) (hEW i))
    have hdv := mem_erase.mp hd
    have hdlt : d < v := lt_of_le_of_ne (Nat.divisor_le hdv.2) hdv.1
    have hdI : d ∈ Icc 3 400 := mem_Icc.mpr ⟨h3, by have := (mem_Icc.mp hvI).2; omega⟩
    have hlt := hcond d hdv.2 h3 hdlt
    have hgp := hgap J' hJ' d hdI i hlt
    have hmono : Phi d (sI b J' + (((0:ℕ):ℝ) - 1) * η) ≤ Phi d (sI b J') :=
      Phi_mono d (by push_cast; linarith)
    apply hupper J' hJ' 0 (by omega) d hdI
    have key : Phi d (sI b J' + (((0:ℕ):ℝ) - 1) * η) + ε₂ ≤ b i - 2*ε₁ := by linarith
    have h1 := mul_le_mul_of_nonneg_right key (Nat.cast_nonneg m : (0:ℝ) ≤ m)
    have h2 := Nat.le_ceil ((b i - 2*ε₁)*m)
    rw [Nat.cast_add, Nat.cast_one]
    linarith
  have hVs' : ∀ J' ∈ F, 2 ≤ #J' → ∀ i ∈ J', W' J' i + k*(g+1) + K0 ≤ ⌈b i * m⌉₊ := by
    intro J' _ _ i _
    have := hcW i
    simp only [hW'def]; omega
  -- the sample
  obtain ⟨f, hf, hgI, hgD, hgB'⟩ := sample_exists' (b := b) (L := L) (m := m) (η := η) hk0 hm hη
    hL (g := g) (K0 := K0) F hne hwt hdisj U V hT hU hUs hdel hV hVD hVs hvis hF3 hfirst W'
    hdel' hV' hVs' le_rfl hK0
  have hfm := Fintype.mem_piFinset.mp hf
  have hBend : ∀ J' ∈ F, Tg b m η J' (sig (Lv b m η) J' f + (k+3)) ≤ Tg b m η J' (k*L + (k+3)) :=
    fun J' hJ' => (hT J' hJ').monotone (by have := sig_lt hk0 hL J' (f := f) hf; omega)
  refine ⟨f, fun I => Tg b m η I (sig (Lv b m η) I f),
    fun I => Tg b m η I (sig (Lv b m η) I f + (k+3)), fun J' => Tg b m η J' 0,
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
    fun I hI I' hI' hne n h1 h2 e => (hgI I hI).2.2 ⟨I', mem_ssubsets.mpr hI', hne, n, h1, h2, e⟩,
    fun I hI J' hJ' v hv hlt n hn e e' =>
      hgD I hI J' hJ' ⟨v, hv, hlt, n, lt_of_lt_of_le hn (hBend J' hJ'), e, e'⟩,
    fun J' hJ' hJ2 i hi v hv hc => by
      have := hgB' J' hJ' hJ2 i hi
      unfold badBx at this
      push Not at this
      exact this v hv hc,
    fun I hI I' hI' hlt => ?_, fun J' hJ' => (hT J' hJ').monotone (Nat.zero_le _),
    fun J' hJ' i v hv hi => ?_⟩
  · -- the order of the windows
    apply time_mono
    have h1 := hsη I I' (ne_of_gt hlt)
    rw [abs_of_pos (by linarith)] at h1
    have h2 : sig (Lv b m η) I' f < k*L := sig_lt hk0 hL I' hf
    have h2R : (sig (Lv b m η) I' f : ℝ) + 1 ≤ k*L := by exact_mod_cast h2
    have h3 : (0:ℝ) ≤ sig (Lv b m η) I f := Nat.cast_nonneg _
    have h4 : ((sig (Lv b m η) I' f : ℝ) + k + 3) * η ≤ (D+1) * η :=
      mul_le_mul_of_nonneg_right (by rw [hDR]; linarith) hη.le
    have h5 : (0:ℝ) ≤ sig (Lv b m η) I f * η := by positivity
    push_cast
    nlinarith
  · -- (K)
    have hσ := sig_lt hk0 hL J' (f := f) hf
    have hj : sig (Lv b m η) J' f + (k+3) ≤ J := by omega
    have hgp := hgap J' hJ' v hv i hi
    have hn := (hnear' J' hJ' _ hj v hv).1
    set E := ⌈(b i - 2*ε₁)*m⌉₊ + 1 with hE
    have hC7 : C (Tg b m η J' (sig (Lv b m η) J' f + (k+3))) v ≤ 2^E := by
      apply hupper J' hJ' _ hj v hv
      have key : Phi v (sI b J' + (((sig (Lv b m η) J' f + (k+3) : ℕ) : ℝ) - 1) * η) + ε₂ ≤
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
    show C (Tg b m η J' (sig (Lv b m η) J' f + (k+3))) v + K7 ≤ f i
    omega

end A124056Seven

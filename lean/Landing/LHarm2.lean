import Landing.LDyadic

/-!
# The single-logarithm two-step inequality (ANS-023A, Theorem 1, discrete form)

Same abstract setting as `LDyadic.lean`: `z : ℕ → ℕ` has positive values `≤ M` on `[0, N]`, `N₀ ≤ N`, from an index
`s` on `z (t+1) ≤ #{j ≤ N₀ : z j ∣ z t}` (for `t + 1 ≤ N`), and consecutive pairs are distinct. With

    H = ∑_{d ≤ M} #{j ≤ N₀ : z j = d} / d,     G = ∑_{x = 1}^{M} #{j ≤ N₀ : z j ∣ x} / x,     𝔥_M = ∑_{k=1}^{M} 1/k,

we prove (`harm_abstract`, `Gz_le`)

    (N − 1 − s) − (⌊log₂ z (s+1)⌋ + ⌊log₂ z s⌋) ≤ 4 · H · G   and   G ≤ 𝔥_M · H.

This is ANS-023A (4) with the constant `e` replaced by `4`: the continuous layer-cake integral over `u ≥ 1/e` is
replaced by a sum over the thresholds `2^r`, `r ≥ 0`, applied to the floor-logarithm increments
`⌊log₂ z (t+2)⌋ − ⌊log₂ z t⌋` (the telescoping of `LDyadic`), and the per-source count of ANS-023A (6) is done with
the source-dependent range `y ≤ F(x)`: the number of `y ≤ F(x)` with `F(y) ≥ 2^{⌊log₂ x⌋ + r}` is at most
`2 F(x) H / (x 2^r)`. Summing over sources gives `#{t : increment ≥ r} ≤ 2 H G / 2^r`, and over `r` the factor `4`.
Only one logarithm (from `G ≤ 𝔥_M H`) is lost, instead of the `L²` of `LDyadic`.

* `harm_a384336` (A384336, 0-based, `s = 1`): `N − 2 ≤ 4 H G`; in the 1-based indexing of ANS-023A
  (`N' = N + 1` terms in `H` and `G`, maximum over `N' + 1` terms) this is `N' − 3 ≤ 4 H G`.
* `harm2_a384336`: `N − 2 ≤ 4 𝔥_M H²`, i.e. `N' − 3 ≤ 4 𝔥_M H_{N'}²`.
* `harm2_parent` (A124056, `s = 0`): `N ≤ 4 𝔥_M H²`.
-/

namespace FactorCounting.Harm2

open Finset FactorCounting.Dyadic

variable (z : ℕ → ℕ)

/-- `G = ∑_{x=1}^{M} Dz N x / x`. -/
noncomputable def Gz (N M : ℕ) : ℝ := ∑ x ∈ Icc 1 M, (Dz z N x : ℝ) / x

/-- The harmonic number `𝔥_M = ∑_{k=1}^{M} 1/k`. -/
noncomputable def hn (M : ℕ) : ℝ := ∑ k ∈ Icc 1 M, (1 : ℝ) / k

/-- Second values `y ≤ F(x)` whose counter reaches `2^{⌊log₂ x⌋ + r}`. -/
def Yz (N x r : ℕ) : Finset ℕ := (Icc 1 (Dz z N x)).filter (fun y => 2 ^ (Nat.log 2 x + r) ≤ Dz z N y)

variable {z}

theorem Gz_nonneg (N M : ℕ) : 0 ≤ Gz z N M := by
  unfold Gz; exact sum_nonneg fun x _ => by positivity

/-- ANS-023A (6), per source: `#Y ≤ 2 F(x) H / (x 2^r)`. -/
theorem Yz_card (N M x r : ℕ) (hpos : ∀ t ≤ N, 1 ≤ z t) (hM : ∀ t ≤ N, z t ≤ M) (hx : 1 ≤ x) :
    ((Yz z N x r).card : ℝ) ≤ 2 * (Dz z N x : ℝ) * Hz z N M / (x * 2 ^ r) := by
  have h1 := big_count_z N M (Dz z N x) (2 ^ (Nat.log 2 x + r)) hpos hM
  have hlt : x < 2 ^ (Nat.log 2 x + 1) := Nat.lt_pow_succ_log_self (by norm_num) x
  have hltR : (x : ℝ) < 2 ^ (Nat.log 2 x + 1) := by exact_mod_cast hlt
  have hx' : (0 : ℝ) < x := by exact_mod_cast hx
  have hc0 : (0 : ℝ) ≤ (Yz z N x r).card := by positivity
  have hY : (Yz z N x r) = (Icc 1 (Dz z N x)).filter (fun y => 2 ^ (Nat.log 2 x + r) ≤ Dz z N y) := rfl
  rw [← hY] at h1
  push_cast at h1
  rw [le_div_iff₀ (by positivity)]
  have e : (2 : ℝ) ^ (Nat.log 2 x + 1) * 2 ^ r = 2 * 2 ^ (Nat.log 2 x + r) := by
    rw [pow_add, pow_add, pow_one]; ring
  calc ((Yz z N x r).card : ℝ) * (x * 2 ^ r)
      ≤ ((Yz z N x r).card : ℝ) * (2 ^ (Nat.log 2 x + 1) * 2 ^ r) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hltR.le (by positivity)) hc0
    _ = 2 * (((Yz z N x r).card : ℝ) * 2 ^ (Nat.log 2 x + r)) := by rw [e]; ring
    _ ≤ 2 * ((Dz z N x : ℝ) * Hz z N M) := by linarith
    _ = 2 * (Dz z N x : ℝ) * Hz z N M := by ring

/-- **The abstract single-logarithm two-step inequality** (ANS-023A (6)–(8), discrete form, constant 4). -/
theorem harm_abstract (N N₀ M s : ℕ) (hN₀ : N₀ ≤ N) (hsN : s + 2 ≤ N) (hpos : ∀ t ≤ N, 1 ≤ z t)
    (hM : ∀ t ≤ N, z t ≤ M)
    (hstep : ∀ t, s ≤ t → t + 1 ≤ N → z (t + 1) ≤ Dz z N₀ (z t))
    (hinj : ∀ a b, s ≤ a → s ≤ b → a + 1 ≤ N → b + 1 ≤ N → z a = z b → z (a + 1) = z (b + 1) → a = b) :
    ((N - 1 - s : ℕ) : ℝ) - ((Nat.log 2 (z (s + 1)) : ℕ) + (Nat.log 2 (z s) : ℕ)) ≤
      4 * Hz z N₀ M * Gz z N₀ M := by
  classical
  have hpos' : ∀ t ≤ N₀, 1 ≤ z t := fun t ht => hpos t (ht.trans hN₀)
  have hM' : ∀ t ≤ N₀, z t ≤ M := fun t ht => hM t (ht.trans hN₀)
  set L := Nat.log 2 M + 1 with hL
  set H := Hz z N₀ M with hH
  set G := Gz z N₀ M with hG
  have hH0 : 0 ≤ H := Hz_nonneg N₀ M
  have hG0 : 0 ≤ G := Gz_nonneg N₀ M
  set K := L + 1 with hK
  set T := range (N - 1 - s) with hT
  set Δ : ℕ → ℤ := fun t => bz z (s + t + 2) - bz z (s + t) with hΔ
  have hlogle : ∀ t ≤ N, Nat.log 2 (z t) < L := fun t ht =>
    Nat.lt_succ_of_le (Nat.log_mono_right (hM t ht))
  have hΔle : ∀ t ∈ T, Δ t < K := by
    intro t ht
    have := hlogle (s + t + 2) (by have := mem_range.mp ht; omega)
    simp only [hΔ, bz]; omega
  set A : ℕ → ℕ := fun r => (T.filter (fun t => (r : ℤ) ≤ Δ t)).card with hA
  -- the telescoping count, verbatim from `dyadic_abstract`
  have hcount : ((N - 1 - s : ℕ) : ℤ) - ((Nat.log 2 (z (s + 1)) : ℕ) + (Nat.log 2 (z s) : ℕ)) ≤
      ∑ r ∈ range K, (A r : ℤ) := by
    have hswap : ∑ r ∈ range K, (A r : ℤ) =
        ∑ t ∈ T, (((range K).filter (fun r : ℕ => (r : ℤ) ≤ Δ t)).card : ℤ) := by
      have e1 : ∀ r, (A r : ℤ) = ∑ t ∈ T, if (r : ℤ) ≤ Δ t then (1 : ℤ) else 0 := by
        intro r; simp only [hA]; rw [card_filter]; push_cast; rfl
      have e2 : ∀ t, (((range K).filter (fun r : ℕ => (r : ℤ) ≤ Δ t)).card : ℤ) =
          ∑ r ∈ range K, if (r : ℤ) ≤ Δ t then (1 : ℤ) else 0 := by
        intro t; rw [card_filter]; push_cast; rfl
      rw [sum_congr rfl (fun r _ => e1 r), sum_comm]
      exact sum_congr rfl (fun t _ => (e2 t).symm)
    rw [hswap]
    have hpt : ∀ t ∈ T, 1 + Δ t ≤ (((range K).filter (fun r : ℕ => (r : ℤ) ≤ Δ t)).card : ℤ) := by
      intro t ht
      by_cases hneg : Δ t < 0
      · have : (0 : ℤ) ≤ ((range K).filter (fun r : ℕ => (r : ℤ) ≤ Δ t)).card := by positivity
        omega
      · push Not at hneg
        have hsub : range (Δ t).toNat.succ ⊆ (range K).filter (fun r : ℕ => (r : ℤ) ≤ Δ t) := by
          intro r hr
          simp only [mem_range] at hr
          simp only [mem_filter, mem_range]
          have := hΔle t ht
          omega
        have := card_le_card hsub
        rw [card_range] at this
        omega
    have hsumΔ : ∑ t ∈ T, Δ t = bz z (N) + bz z (N - 1) - bz z (s + 1) - bz z s := by
      simp only [hΔ, hT]
      rw [telescope_z]
      rw [show s + (N - 1 - s) + 1 = N by omega, show s + (N - 1 - s) = N - 1 by omega]
    have hb0 : 0 ≤ bz z N + bz z (N - 1) := by simp only [bz]; positivity
    calc ((N - 1 - s : ℕ) : ℤ) - ((Nat.log 2 (z (s + 1)) : ℕ) + (Nat.log 2 (z s) : ℕ))
        ≤ ∑ t ∈ T, (1 : ℤ) + ∑ t ∈ T, Δ t := by
          rw [hsumΔ]; simp only [bz, sum_const, card_range, hT, nsmul_eq_mul, mul_one]
          simp only [bz] at hb0; omega
      _ = ∑ t ∈ T, (1 + Δ t) := by rw [sum_add_distrib]
      _ ≤ _ := sum_le_sum hpt
  -- the new per-threshold bound
  have hAr : ∀ r, (A r : ℝ) ≤ 2 * H * G / 2 ^ r := by
    intro r
    have hmaps : ∀ t ∈ T.filter (fun t => (r : ℤ) ≤ Δ t),
        (z (s + t), z (s + t + 1)) ∈ (Icc 1 M).biUnion (fun x => ({x} : Finset ℕ) ×ˢ Yz z N₀ x r) := by
      intro t ht
      obtain ⟨htT, hr⟩ := mem_filter.mp ht
      have htN : s + t + 2 ≤ N := by have := mem_range.mp htT; omega
      set i := Nat.log 2 (z (s + t))
      have hz : 2 ^ Nat.log 2 (z (s + t + 2)) ≤ z (s + t + 2) :=
        Nat.pow_log_le_self 2 (by have := hpos (s + t + 2) (by omega); omega)
      have hlz : i + r ≤ Nat.log 2 (z (s + t + 2)) := by
        simp only [hΔ, bz] at hr; omega
      have hy2 : z (s + t + 1) ≤ Dz z N₀ (z (s + t)) := hstep (s + t) (by omega) (by omega)
      have hz2 : z (s + t + 2) ≤ Dz z N₀ (z (s + t + 1)) := hstep (s + t + 1) (by omega) (by omega)
      rw [mem_biUnion]
      refine ⟨z (s + t), mem_Icc.mpr ⟨hpos (s + t) (by omega), hM (s + t) (by omega)⟩, ?_⟩
      rw [mem_product, mem_singleton, Yz, mem_filter, mem_Icc]
      exact ⟨rfl, ⟨hpos (s + t + 1) (by omega), hy2⟩,
        ((Nat.pow_le_pow_right (by norm_num) hlz).trans hz).trans hz2⟩
    have hinj' : Set.InjOn (fun t => (z (s + t), z (s + t + 1))) (T.filter (fun t => (r : ℤ) ≤ Δ t) : Set ℕ) := by
      intro a ha b hb hab
      simp only [Prod.mk.injEq] at hab
      have ha' := mem_range.mp (mem_filter.mp ha).1
      have hb' := mem_range.mp (mem_filter.mp hb).1
      have := hinj (s + a) (s + b) (by omega) (by omega) (by omega) (by omega) hab.1 hab.2
      omega
    have h1 := card_le_card_of_injOn _ hmaps hinj'
    have h2 := card_biUnion_le (s := Icc 1 M) (t := fun x => ({x} : Finset ℕ) ×ˢ Yz z N₀ x r)
    have h3 : (((Icc 1 M).sum (fun x => (({x} : Finset ℕ) ×ˢ Yz z N₀ x r).card) : ℕ) : ℝ) ≤
        ∑ x ∈ Icc 1 M, 2 * (Dz z N₀ x : ℝ) * H / (x * 2 ^ r) := by
      push_cast
      apply sum_le_sum
      intro x hx
      rw [card_product, card_singleton, one_mul]
      exact Yz_card N₀ M x r hpos' hM' (mem_Icc.mp hx).1
    have h4 : ∑ x ∈ Icc 1 M, 2 * (Dz z N₀ x : ℝ) * H / (x * 2 ^ r) = 2 * H * G / 2 ^ r := by
      rw [hG, Gz, mul_sum, sum_div]
      apply sum_congr rfl; intro x _; ring
    have h5 : (A r : ℝ) ≤ (((Icc 1 M).sum (fun x => (({x} : Finset ℕ) ×ˢ Yz z N₀ x r).card) : ℕ) : ℝ) := by
      exact_mod_cast h1.trans h2
    linarith
  have hcountR : ((N - 1 - s : ℕ) : ℝ) - ((Nat.log 2 (z (s + 1)) : ℕ) + (Nat.log 2 (z s) : ℕ)) ≤
      ∑ r ∈ range K, (A r : ℝ) := by exact_mod_cast hcount
  have hgeom : ∑ r ∈ range K, 2 * H * G / 2 ^ r ≤ 4 * H * G := by
    have : ∑ r ∈ range K, ((1 : ℝ) / 2) ^ r ≤ 2 := by
      have := geom_sum_eq (show ((1 : ℝ) / 2) ≠ 1 by norm_num) K
      rw [this]
      have : (0 : ℝ) ≤ ((1 : ℝ) / 2) ^ K := by positivity
      norm_num
      linarith
    calc ∑ r ∈ range K, 2 * H * G / 2 ^ r
        = 2 * H * G * ∑ r ∈ range K, ((1 : ℝ) / 2) ^ r := by
          rw [mul_sum]; apply sum_congr rfl; intro r _
          rw [div_pow, one_pow]; ring
      _ ≤ 2 * H * G * 2 := by apply mul_le_mul_of_nonneg_left this; positivity
      _ = 4 * H * G := by ring
  exact hcountR.trans ((sum_le_sum fun r _ => hAr r).trans hgeom)

/-- `∑_{j ≤ N} 1 / z j = H`. -/
theorem sum_inv_eq_Hz (N M : ℕ) (hM : ∀ t ≤ N, z t ≤ M) :
    ∑ j ∈ range (N + 1), (1 : ℝ) / z j = Hz z N M := by
  classical
  unfold Hz
  rw [← sum_fiberwise_of_maps_to (g := z) (t := range (M + 1))
    (fun j hj => mem_range.mpr (Nat.lt_succ_of_le (hM j (by simpa [Nat.lt_succ_iff] using hj))))]
  apply sum_congr rfl
  intro d _
  rw [sum_congr rfl (g := fun _ => (1 : ℝ) / d) (fun j hj => by rw [(mem_filter.mp hj).2])]
  rw [sum_const, nsmul_eq_mul]
  unfold oz
  ring

/-- `∑_{x ≤ M, d ∣ x} 1/x ≤ 𝔥_M / d`. -/
theorem sum_mult_inv_le (d M : ℕ) (hd : 0 < d) :
    ∑ x ∈ (Icc 1 M).filter (fun x => d ∣ x), (1 : ℝ) / x ≤ (1 / (d : ℝ)) * hn M := by
  classical
  have himg : (Icc 1 M).filter (fun x => d ∣ x) =
      ((Icc 1 M).filter (fun k => d * k ≤ M)).image (fun k => d * k) := by
    ext x
    simp only [mem_filter, mem_Icc, mem_image]
    constructor
    · rintro ⟨⟨h1, h2⟩, ⟨k, rfl⟩⟩
      have hk : 1 ≤ k := by
        rcases Nat.eq_zero_or_pos k with hk | hk
        · simp [hk] at h1
        · exact hk
      exact ⟨k, ⟨⟨hk, le_trans (Nat.le_mul_of_pos_left k hd) h2⟩, h2⟩, rfl⟩
    · rintro ⟨k, ⟨⟨hk1, _⟩, hdk⟩, rfl⟩
      exact ⟨⟨Nat.mul_pos hd hk1, hdk⟩, dvd_mul_right d k⟩
  rw [himg, sum_image (fun a _ b _ h => Nat.eq_of_mul_eq_mul_left hd h)]
  unfold hn
  rw [mul_sum]
  calc ∑ k ∈ (Icc 1 M).filter (fun k => d * k ≤ M), (1 : ℝ) / ((d * k : ℕ) : ℝ)
      = ∑ k ∈ (Icc 1 M).filter (fun k => d * k ≤ M), 1 / (d : ℝ) * (1 / (k : ℝ)) := by
        apply sum_congr rfl; intro k _; push_cast; rw [one_div_mul_one_div]
    _ ≤ ∑ k ∈ Icc 1 M, 1 / (d : ℝ) * (1 / (k : ℝ)) :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)

/-- ANS-023A (9): `G ≤ 𝔥_M H`. -/
theorem Gz_le (N M : ℕ) (hpos : ∀ t ≤ N, 1 ≤ z t) (hM : ∀ t ≤ N, z t ≤ M) :
    Gz z N M ≤ hn M * Hz z N M := by
  classical
  have hD : ∀ x, (Dz z N x : ℝ) / x = ∑ j ∈ range (N + 1), if z j ∣ x then (1 : ℝ) / x else 0 := by
    intro x; unfold Dz; rw [card_filter]; push_cast; rw [sum_div]
    apply sum_congr rfl; intro j _; split_ifs <;> simp
  unfold Gz
  simp_rw [hD]
  rw [sum_comm]
  calc ∑ j ∈ range (N + 1), ∑ x ∈ Icc 1 M, (if z j ∣ x then (1 : ℝ) / x else 0)
      ≤ ∑ j ∈ range (N + 1), (1 / (z j : ℝ)) * hn M := by
        apply sum_le_sum; intro j hj
        rw [← sum_filter]
        exact sum_mult_inv_le (z j) M (hpos j (by simpa [Nat.lt_succ_iff] using hj))
    _ = hn M * ∑ j ∈ range (N + 1), (1 : ℝ) / z j := by
        rw [mul_sum]; apply sum_congr rfl; intro j _; ring
    _ = hn M * Hz z N M := by rw [sum_inv_eq_Hz N M hM]

theorem hn_nonneg (M : ℕ) : 0 ≤ hn M := by unfold hn; exact sum_nonneg fun _ _ => by positivity

/-- `𝔥_M ≤ 1 + log M` (for `M ≥ 1`). -/
theorem hn_le_log (M : ℕ) : hn M ≤ 1 + Real.log M := by
  have e : hn M = (harmonic M : ℝ) := by
    unfold hn
    induction M with
    | zero => simp
    | succ n ih =>
      rw [sum_Icc_succ_top (by omega), ih, harmonic_succ]
      push_cast; ring
  rw [e]
  exact_mod_cast harmonic_le_one_add_log M

/-! ## A384336 -/

local notation3 "A" => OMA.S_oeis_a384336.a

/-- ANS-023A (4), first inequality, for A384336 (constant 4 for `e`), 0-based: `N − 2 ≤ 4 H G`. -/
theorem harm_a384336 (N M : ℕ) (hN : 2 ≤ N) (hM : ∀ t ≤ N + 1, A t ≤ M) :
    (N : ℝ) - 2 ≤ 4 * Hz (fun t => A t) N M * Gz (fun t => A t) N M := by
  have hpos : ∀ t ≤ N + 1, 1 ≤ A t := fun t _ => by
    rw [FactorCounting.Lag.a_eq_c_at]; exact FactorCounting.Lag.c_pos rfl t
  have h := harm_abstract (z := fun t => A t) (N + 1) N M 1 (by omega) (by omega) hpos hM
    (fun t ht1 ht => by
      rw [OMA.R_oeis_a384336_R1.successor_eq t (by omega), ← List.countP_eq_length_filter,
        List.countP_map]
      rw [show ((fun v => decide (v ∣ A t)) ∘ A) = (fun j => decide (A j ∣ A t)) from rfl,
        FactorCounting.countP_range_eq (fun j => A j ∣ A t) t]
      unfold Dz
      apply card_le_card
      intro j
      simp only [mem_filter, mem_range]
      omega)
    (fun a b ha hb _ _ h1 h2 => by
      have := FactorCounting.Lag.term_pair_injOn (g := id)
        (show a ∈ {n : ℕ | 1 ≤ n} from ha) (show b ∈ {n : ℕ | 1 ≤ n} from hb)
        (by simp only [Prod.mk.injEq]; rw [← FactorCounting.Lag.a_eq_c_at, ← FactorCounting.Lag.a_eq_c_at,
          ← FactorCounting.Lag.a_eq_c_at, ← FactorCounting.Lag.a_eq_c_at]; exact ⟨h1, h2⟩)
      exact this)
  have h2 : A 2 = 1 := by decide
  have h1 : A 1 = 2 := by decide
  have e : ((N + 1 - 1 - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
    rw [show N + 1 - 1 - 1 = N - 1 by omega, Nat.cast_sub (by omega)]; simp
  rw [e] at h
  simp only [show (1 : ℕ) + 1 = 2 from rfl, h2, h1] at h
  norm_num at h
  linarith

/-- **ANS-023A (4) for A384336** (constant 4): `N − 2 ≤ 4 𝔥_M H²` (0-based), i.e. `N' − 3 ≤ 4 𝔥_M H_{N'}²`. -/
theorem harm2_a384336 (N M : ℕ) (hN : 2 ≤ N) (hM : ∀ t ≤ N + 1, A t ≤ M) :
    (N : ℝ) - 2 ≤ 4 * hn M * Hz (fun t => A t) N M ^ 2 := by
  have hpos : ∀ t ≤ N, 1 ≤ A t := fun t _ => by
    rw [FactorCounting.Lag.a_eq_c_at]; exact FactorCounting.Lag.c_pos rfl t
  have h := harm_a384336 N M hN hM
  have hG := Gz_le (z := fun t => A t) N M hpos (fun t ht => hM t (by omega))
  have hH := Hz_nonneg (z := fun t => A t) N M
  calc (N : ℝ) - 2 ≤ 4 * Hz (fun t => A t) N M * Gz (fun t => A t) N M := h
    _ ≤ 4 * Hz (fun t => A t) N M * (hn M * Hz (fun t => A t) N M) :=
        mul_le_mul_of_nonneg_left hG (by positivity)
    _ = 4 * hn M * Hz (fun t => A t) N M ^ 2 := by ring

/-- Same with `𝔥_M ≤ 1 + log M`. -/
theorem harm2_a384336_log (N M : ℕ) (hN : 2 ≤ N) (hM : ∀ t ≤ N + 1, A t ≤ M) :
    (N : ℝ) - 2 ≤ 4 * (1 + Real.log M) * Hz (fun t => A t) N M ^ 2 := by
  have h := harm2_a384336 N M hN hM
  have hl := hn_le_log M
  have hH : 0 ≤ Hz (fun t => A t) N M ^ 2 := by positivity
  nlinarith

/-! ## The parent sequence A124056 -/

theorem harm2_parent (N M : ℕ) (hN : 1 ≤ N) (hM : ∀ t ≤ N + 1, FactorCounting.F t ≤ M) :
    (N : ℝ) ≤ 4 * hn M * Hz FactorCounting.F N M ^ 2 := by
  have h := harm_abstract (z := FactorCounting.F) (N + 1) N M 0 (by omega) (by omega)
    (fun t _ => FactorCounting.F_pos t) hM
    (fun t _ ht => by
      rw [FactorCounting.F_succ]
      exact FactorCounting.D_mono _ (by omega))
    (fun a b _ _ _ _ h1 h2 => FactorCounting.Parent.pair_inj h1 h2)
  have e : ((N + 1 - 1 - 0 : ℕ) : ℝ) = N := by simp
  rw [e] at h
  have hG := Gz_le (z := FactorCounting.F) N M (fun t _ => FactorCounting.F_pos t) (fun t ht => hM t (by omega))
  have hH := Hz_nonneg (z := FactorCounting.F) N M
  have h' : (N : ℝ) ≤ 4 * Hz FactorCounting.F N M * Gz FactorCounting.F N M := by
    simpa [FactorCounting.F_one, FactorCounting.F_zero] using h
  calc (N : ℝ) ≤ 4 * Hz FactorCounting.F N M * Gz FactorCounting.F N M := h'
    _ ≤ 4 * Hz FactorCounting.F N M * (hn M * Hz FactorCounting.F N M) :=
        mul_le_mul_of_nonneg_left hG (by positivity)
    _ = 4 * hn M * Hz FactorCounting.F N M ^ 2 := by ring

end FactorCounting.Harm2

#print axioms FactorCounting.Harm2.harm_abstract
#print axioms FactorCounting.Harm2.harm_a384336
#print axioms FactorCounting.Harm2.harm2_a384336
#print axioms FactorCounting.Harm2.harm2_a384336_log
#print axioms FactorCounting.Harm2.harm2_parent

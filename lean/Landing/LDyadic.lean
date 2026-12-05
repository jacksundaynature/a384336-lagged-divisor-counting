import Landing.PHarm
import Landing.LCapacity

/-!
# The dyadic two-step inequality for an abstract self-counting sequence, and its two instances

ANS-022A, Theorem 1. Let `z : ℕ → ℕ` have positive values `≤ M` on `[0, N]`, let `N₀ ≤ N`, and suppose that from an
index `s` on `z (t+1) ≤ #{j ≤ N₀ : z j ∣ z t}` (for `t + 1 ≤ N`) and consecutive pairs are distinct. With
`H = ∑_{d ≤ M} #{j ≤ N₀ : z j = d} / d` and `L = log₂ M + 1`:

    (N − 1 − s) − (⌊log₂ z (s+1)⌋ + ⌊log₂ z s⌋) ≤ 8 L² H².

* `dyadic_parent` (A124056, `s = 0`): if `F t ≤ M` for `t ≤ N + 1`, then `N ≤ 8 L² H²`, `H` over positions `0..N`.
* `dyadic_a384336` (A384336 in the 0-based indexing of the formal statement, `s = 1`): if `a t ≤ M` for
  `t ≤ N + 1`, then `N − 2 ≤ 8 L² H²`, `H` over positions `0..N`. In the 1-based indexing of ANS-022A
  (`N' = N + 1` terms in `H`, maximum over `N' + 1` terms) this is exactly `N' − 3 ≤ 8 L² H_{N'}²`, inequality (10).
-/

namespace FactorCounting.Dyadic

open Finset

variable (z : ℕ → ℕ)

/-- `#{j ≤ N : z j ∣ x}`. -/
def Dz (N x : ℕ) : ℕ := ((range (N + 1)).filter (fun j => z j ∣ x)).card

/-- `#{j ≤ N : z j = d}`. -/
def oz (N d : ℕ) : ℕ := ((range (N + 1)).filter (fun j => z j = d)).card

/-- `H = ∑_{d ≤ M} oz N d / d`. -/
noncomputable def Hz (N M : ℕ) : ℝ := ∑ d ∈ range (M + 1), (oz z N d : ℝ) / d

variable {z}

theorem Hz_nonneg (N M : ℕ) : 0 ≤ Hz z N M := by
  unfold Hz; exact sum_nonneg fun d _ => by positivity

theorem sum_Dz_le (N M Z : ℕ) (hpos : ∀ t ≤ N, 1 ≤ z t) (hM : ∀ t ≤ N, z t ≤ M) :
    (∑ x ∈ Icc 1 Z, (Dz z N x : ℝ)) ≤ Z * Hz z N M := by
  classical
  have hD : ∀ x, (Dz z N x : ℝ) = ∑ j ∈ range (N + 1), if z j ∣ x then (1 : ℝ) else 0 := by
    intro x; unfold Dz; rw [card_filter]; push_cast; rfl
  simp_rw [hD]
  rw [sum_comm]
  have hinner : ∀ j ∈ range (N + 1),
      (∑ x ∈ Icc 1 Z, if z j ∣ x then (1 : ℝ) else 0) ≤ (Z : ℝ) / z j := by
    intro j hj
    have hz := hpos j (by simpa [Nat.lt_succ_iff] using hj)
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    have hset : (Icc 1 Z).filter (fun x => z j ∣ x) = (range (Z + 1)).filter (fun n => 1 ≤ n ∧ z j ∣ n) := by
      ext n; simp only [mem_filter, mem_Icc, mem_range]; omega
    rw [hset]
    calc (((range (Z + 1)).filter (fun n => 1 ≤ n ∧ z j ∣ n)).card : ℝ)
        ≤ ((Z / z j : ℕ) : ℝ) := by exact_mod_cast FactorCounting.Parent.card_multiples (z j) Z hz
      _ ≤ (Z : ℝ) / z j := Nat.cast_div_le
  calc (∑ j ∈ range (N + 1), ∑ x ∈ Icc 1 Z, if z j ∣ x then (1 : ℝ) else 0)
      ≤ ∑ j ∈ range (N + 1), (Z : ℝ) / z j := sum_le_sum hinner
    _ = Z * ∑ j ∈ range (N + 1), (1 : ℝ) / z j := by
        rw [mul_sum]; apply sum_congr rfl; intro j _; ring
    _ = Z * Hz z N M := by
        congr 1
        unfold Hz
        rw [← sum_fiberwise_of_maps_to (g := z) (t := range (M + 1))
          (fun j hj => mem_range.mpr (Nat.lt_succ_of_le (hM j (by simpa [Nat.lt_succ_iff] using hj))))]
        apply sum_congr rfl
        intro d _
        rw [sum_congr rfl (g := fun _ => (1 : ℝ) / d) (fun j hj => by rw [(mem_filter.mp hj).2])]
        rw [sum_const, nsmul_eq_mul]
        unfold oz
        ring

theorem big_count_z (N M Z R : ℕ) (hpos : ∀ t ≤ N, 1 ≤ z t) (hM : ∀ t ≤ N, z t ≤ M) :
    (((Icc 1 Z).filter (fun x => R ≤ Dz z N x)).card : ℝ) * R ≤ Z * Hz z N M := by
  classical
  calc (((Icc 1 Z).filter (fun x => R ≤ Dz z N x)).card : ℝ) * R
      = ∑ _x ∈ (Icc 1 Z).filter (fun x => R ≤ Dz z N x), (R : ℝ) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ x ∈ (Icc 1 Z).filter (fun x => R ≤ Dz z N x), (Dz z N x : ℝ) := by
        apply sum_le_sum; intro x hx; exact_mod_cast (mem_filter.mp hx).2
    _ ≤ ∑ x ∈ Icc 1 Z, (Dz z N x : ℝ) :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)
    _ ≤ Z * Hz z N M := sum_Dz_le N M Z hpos hM

variable (z) in
def Xz (N M i R : ℕ) : Finset ℕ :=
  (range (M + 1)).filter (fun x => Nat.log 2 x = i ∧ 1 ≤ x ∧ R ≤ Dz z N x)

theorem Xz_card (N M i R : ℕ) (hpos : ∀ t ≤ N, 1 ≤ z t) (hM : ∀ t ≤ N, z t ≤ M) (hR : 0 < R) :
    ((Xz z N M i R).card : ℝ) ≤ 2 ^ (i + 1) * Hz z N M / R := by
  classical
  have hsub : Xz z N M i R ⊆ (Icc 1 (2 ^ (i + 1))).filter (fun x => R ≤ Dz z N x) := by
    intro x hx
    simp only [Xz, mem_filter, mem_range] at hx
    obtain ⟨-, hlog, hx1, hRx⟩ := hx
    simp only [mem_filter, mem_Icc]
    have := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) x
    rw [hlog] at this
    exact ⟨⟨hx1, this.le⟩, hRx⟩
  have h1 := big_count_z N M (2 ^ (i + 1)) R hpos hM
  have h2 : ((Xz z N M i R).card : ℝ) ≤
      (((Icc 1 (2 ^ (i + 1))).filter (fun x => R ≤ Dz z N x)).card : ℝ) := by
    exact_mod_cast card_le_card hsub
  have hR' : (0 : ℝ) < R := by exact_mod_cast hR
  rw [le_div_iff₀ hR']
  push_cast at h1
  nlinarith

variable (z) in
def bz (t : ℕ) : ℤ := (Nat.log 2 (z t) : ℤ)

theorem telescope_z (s n : ℕ) :
    ∑ t ∈ range n, (bz z (s + t + 2) - bz z (s + t)) =
      bz z (s + n + 1) + bz z (s + n) - bz z (s + 1) - bz z s := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih]
    rw [show s + (n + 1) + 1 = s + n + 2 by ring, show s + (n + 1) = s + n + 1 by ring]
    ring

/-- **The abstract dyadic two-step inequality.** -/
theorem dyadic_abstract (N N₀ M s : ℕ) (hN₀ : N₀ ≤ N) (hsN : s + 2 ≤ N) (hpos : ∀ t ≤ N, 1 ≤ z t)
    (hM : ∀ t ≤ N, z t ≤ M)
    (hstep : ∀ t, s ≤ t → t + 1 ≤ N → z (t + 1) ≤ Dz z N₀ (z t))
    (hinj : ∀ a b, s ≤ a → s ≤ b → a + 1 ≤ N → b + 1 ≤ N → z a = z b → z (a + 1) = z (b + 1) → a = b) :
    ((N - 1 - s : ℕ) : ℝ) - ((Nat.log 2 (z (s + 1)) : ℕ) + (Nat.log 2 (z s) : ℕ)) ≤
      8 * ((Nat.log 2 M + 1 : ℕ) : ℝ) ^ 2 * Hz z N₀ M ^ 2 := by
  classical
  have hpos' : ∀ t ≤ N₀, 1 ≤ z t := fun t ht => hpos t (ht.trans hN₀)
  have hM' : ∀ t ≤ N₀, z t ≤ M := fun t ht => hM t (ht.trans hN₀)
  set L := Nat.log 2 M + 1 with hL
  set H := Hz z N₀ M with hH
  have hH0 : 0 ≤ H := Hz_nonneg N₀ M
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
          rw [hsumΔ]; simp only [bz, sum_const, card_range, hT, nsmul_eq_mul, mul_one]; push_cast
          simp only [bz] at hb0; omega
      _ = ∑ t ∈ T, (1 + Δ t) := by rw [sum_add_distrib]
      _ ≤ _ := sum_le_sum hpt
  have hAr : ∀ r, (A r : ℝ) ≤ L ^ 2 * (4 * H ^ 2 / 2 ^ r) := by
    intro r
    set P := (range L ×ˢ range L).biUnion
      (fun ij => Xz z N₀ M ij.1 (2 ^ ij.2) ×ˢ Xz z N₀ M ij.2 (2 ^ (ij.1 + r))) with hP
    have hmaps : ∀ t ∈ T.filter (fun t => (r : ℤ) ≤ Δ t), (z (s + t), z (s + t + 1)) ∈ P := by
      intro t ht
      obtain ⟨htT, hr⟩ := mem_filter.mp ht
      have htN : s + t + 2 ≤ N := by have := mem_range.mp htT; omega
      set i := Nat.log 2 (z (s + t))
      set j := Nat.log 2 (z (s + t + 1))
      have hy : 2 ^ j ≤ z (s + t + 1) := Nat.pow_log_le_self 2 (by have := hpos (s + t + 1) (by omega); omega)
      have hz : 2 ^ Nat.log 2 (z (s + t + 2)) ≤ z (s + t + 2) :=
        Nat.pow_log_le_self 2 (by have := hpos (s + t + 2) (by omega); omega)
      have hlz : i + r ≤ Nat.log 2 (z (s + t + 2)) := by
        simp only [hΔ, bz] at hr; omega
      have hy2 : z (s + t + 1) ≤ Dz z N₀ (z (s + t)) := hstep (s + t) (by omega) (by omega)
      have hz2 : z (s + t + 2) ≤ Dz z N₀ (z (s + t + 1)) := hstep (s + t + 1) (by omega) (by omega)
      simp only [hP, mem_biUnion, mem_product, mem_range, Xz, mem_filter]
      refine ⟨(i, j), ⟨hlogle (s + t) (by omega), hlogle (s + t + 1) (by omega)⟩, ?_, ?_⟩
      · exact ⟨Nat.lt_succ_of_le (hM (s + t) (by omega)), rfl, hpos (s + t) (by omega), hy.trans hy2⟩
      · exact ⟨Nat.lt_succ_of_le (hM (s + t + 1) (by omega)), rfl, hpos (s + t + 1) (by omega),
          ((Nat.pow_le_pow_right (by norm_num) hlz).trans hz).trans hz2⟩
    have hinj' : Set.InjOn (fun t => (z (s + t), z (s + t + 1))) (T.filter (fun t => (r : ℤ) ≤ Δ t) : Set ℕ) := by
      intro a ha b hb hab
      simp only [Prod.mk.injEq] at hab
      have ha' := mem_range.mp (mem_filter.mp ha).1
      have hb' := mem_range.mp (mem_filter.mp hb).1
      have := hinj (s + a) (s + b) (by omega) (by omega) (by omega) (by omega) hab.1 hab.2
      omega
    have h1 := card_le_card_of_injOn _ hmaps hinj'
    have h2 := card_biUnion_le (s := range L ×ˢ range L)
      (t := fun ij => Xz z N₀ M ij.1 (2 ^ ij.2) ×ˢ Xz z N₀ M ij.2 (2 ^ (ij.1 + r)))
    have h3 : (((range L ×ˢ range L).sum
        (fun ij => (Xz z N₀ M ij.1 (2 ^ ij.2) ×ˢ Xz z N₀ M ij.2 (2 ^ (ij.1 + r))).card) : ℕ) : ℝ) ≤
        ∑ _ij ∈ range L ×ˢ range L, 4 * H ^ 2 / 2 ^ r := by
      push_cast
      apply sum_le_sum
      intro ij _
      rw [card_product]
      push_cast
      have hx := Xz_card N₀ M ij.1 (2 ^ ij.2) hpos' hM' (by positivity)
      have hy := Xz_card N₀ M ij.2 (2 ^ (ij.1 + r)) hpos' hM' (by positivity)
      push_cast at hx hy
      have hx0 : (0 : ℝ) ≤ (Xz z N₀ M ij.1 (2 ^ ij.2)).card := by positivity
      calc ((Xz z N₀ M ij.1 (2 ^ ij.2)).card : ℝ) * (Xz z N₀ M ij.2 (2 ^ (ij.1 + r))).card
          ≤ (2 ^ (ij.1 + 1) * H / 2 ^ ij.2) * (2 ^ (ij.2 + 1) * H / 2 ^ (ij.1 + r)) :=
            mul_le_mul hx hy (by positivity) (le_trans hx0 hx)
        _ = 4 * H ^ 2 / 2 ^ r := by field_simp; ring
    rw [sum_const, card_product, card_range, nsmul_eq_mul] at h3
    have h4 : (A r : ℝ) ≤ ((range L ×ˢ range L).sum
        (fun ij => (Xz z N₀ M ij.1 (2 ^ ij.2) ×ˢ Xz z N₀ M ij.2 (2 ^ (ij.1 + r))).card) : ℕ) := by
      exact_mod_cast h1.trans h2
    calc (A r : ℝ) ≤ _ := h4
      _ ≤ ((L * L : ℕ) : ℝ) * (4 * H ^ 2 / 2 ^ r) := h3
      _ = L ^ 2 * (4 * H ^ 2 / 2 ^ r) := by push_cast; ring
  have hcountR : ((N - 1 - s : ℕ) : ℝ) - ((Nat.log 2 (z (s + 1)) : ℕ) + (Nat.log 2 (z s) : ℕ)) ≤
      ∑ r ∈ range K, (A r : ℝ) := by exact_mod_cast hcount
  have hgeom : ∑ r ∈ range K, (L : ℝ) ^ 2 * (4 * H ^ 2 / 2 ^ r) ≤ 8 * (L : ℝ) ^ 2 * H ^ 2 := by
    have : ∑ r ∈ range K, ((1 : ℝ) / 2) ^ r ≤ 2 := by
      have := geom_sum_eq (show ((1 : ℝ) / 2) ≠ 1 by norm_num) K
      rw [this]
      have : (0 : ℝ) ≤ ((1 : ℝ) / 2) ^ K := by positivity
      norm_num
      linarith
    calc ∑ r ∈ range K, (L : ℝ) ^ 2 * (4 * H ^ 2 / 2 ^ r)
        = 4 * (L : ℝ) ^ 2 * H ^ 2 * ∑ r ∈ range K, ((1 : ℝ) / 2) ^ r := by
          rw [mul_sum]; apply sum_congr rfl; intro r _
          rw [div_pow, one_pow]; ring
      _ ≤ 4 * (L : ℝ) ^ 2 * H ^ 2 * 2 := by apply mul_le_mul_of_nonneg_left this; positivity
      _ = 8 * (L : ℝ) ^ 2 * H ^ 2 := by ring
  exact hcountR.trans ((sum_le_sum fun r _ => hAr r).trans hgeom)

/-! ## The parent sequence A124056 -/

theorem dyadic_parent (N M : ℕ) (hN : 1 ≤ N) (hM : ∀ t ≤ N + 1, FactorCounting.F t ≤ M) :
    (N : ℝ) ≤ 8 * ((Nat.log 2 M + 1 : ℕ) : ℝ) ^ 2 * Hz FactorCounting.F N M ^ 2 := by
  have h := dyadic_abstract (z := FactorCounting.F) (N + 1) N M 0 (by omega) (by omega)
    (fun t _ => FactorCounting.F_pos t) hM
    (fun t _ ht => by
      rw [FactorCounting.F_succ]
      exact FactorCounting.D_mono _ (by omega))
    (fun a b _ _ _ _ h1 h2 => FactorCounting.Parent.pair_inj h1 h2)
  have e : ((N + 1 - 1 - 0 : ℕ) : ℝ) = N := by simp
  rw [e] at h
  simpa [FactorCounting.F_one, FactorCounting.F_zero] using h

/-! ## A384336 -/

local notation3 "A" => OMA.S_oeis_a384336.a

theorem dyadic_a384336 (N M : ℕ) (hN : 2 ≤ N) (hM : ∀ t ≤ N + 1, A t ≤ M) :
    (N : ℝ) - 2 ≤ 8 * ((Nat.log 2 M + 1 : ℕ) : ℝ) ^ 2 * Hz (fun t => A t) N M ^ 2 := by
  have hpos : ∀ t ≤ N + 1, 1 ≤ A t := fun t _ => by
    rw [FactorCounting.Lag.a_eq_c_at]; exact FactorCounting.Lag.c_pos rfl t
  have h := dyadic_abstract (z := fun t => A t) (N + 1) N M 1 (by omega) (by omega) hpos hM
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
  push_cast
  linarith

end FactorCounting.Dyadic

#print axioms FactorCounting.Dyadic.dyadic_parent
#print axioms FactorCounting.Dyadic.dyadic_a384336

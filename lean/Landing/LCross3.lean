import Landing.LCross2

/-!
# The unconditional occupancy envelope and the crossing estimate (note 13, 3.3, 3.5, 4.2, 4.3)

0-based. `AN N X = #{j ≤ N : A j ≤ X}`.

* `AN_le_uncond`: `AN N X ≤ 4 a_N X^{z_N}` with `a_N = 1 + R_N (C (N+2) 3 + 2)`, `z_N = log₂ R_N + 3` (3.3).
* `Gcount N K = #{j ≤ N + 1 : 3 ∤ A j, 4 ∤ A j, Ω(A j) ≤ K}`; `Gcount_le` (under `h5`):
  `Gcount N K ≤ 1 + AN (N + 2) (Lam c K)` (3.5).
* `crossing_count`: for any value set `Φ`, `C N x ≤ 1 + #{1 ≤ v ≤ F N x − 1 : v ∉ Φ} + #{j ≤ N+1 : A j ∈ Φ}`.
* `nonS_density`: `#{1 ≤ v ≤ y : 3 ∣ v ∨ 4 ∣ v} ≤ y/2 + 1`.
* **`crossing`**: if `#{1 ≤ v ≤ y : Ω v > K} ≤ y/34` for all `y ≤ N`, then for every `x ≥ 1`,
  `C N x ≤ (17/8)(Gcount N K + 2) + (9/8) Σ_{d proper} C N d` (4.2, κ = 9/8).
-/

namespace FactorCounting.Cross

open Finset FactorCounting.Adjoin FactorCounting.Return

local notation3 "A" => OMA.S_oeis_a384336.a

/-! ## The unconditional envelope -/

theorem C_zero (N : ℕ) : C N 0 = 0 := by
  unfold C; rw [card_eq_zero, filter_eq_empty_iff]
  intro j _ h; have := FactorCounting.Occupancy.A_pos j; omega

theorem AN_eq_Icc (N X : ℕ) : AN N X = ∑ v ∈ Icc 1 X, C N v := by
  rw [AN_eq_sum]
  have e : range (X + 1) = insert 0 (Icc 1 X) := by
    ext v; simp only [mem_range, mem_insert, mem_Icc]; omega
  rw [e, sum_insert (by simp), C_zero, zero_add]

/-- A weighted sum bound gives an occupancy bound: `Σ_{v ≤ X} C v ≤ X^s Σ_{v ≤ X} C v v^{-s}`. -/
theorem AN_le_rpow (N X : ℕ) (s : ℝ) (hs : 0 ≤ s) :
    (AN N X : ℝ) ≤ (X : ℝ) ^ s * ∑ v ∈ Icc 1 X, (C N v : ℝ) * (v : ℝ) ^ (-s) := by
  rw [AN_eq_Icc, Nat.cast_sum, mul_sum]
  apply sum_le_sum
  intro v hv
  have hv1 : (1 : ℝ) ≤ v := by exact_mod_cast (mem_Icc.mp hv).1
  have hvX : (v : ℝ) ≤ X := by exact_mod_cast (mem_Icc.mp hv).2
  have hvpos : (0 : ℝ) < v := by linarith
  have h1 : (1 : ℝ) ≤ (X : ℝ) ^ s * (v : ℝ) ^ (-s) := by
    rw [Real.rpow_neg hvpos.le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos hvpos s), one_mul]
    exact Real.rpow_le_rpow hvpos.le hvX hs
  have hC : (0 : ℝ) ≤ C N v := Nat.cast_nonneg _
  nlinarith

/-- The exponent `z_N = log₂ R_N + 3`. -/
def zN (N : ℕ) : ℕ := Nat.log 2 (RN N) + 3

theorem zeta1_small_gen (R : ℕ) :
    (R : ℝ) * ((2 : ℝ) ^ (-((Nat.log 2 R + 3 : ℕ) : ℝ)) * (1 + 2 / (((Nat.log 2 R + 3 : ℕ) : ℝ) - 1))) ≤ 1 / 2 := by
  obtain ⟨L, hL⟩ : ∃ L, L = Nat.log 2 R := ⟨_, rfl⟩
  rw [← hL]
  have hR : R < 2 ^ (L + 1) := by rw [hL]; exact Nat.lt_pow_succ_log_self (by norm_num) _
  have hRr : (R : ℝ) < 2 ^ (L + 1) := by exact_mod_cast hR
  have hz : (((L + 3 : ℕ)) : ℝ) = (L : ℝ) + 3 := by push_cast; ring
  rw [hz]
  have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg _
  have h2 : 2 / ((L : ℝ) + 3 - 1) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
  have hpow : (2 : ℝ) ^ (-((L : ℝ) + 3)) = 1 / (4 * 2 ^ (L + 1)) := by
    rw [Real.rpow_neg (by norm_num), show (L : ℝ) + 3 = ((L + 3 : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_natCast, one_div, show L + 3 = (L + 1) + 2 by omega, pow_add]
    ring
  rw [hpow]
  have hpos : (0 : ℝ) < 2 ^ (L + 1) := by positivity
  have hR0 : (0 : ℝ) ≤ R := Nat.cast_nonneg _
  have h1 : (R : ℝ) * (1 / (4 * 2 ^ (L + 1))) ≤ 1 / 4 := by
    rw [mul_one_div, div_le_iff₀ (by positivity)]; linarith
  have hb : 0 ≤ (R : ℝ) * (1 / (4 * 2 ^ (L + 1))) := by positivity
  calc (R : ℝ) * (1 / (4 * 2 ^ (L + 1)) * (1 + 2 / ((L : ℝ) + 3 - 1)))
      = (R : ℝ) * (1 / (4 * 2 ^ (L + 1))) * (1 + 2 / ((L : ℝ) + 3 - 1)) := by ring
    _ ≤ 1 / 4 * 2 := mul_le_mul h1 (by linarith)
        (by have : 0 ≤ 2 / ((L : ℝ) + 3 - 1) := div_nonneg (by norm_num) (by linarith); linarith) (by norm_num)
    _ = 1 / 2 := by norm_num

theorem RN_ge_one (N : ℕ) : 1 ≤ RN N := by unfold RN; omega

/-- **Unconditional occupancy envelope** (note 13, 3.3). -/
theorem AN_le_uncond (N X : ℕ) :
    (AN N X : ℝ) ≤ 4 * ((1 + RN N * (C (N + 2) 3 + 2) : ℕ) : ℝ) * (X : ℝ) ^ (zN N : ℝ) := by
  have hsmall := zeta1_small_gen (RN N)
  have hrec : ∀ n, 1 ≤ n → n ≤ X → (C N n : ℝ) ≤ (1 + RN N * (C (N + 2) 3 + 2) : ℕ) +
      (RN N : ℝ) * ∑ d ∈ n.properDivisors, (C N d : ℝ) := by
    intro n hn _
    have := inv_uncond N n hn
    exact_mod_cast this
  have hR1 := RN_ge_one N
  obtain ⟨a, ha⟩ : ∃ a, a = 1 + RN N * (C (N + 2) 3 + 2) := ⟨_, rfl⟩
  rw [← ha] at hrec ⊢
  obtain ⟨R, hR⟩ : ∃ R, R = RN N := ⟨_, rfl⟩
  rw [← hR] at hsmall hrec hR1
  have hz : zN N = Nat.log 2 R + 3 := by rw [hR]; rfl
  rw [hz]
  obtain ⟨z, hzdef⟩ : ∃ z : ℝ, z = ((Nat.log 2 R + 3 : ℕ) : ℝ) := ⟨_, rfl⟩
  rw [← hzdef] at hsmall ⊢
  have hz3 : (3 : ℝ) ≤ z := by rw [hzdef]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) (Nat.log 2 R)]
  obtain ⟨ζ₁, hζdef⟩ : ∃ ζ₁ : ℝ, ζ₁ = (2 : ℝ) ^ (-z) * (1 + 2 / (z - 1)) := ⟨_, rfl⟩
  rw [← hζdef] at hsmall
  have hζpos : 0 ≤ ζ₁ := by
    rw [hζdef]; apply mul_nonneg (by positivity)
    have : 0 ≤ 2 / (z - 1) := div_nonneg (by norm_num) (by linarith)
    linarith
  have hR1r : (1 : ℝ) ≤ R := by exact_mod_cast hR1
  have ha0 : (0 : ℝ) ≤ (a : ℝ) := Nat.cast_nonneg _
  have hdir := FactorCounting.Num.dirichlet_induction (fun n => (C N n : ℝ)) (a : ℝ) (R : ℝ) z ζ₁
    (fun n => Nat.cast_nonneg _) ha0 (Nat.cast_nonneg _) (by linarith)
    (fun Y => by rw [hζdef]; exact FactorCounting.Num.zeta_tail z (by linarith) Y) (by linarith) X hrec
  clear hrec
  have hζR : ζ₁ ≤ R * ζ₁ := le_mul_of_one_le_left hζpos hR1r
  have hden : (a : ℝ) * (1 + ζ₁) / (1 - R * ζ₁) ≤ 4 * a := by
    rw [div_le_iff₀ (by linarith)]
    have h1 : (a : ℝ) * (1 + ζ₁) ≤ a * 2 := mul_le_mul_of_nonneg_left (by linarith) ha0
    have h2 : (a : ℝ) * (R * ζ₁) ≤ a * (1 / 2) := mul_le_mul_of_nonneg_left hsmall ha0
    linarith
  have hA := AN_le_rpow N X z (by linarith)
  have hXz : 0 ≤ (X : ℝ) ^ z := by positivity
  calc (AN N X : ℝ) ≤ (X : ℝ) ^ z * ∑ v ∈ Icc 1 X, (C N v : ℝ) * (v : ℝ) ^ (-z) := hA
    _ ≤ (X : ℝ) ^ z * (4 * a) := mul_le_mul_of_nonneg_left (hdir.trans hden) hXz
    _ = 4 * a * (X : ℝ) ^ z := by ring

/-! ## Low-rank values outside `3ℕ ∪ 4ℕ` -/

/-- `Gcount N K = #{j ≤ N + 1 : 3 ∤ A j, 4 ∤ A j, Ω(A j) ≤ K}`. -/
def Gcount (N K : ℕ) : ℕ :=
  ((range (N + 2)).filter (fun j => ¬ 3 ∣ A j ∧ ¬ 4 ∣ A j ∧ (A j).primeFactorsList.length ≤ K)).card

section W2

variable (h5 : ¬ {i : ℕ | A i = 5}.Infinite)
include h5

theorem Gcount_le : ∃ c, ∀ N K, Gcount N K ≤ 1 + AN (N + 2) (Lam c K) := by
  classical
  obtain ⟨c, hc⟩ := F_le_Lam h5
  refine ⟨c, fun N K => ?_⟩
  unfold Gcount
  set S := (range (N + 2)).filter (fun j => ¬ 3 ∣ A j ∧ ¬ 4 ∣ A j ∧ (A j).primeFactorsList.length ≤ K)
  have hsub : S ⊆ {0} ∪ S.filter (fun j => 1 ≤ j) := by
    intro j hj; simp only [mem_union, mem_singleton, mem_filter]; by_cases h : j = 0
    · left; exact h
    · right; exact ⟨hj, by omega⟩
  have h1 := (card_le_card hsub).trans (card_union_le _ _)
  have h2 : (S.filter (fun j => 1 ≤ j)).card ≤ AN (N + 2) (Lam c K) := by
    unfold AN Cs
    apply card_le_card_of_injOn (fun j => j + 1)
    · intro j hj
      simp only [S, coe_filter, mem_filter, mem_range, Set.mem_ofPred_eq] at hj
      obtain ⟨⟨hjN, h3, h4, hK⟩, hj1⟩ := hj
      have e := succ_F j hj1
      have hF := hc j (A j) (FactorCounting.Occupancy.A_pos j) h3 h4
      have hL := Lam_mono c hK
      simp only [coe_filter, mem_range, Set.mem_ofPred_eq]
      exact ⟨by omega, by omega⟩
    · intro j _ j' _ he; simp only at he; omega
  simp only [card_singleton] at h1
  omega

end W2

/-! ## The crossing count -/

theorem crossing_count (N x : ℕ) (Φ : ℕ → Prop) [DecidablePred Φ] :
    C N x ≤ 1 + ((Icc 1 (Return.F N x - 1)).filter (fun v => ¬ Φ v)).card +
      ((range (N + 2)).filter (fun j => Φ (A j))).card := by
  classical
  set E := (Icc 1 N).filter (fun t => A t = x) with hE
  have hCE : C N x ≤ 1 + E.card := by
    unfold C
    have hsub : (range (N + 1)).filter (fun j => A j = x) ⊆ {0} ∪ E := by
      intro j hj
      simp only [mem_filter, mem_range] at hj
      simp only [mem_union, mem_singleton, hE, mem_filter, mem_Icc]
      by_cases h : j = 0
      · left; exact h
      · right; exact ⟨⟨by omega, by omega⟩, hj.2⟩
    have := (card_le_card hsub).trans (card_union_le _ _)
    simp only [card_singleton] at this
    omega
  have hout : ∀ t ∈ E, 1 ≤ A (t + 1) ∧ A (t + 1) ≤ Return.F N x - 1 := by
    intro t ht
    simp only [hE, mem_filter, mem_Icc] at ht
    have e := succ_F t ht.1.1
    rw [ht.2] at e
    have := Return.F_mono x (show t ≤ N by omega)
    exact ⟨FactorCounting.Occupancy.A_pos _, by omega⟩
  have hsplit : E.card = (E.filter (fun t => ¬ Φ (A (t + 1)))).card + (E.filter (fun t => Φ (A (t + 1)))).card := by
    have := card_filter_add_card_filter_not (s := E) (fun t => Φ (A (t + 1)))
    omega
  have h1 : (E.filter (fun t => ¬ Φ (A (t + 1)))).card ≤ ((Icc 1 (Return.F N x - 1)).filter (fun v => ¬ Φ v)).card := by
    apply card_le_card_of_injOn (fun t => A (t + 1))
    · intro t ht
      simp only [coe_filter, Set.mem_ofPred_eq] at ht
      have := hout t ht.1
      simp only [coe_filter, mem_Icc, Set.mem_ofPred_eq]
      exact ⟨⟨this.1, this.2⟩, ht.2⟩
    · intro t ht t' ht' he
      simp only [hE, coe_filter, mem_filter, mem_Icc, Set.mem_ofPred_eq] at ht ht'
      exact out_inj ht.1.1.1 ht'.1.1.1 ht.1.2 ht'.1.2 he
  have h2 : (E.filter (fun t => Φ (A (t + 1)))).card ≤ ((range (N + 2)).filter (fun j => Φ (A j))).card := by
    apply card_le_card_of_injOn (fun t => t + 1)
    · intro t ht
      simp only [hE, coe_filter, mem_filter, mem_Icc, Set.mem_ofPred_eq] at ht
      simp only [coe_filter, mem_range, Set.mem_ofPred_eq]
      exact ⟨by omega, ht.2⟩
    · intro t _ t' _ he; simp only at he; omega
  omega

/-- `#{1 ≤ v ≤ y : 3 ∣ v ∨ 4 ∣ v} ≤ y/2 + 1`. -/
theorem S_density (y : ℕ) : ((Icc 1 y).filter (fun v => 3 ∣ v ∨ 4 ∣ v)).card ≤ y / 2 + 1 := by
  rw [show Icc 1 y = Ioc 0 y from rfl]
  have e1 : (Ioc 0 y).filter (fun v => 3 ∣ v ∨ 4 ∣ v) =
      (Ioc 0 y).filter (fun v => 3 ∣ v) ∪ (Ioc 0 y).filter (fun v => 4 ∣ v) := filter_or _ _ _
  have hu := card_union_add_card_inter ((Ioc 0 y).filter (fun v => 3 ∣ v)) ((Ioc 0 y).filter (fun v => 4 ∣ v))
  have hi : (Ioc 0 y).filter (fun v => 3 ∣ v) ∩ (Ioc 0 y).filter (fun v => 4 ∣ v) =
      (Ioc 0 y).filter (fun v => 12 ∣ v) := by
    ext v
    simp only [mem_inter, mem_filter]
    constructor
    · rintro ⟨⟨h, h3⟩, -, h4⟩
      exact ⟨h, Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) h3 h4⟩
    · rintro ⟨h, h12⟩
      exact ⟨⟨h, (Dvd.intro 4 rfl).trans h12⟩, h, (Dvd.intro_left 3 rfl).trans h12⟩
  have c3 := Nat.Ioc_filter_dvd_card_eq_div y 3
  have c4 := Nat.Ioc_filter_dvd_card_eq_div y 4
  have c12 := Nat.Ioc_filter_dvd_card_eq_div y 12
  rw [hi] at hu
  rw [e1]
  omega

/-- **Crossing estimate** (note 13, 4.2) with κ = 9/8, under a rank-tail hypothesis. -/
theorem crossing (N K x : ℕ) (hx : 1 ≤ x)
    (htail : ∀ y, y ≤ N → (((Icc 1 y).filter (fun v => K < v.primeFactorsList.length)).card : ℝ) ≤ y / 34) :
    (C N x : ℝ) ≤ 17 / 8 * (Gcount N K + 2) + 9 / 8 * ∑ d ∈ x.properDivisors, (C N d : ℝ) := by
  classical
  have hc := crossing_count N x (fun v => ¬ 3 ∣ v ∧ ¬ 4 ∣ v ∧ v.primeFactorsList.length ≤ K)
  set y := Return.F N x - 1 with hy
  have hyN : y ≤ N := by have := Return.F_le N x; omega
  have hsub : (Icc 1 y).filter (fun v => ¬ (¬ 3 ∣ v ∧ ¬ 4 ∣ v ∧ v.primeFactorsList.length ≤ K)) ⊆
      (Icc 1 y).filter (fun v => 3 ∣ v ∨ 4 ∣ v) ∪ (Icc 1 y).filter (fun v => K < v.primeFactorsList.length) := by
    intro v hv
    simp only [mem_filter, mem_union] at hv ⊢
    by_cases h3 : 3 ∣ v
    · left; exact ⟨hv.1, Or.inl h3⟩
    · by_cases h4 : 4 ∣ v
      · left; exact ⟨hv.1, Or.inr h4⟩
      · right; exact ⟨hv.1, by push Not at hv; omega⟩
  have hb := (card_le_card hsub).trans (card_union_le _ _)
  have hS := S_density y
  have ht := htail y hyN
  have hG : ((range (N + 2)).filter (fun j => ¬ 3 ∣ A j ∧ ¬ 4 ∣ A j ∧ (A j).primeFactorsList.length ≤ K)).card
      = Gcount N K := rfl
  rw [hG] at hc
  have hP := P_eq_sum N x (by omega)
  have hCF := C_le_F N x
  -- real arithmetic
  have hcR : (C N x : ℝ) ≤ 1 + ((y / 2 + 1 : ℕ) : ℝ) +
      (((Icc 1 y).filter (fun v => K < v.primeFactorsList.length)).card : ℝ) + Gcount N K := by
    have : C N x ≤ 1 + (y / 2 + 1 + ((Icc 1 y).filter (fun v => K < v.primeFactorsList.length)).card) +
        Gcount N K := by omega
    exact_mod_cast (this.trans_eq (by ring))
  have hy2 : (((y / 2 : ℕ)) : ℝ) ≤ y / 2 := Nat.cast_div_le
  have hyCP : (y : ℝ) ≤ C N x + ∑ d ∈ x.properDivisors, (C N d : ℝ) := by
    have : y ≤ C N x + ∑ d ∈ x.properDivisors, C N d := by omega
    exact_mod_cast this
  push_cast at hcR
  nlinarith

end FactorCounting.Cross

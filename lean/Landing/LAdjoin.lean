import Landing.LOccupancy
import Landing.LEmitter

/-!
# Adjoining a large prime (ANS-027A): Lemma 3, Theorem 4, and "5 or 12", "5 or 16 recurs"

Indexing is 0-based (`A i = a(i+1)`); `C n v = #{j ≤ n : A j = v}`. The hypothesis "W₂" of ANS-027A is only
"5 occurs finitely often"; below it is the assumption `h5 : ¬ {i | A i = 5}.Infinite`, so every theorem is
unconditional.

* Cutoffs under `h5` (ANS-027A Lemma 1, for the values used): `primes_le_two` (large primes are visited at most
  twice), `fin7`, `fin10`, `fin11`, `fin13`, `fin14`, `cutoff`.
* Deliveries: `sA x` / `sB x` is the position of the visit of 3 / 4 whose successor is `x`; both streams are
  increasing (`sA_lt`, `sB_lt`).
* `cube_le_pi4`: `n³ ≤ π(n)⁴` for `n ≥ 2³⁰` (from `2ⁿ ≤ (n+1)·lcm(1..n)` in Mathlib's Chebyshev file).
* **Lemma 3** (`I1`, `I2`, `I3`, `lemma3`, `sep`): with `U = C n 3`, `V = C n 4`, `W = C n 6`:
  `π(V+4) ≤ U + 4` (unconditional), `π(W) ≤ U + c`, the pair count of first visits of `pq`, hence
  `∀ k, eventually k(V+4) ≤ U`, and `sA (k q) < sB q` for large primes `q`.
* **Theorem 4, `2p` part** (`mu2p`): large primes `p` have `2p` visited at most twice.
* **Theorem 4, `pq` part**: `mu_pq_ne3` (for all large primes `p < q`, the count of `pq` is not eventually 3) and
  `mu_pq` (for fixed large `p` and large `q`, `pq` is visited at most twice).
* **Corollary 6** (`five_or_twelve`, `five_or_sixteen`): 5 or 12, and 5 or 16, occur infinitely often.

Not formalized: the table of Lemma 2 for general `pq` (so "μ(pq) ∈ {2, 6}" itself), and the full tables of
Theorem 5.
-/

namespace FactorCounting.Adjoin

open Finset FactorCounting.Lag OMA.R_oeis_a384336_R1

local notation3 "A" => OMA.S_oeis_a384336.a

/-! ## Counts -/

/-- Number of positions `j ≤ n` whose value satisfies `P`. -/
def Cs (n : ℕ) (P : ℕ → Prop) [DecidablePred P] : ℕ := ((range (n + 1)).filter (fun j => P (A j))).card

/-- Inclusive occurrence count of `v` among positions `0..n`. -/
def C (n v : ℕ) : ℕ := ((range (n + 1)).filter (fun j => A j = v)).card

theorem Cs_eq_C (n v : ℕ) : Cs n (· = v) = C n v := rfl

theorem Cs_congr (n : ℕ) {P Q : ℕ → Prop} [DecidablePred P] [DecidablePred Q] (h : ∀ v, P v ↔ Q v) :
    Cs n P = Cs n Q := by
  unfold Cs; congr 1; ext j; simp [h]

theorem Cs_or (n : ℕ) (P Q : ℕ → Prop) [DecidablePred P] [DecidablePred Q] (h : ∀ v, ¬ (P v ∧ Q v)) :
    Cs n (fun v => P v ∨ Q v) = Cs n P + Cs n Q := by
  unfold Cs
  rw [filter_or, card_union_of_disjoint]
  rw [disjoint_filter]
  intro j _ hp hq
  exact h _ ⟨hp, hq⟩

theorem Cs_mono (n : ℕ) {m : ℕ} (P : ℕ → Prop) [DecidablePred P] (h : n ≤ m) : Cs n P ≤ Cs m P := by
  unfold Cs
  apply card_le_card
  intro j hj
  simp only [mem_filter, mem_range] at hj ⊢
  exact ⟨by omega, hj.2⟩

theorem C_mono (v : ℕ) {n m : ℕ} (h : n ≤ m) : C n v ≤ C m v := Cs_mono n (· = v) h

theorem C_succ (n v : ℕ) : C (n + 1) v = C n v + if A (n + 1) = v then 1 else 0 := by
  unfold C
  rw [range_add_one, filter_insert]
  split_ifs with h
  · rw [card_insert_of_notMem (by simp)]
  · rfl

/-- The inclusive count at an occurrence is the exclusive list count plus one. -/
theorem C_at {i v : ℕ} (h : A i = v) : C i v = ((List.range i).map A).count v + 1 := by
  rw [cnt_eq_card]
  unfold C
  rw [range_add_one, filter_insert, if_pos h, card_insert_of_notMem (by simp)]

theorem C_eq_cnt (n v : ℕ) : C n v = ((List.range (n + 1)).map A).count v := (cnt_eq_card _ _).symm

theorem C_pos {i v : ℕ} (h : A i = v) : 1 ≤ C i v := by rw [C_at h]; omega

/-- Two different occurrences give count at least 2 at the later one. -/
theorem C_two {i i' v : ℕ} (hii : i < i') (h : A i = v) (h' : A i' = v) : 2 ≤ C i' v := by
  unfold C
  have : ({i, i'} : Finset ℕ) ⊆ (range (i' + 1)).filter (fun j => A j = v) := by
    intro j hj
    simp only [mem_insert, mem_singleton] at hj
    simp only [mem_filter, mem_range]
    rcases hj with rfl | rfl <;> exact ⟨by omega, by assumption⟩
  have := card_le_card this
  rw [card_pair (by omega)] at this
  exact this

/-- If the count of `v` increases between `n` and `m`, there is an occurrence in `(n, m]`. -/
theorem exists_occ_of_C_lt {n m v : ℕ} (h : C n v < C m v) : ∃ t, n < t ∧ t ≤ m ∧ A t = v := by
  by_contra hno
  push Not at hno
  have : C m v ≤ C n v := by
    unfold C
    apply card_le_card
    intro j
    simp only [mem_filter, mem_range]
    intro ⟨hj, hjv⟩
    refine ⟨?_, hjv⟩
    by_contra hjn
    exact hno j (by omega) (by omega) hjv
  omega

/-- The positions with value `v` up to `m` are those up to `n` when nothing new occurs in between. -/
theorem C_eq_of_no_occ {n m v : ℕ} (hnm : n ≤ m) (h : ∀ t, n < t → t ≤ m → A t ≠ v) : C m v = C n v := by
  rcases Nat.lt_or_ge (C n v) (C m v) with hlt | hge
  · obtain ⟨t, h1, h2, h3⟩ := exists_occ_of_C_lt hlt
    exact absurd h3 (h t h1 h2)
  · exact le_antisymm hge (C_mono v hnm)

/-! ## The successor as a divisor count -/

/-- `A(i+1) + 1 = #{j ≤ i : A j ∣ A i}` for `i ≥ 1`. -/
theorem succ_Cs (i : ℕ) (hi : 1 ≤ i) : A (i + 1) + 1 = Cs i (· ∣ A i) := by
  rw [FactorCounting.Occupancy.A_succ_card i hi]
  unfold Cs
  rw [range_add_one, filter_insert, if_pos (dvd_refl (A i)), card_insert_of_notMem (by simp)]

theorem A_eq_two_iff (i : ℕ) : A i = 2 ↔ (i = 1 ∨ i = 4) := by
  rcases Nat.lt_or_ge i 5 with h | h
  · interval_cases i <;> decide
  · have := A_ge_three h
    constructor
    · intro h1; omega
    · intro h1; omega

theorem C_one {n : ℕ} (hn : 3 ≤ n) : C n 1 = 3 := by
  unfold C
  have : (range (n + 1)).filter (fun j => A j = 1) = {0, 2, 3} := by
    ext j
    simp only [mem_filter, mem_range, A_eq_one_iff, mem_insert, mem_singleton]
    omega
  rw [this]; rfl

theorem C_two_val {n : ℕ} (hn : 4 ≤ n) : C n 2 = 2 := by
  unfold C
  have : (range (n + 1)).filter (fun j => A j = 2) = {1, 4} := by
    ext j
    simp only [mem_filter, mem_range, A_eq_two_iff, mem_insert, mem_singleton]
    omega
  rw [this]; rfl

/-- Divisors of `r * m` for a prime `r ∤ m`. -/
theorem dvd_prime_mul_iff {r m d : ℕ} (hr : r.Prime) (_hrm : ¬ r ∣ m) :
    d ∣ r * m ↔ d ∣ m ∨ ∃ e, e ∣ m ∧ d = r * e := by
  constructor
  · intro hd
    by_cases h : r ∣ d
    · obtain ⟨e, rfl⟩ := h
      exact Or.inr ⟨e, (Nat.mul_dvd_mul_iff_left hr.pos).mp hd, rfl⟩
    · left
      exact (Nat.Coprime.dvd_of_dvd_mul_left ((Nat.Prime.coprime_iff_not_dvd hr).mpr h).symm hd)
  · rintro (h | ⟨e, he, rfl⟩)
    · exact Dvd.dvd.mul_left h r
    · exact Nat.mul_dvd_mul_left r he

/-! ## Visits of odd primes, 3 and 4 -/

/-- At a visit of an odd prime `p`, the successor is `2 + C i p`. -/
theorem prime_succ_C {i p : ℕ} (hp : p.Prime) (hp2 : 2 < p) (h : A i = p) : A (i + 1) = 2 + C i p := by
  rw [prime_successor hp hp2 h, C_at h]; omega

theorem three_succ_C {i : ℕ} (h : A i = 3) : A (i + 1) = 2 + C i 3 :=
  prime_succ_C Nat.prime_three (by decide) h

theorem four_succ_C {i : ℕ} (h : A i = 4) : A (i + 1) = 4 + C i 4 := by
  rw [four_successor h, C_at h]; omega

/-- The outputs of 3 are strictly increasing in time, and conversely. -/
theorem three_order {i i' : ℕ} (h : A i = 3) (h' : A i' = 3) : i < i' ↔ A (i + 1) < A (i' + 1) := by
  rw [three_succ_C h, three_succ_C h']
  constructor
  · intro hlt
    have := C_two hlt h h'
    have h2 : C i 3 + 1 ≤ C i' 3 := by
      have hs : C (i' - 1) 3 + 1 = C i' 3 := by
        have := C_succ (i' - 1) 3
        rw [show i' - 1 + 1 = i' by omega, if_pos h'] at this
        omega
      have := C_mono 3 (show i ≤ i' - 1 by omega)
      omega
    omega
  · intro hlt
    by_contra hge
    push Not at hge
    have := C_mono 3 hge
    omega

theorem four_order {i i' : ℕ} (h : A i = 4) (h' : A i' = 4) : i < i' ↔ A (i + 1) < A (i' + 1) := by
  rw [four_succ_C h, four_succ_C h']
  constructor
  · intro hlt
    have h2 : C i 4 + 1 ≤ C i' 4 := by
      have hs : C (i' - 1) 4 + 1 = C i' 4 := by
        have := C_succ (i' - 1) 4
        rw [show i' - 1 + 1 = i' by omega, if_pos h'] at this
        omega
      have := C_mono 4 (show i ≤ i' - 1 by omega)
      omega
    omega
  · intro hlt
    by_contra hge
    push Not at hge
    have := C_mono 4 hge
    omega

/-- The delivery of `x ≥ 3` by 3: the position `i` of the visit of 3 whose successor is `x`. -/
noncomputable def sA (x : ℕ) : ℕ := if h : 3 ≤ x then Nat.find (three_emits h) else 0

/-- The delivery of `x ≥ 5` by 4. -/
noncomputable def sB (x : ℕ) : ℕ := if h : 5 ≤ x then Nat.find (four_emits h) else 0

theorem sA_spec {x : ℕ} (hx : 3 ≤ x) : A (sA x) = 3 ∧ A (sA x + 1) = x := by
  unfold sA; rw [dif_pos hx]; exact Nat.find_spec (three_emits hx)

theorem sB_spec {x : ℕ} (hx : 5 ≤ x) : A (sB x) = 4 ∧ A (sB x + 1) = x := by
  unfold sB; rw [dif_pos hx]; exact Nat.find_spec (four_emits hx)

theorem sA_lt {x y : ℕ} (hx : 3 ≤ x) (hxy : x < y) : sA x < sA y := by
  have h1 := sA_spec hx
  have h2 := sA_spec (show 3 ≤ y by omega)
  exact (three_order h1.1 h2.1).mpr (by rw [h1.2, h2.2]; exact hxy)

theorem sB_lt {x y : ℕ} (hx : 5 ≤ x) (hxy : x < y) : sB x < sB y := by
  have h1 := sB_spec hx
  have h2 := sB_spec (show 5 ≤ y by omega)
  exact (four_order h1.1 h2.1).mpr (by rw [h1.2, h2.2]; exact hxy)

/-- The count of 3 at its delivery of `x`. -/
theorem C_three_sA {x : ℕ} (hx : 3 ≤ x) : C (sA x) 3 = x - 2 := by
  have h := sA_spec hx
  have := three_succ_C h.1
  rw [h.2] at this
  omega

theorem C_four_sB {x : ℕ} (hx : 5 ≤ x) : C (sB x) 4 = x - 4 := by
  have h := sB_spec hx
  have := four_succ_C h.1
  rw [h.2] at this
  omega

theorem sA_ne_sB {x : ℕ} (hx : 5 ≤ x) : sA x + 1 ≠ sB x + 1 := by
  intro h
  have h1 := (sA_spec (show 3 ≤ x by omega)).1
  have h2 := (sB_spec hx).1
  rw [show sA x = sB x by omega] at h1
  omega

/-- If the count of 3 at time `n` reaches `x - 2`, then 3 has delivered `x` by time `n + 1`. -/
theorem sA_le_of_C {x n : ℕ} (hx : 3 ≤ x) (h : x - 2 ≤ C n 3) : sA x ≤ n := by
  by_contra hlt
  push Not at hlt
  have h1 := C_three_sA hx
  have hs := sA_spec hx
  -- the count of 3 just before sA x is x - 3
  have : C (sA x - 1) 3 + 1 = C (sA x) 3 := by
    have := C_succ (sA x - 1) 3
    rw [show sA x - 1 + 1 = sA x by omega, if_pos hs.1] at this
    omega
  have := C_mono 3 (show n ≤ sA x - 1 by omega)
  omega

/-! ## Cutoffs under `h5` -/

section W2

variable (h5 : ¬ {i : ℕ | A i = 5}.Infinite)
include h5

/-- Lemma 1 of ANS-027A (first half): large primes have at most two visits. -/
theorem primes_le_two : ∃ P, ∀ p, p.Prime → P ≤ p → ∀ n, C n p ≤ 2 := by
  have hfin : {p : ℕ | p.Prime ∧ 2 < p ∧ ∃ n, 2 < ((List.range n).map A).count p}.Finite := by
    by_contra hinf
    exact h5 (ranked_successor 2 hinf)
  obtain ⟨P, hP⟩ := hfin.bddAbove
  refine ⟨P + 3, fun p hp hpP n => ?_⟩
  by_contra hn
  push Not at hn
  have : p ∈ {p : ℕ | p.Prime ∧ 2 < p ∧ ∃ n, 2 < ((List.range n).map A).count p} :=
    ⟨hp, by omega, n + 1, by rw [← C_eq_cnt]; omega⟩
  have := hP this
  omega

/-- A recurring value `v ≥ 5`, `v ≠ 3, 4`, whose proper divisors `≥ 3` are finite, contradicts `h5`. -/
theorem no_new_emitter {v : ℕ} (hv : 5 ≤ v) (hrec : {i : ℕ | A i = v}.Infinite)
    (hmin : ∀ d, d ∣ v → 3 ≤ d → d ≠ v → {i : ℕ | A i = d}.Finite) : False := by
  obtain ⟨Mv, hMv⟩ := emitter_general (by omega) hrec hmin
  obtain ⟨P, hP⟩ := primes_le_two h5
  obtain ⟨p, hpb, hp⟩ := Nat.exists_infinite_primes (Mv + P + 5)
  obtain ⟨i3, hi3, hi3'⟩ := three_emits (show 3 ≤ p by omega)
  obtain ⟨i4, hi4, hi4'⟩ := four_emits (show 5 ≤ p by omega)
  obtain ⟨iv, hiv, hiv'⟩ := hMv p (by omega)
  have d34 : i3 ≠ i4 := by intro h; subst h; omega
  have d3v : i3 ≠ iv := by intro h; subst h; omega
  have d4v : i4 ≠ iv := by intro h; subst h; omega
  obtain ⟨n, hn⟩ := three_visits (show i3 + 1 ≠ i4 + 1 by omega) (show i3 + 1 ≠ iv + 1 by omega)
    (show i4 + 1 ≠ iv + 1 by omega) hi3' hi4' hiv'
  have h2 := hP p hp (by omega) n
  rw [C_eq_cnt] at h2
  have := cnt_mono p (show n ≤ n + 1 by omega)
  omega

theorem fin7 : {i : ℕ | A i = 7}.Finite := by
  by_contra h
  exact no_new_emitter h5 (by norm_num) h (fun d hd h3 hne => by
    have := (Nat.dvd_prime (by norm_num : (7 : ℕ).Prime)).mp hd; omega)

theorem fin11 : {i : ℕ | A i = 11}.Finite := by
  by_contra h
  exact no_new_emitter h5 (by norm_num) h (fun d hd h3 hne => by
    have := (Nat.dvd_prime (by norm_num : (11 : ℕ).Prime)).mp hd; omega)

theorem fin13 : {i : ℕ | A i = 13}.Finite := by
  by_contra h
  exact no_new_emitter h5 (by norm_num) h (fun d hd h3 hne => by
    have := (Nat.dvd_prime (by norm_num : (13 : ℕ).Prime)).mp hd; omega)

theorem fin17 : {i : ℕ | A i = 17}.Finite := by
  by_contra h
  exact no_new_emitter h5 (by norm_num) h (fun d hd h3 hne => by
    have := (Nat.dvd_prime (by norm_num : (17 : ℕ).Prime)).mp hd; omega)

theorem fin10 : {i : ℕ | A i = 10}.Finite := by
  by_contra h
  refine no_new_emitter h5 (by norm_num) h (fun d hd h3 hne => ?_)
  have : d ∈ (10 : ℕ).divisors := Nat.mem_divisors.mpr ⟨hd, by norm_num⟩
  have hd' : d = 5 := by
    have h10 : (10 : ℕ).divisors = {1, 2, 5, 10} := by decide
    rw [h10] at this; simp at this; omega
  subst hd'
  exact Set.not_infinite.mp h5

theorem fin14 : {i : ℕ | A i = 14}.Finite := by
  by_contra h
  refine no_new_emitter h5 (by norm_num) h (fun d hd h3 hne => ?_)
  have : d ∈ (14 : ℕ).divisors := Nat.mem_divisors.mpr ⟨hd, by norm_num⟩
  have hd' : d = 7 := by
    have h14 : (14 : ℕ).divisors = {1, 2, 7, 14} := by decide
    rw [h14] at this; simp at this; omega
  subst hd'
  exact fin7 h5

/-- The forbidden outputs used below. -/
def Forb (v : ℕ) : Prop := v = 5 ∨ v = 7 ∨ v = 10 ∨ v = 11 ∨ v = 13 ∨ v = 14 ∨ v = 17

/-- A time after which no forbidden value occurs. -/
theorem cutoff : ∃ T, ∀ t, T ≤ t → ¬ Forb (A t) := by
  have hfin : ({i : ℕ | A i = 5} ∪ {i | A i = 7} ∪ {i | A i = 10} ∪ {i | A i = 11} ∪ {i | A i = 13} ∪
      {i | A i = 14} ∪ {i | A i = 17}).Finite :=
    (((((((Set.not_infinite.mp h5).union (fin7 h5)).union (fin10 h5)).union (fin11 h5)).union
      (fin13 h5)).union (fin14 h5)).union (fin17 h5))
  obtain ⟨T, hT⟩ := hfin.bddAbove
  refine ⟨T + 1, fun t ht hF => ?_⟩
  have : t ∈ ({i : ℕ | A i = 5} ∪ {i | A i = 7} ∪ {i | A i = 10} ∪ {i | A i = 11} ∪ {i | A i = 13} ∪
      {i | A i = 14} ∪ {i | A i = 17}) := by
    unfold Forb at hF
    simp only [Set.mem_union, Set.mem_ofPred_eq]
    tauto
  have := hT this
  omega

end W2

/-! ## Part 2: a power lower bound for the prime-counting function -/

theorem pow_bound (L : ℕ) (hL : 30 ≤ L) : 16 * (L + 1) ^ 4 ≤ 2 ^ L := by
  induction L, hL using Nat.le_induction with
  | base => norm_num
  | succ L hL ih =>
    have h1 : 31 * (L + 1 + 1) ≤ 32 * (L + 1) := by omega
    have h2 := Nat.pow_le_pow_left h1 4
    rw [mul_pow, mul_pow] at h2
    have h3 : 923521 * (L + 1 + 1) ^ 4 ≤ 923521 * (2 * (L + 1) ^ 4) := by
      have : (32 : ℕ) ^ 4 * (L + 1) ^ 4 ≤ 923521 * (2 * (L + 1) ^ 4) := by
        rw [← mul_assoc]; exact Nat.mul_le_mul_right _ (by norm_num)
      calc 923521 * (L + 1 + 1) ^ 4 = 31 ^ 4 * (L + 1 + 1) ^ 4 := by norm_num
        _ ≤ 32 ^ 4 * (L + 1) ^ 4 := h2
        _ ≤ _ := this
    have h4 := Nat.le_of_mul_le_mul_left h3 (by norm_num)
    rw [pow_succ]
    calc 16 * (L + 1 + 1) ^ 4 ≤ 16 * (2 * (L + 1) ^ 4) := Nat.mul_le_mul_left _ h4
      _ = 2 * (16 * (L + 1) ^ 4) := by ring
      _ ≤ 2 * 2 ^ L := Nat.mul_le_mul_left _ ih
      _ = 2 ^ L * 2 := by ring

theorem lcmUpto_le (n : ℕ) (hn : 1 ≤ n) : Nat.lcmUpto n ≤ n ^ Nat.primeCounting n := by
  rw [Nat.lcmUpto_eq_prod_pow_log, ← Nat.primesLE_card_eq_primeCounting]
  exact Finset.prod_le_pow_card _ _ _ fun p _ => Nat.pow_log_le_self p (by omega)

theorem le_log_mul_pi (n : ℕ) (hn : 1 ≤ n) :
    n ≤ (Nat.log 2 n + 1) * (Nat.primeCounting n + 1) := by
  set L := Nat.log 2 n
  set P := Nat.primeCounting n
  have h1 := Chebyshev.two_pow_le_mul_lcmUpto n
  have h2 := lcmUpto_le n hn
  have hlt : n < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
  have h3 : n ^ P ≤ (2 ^ (L + 1)) ^ P := Nat.pow_le_pow_left hlt.le P
  have h4 : 2 ^ n ≤ 2 ^ ((L + 1) * (P + 1)) := by
    calc 2 ^ n ≤ (n + 1) * Nat.lcmUpto n := h1
      _ ≤ 2 ^ (L + 1) * (2 ^ (L + 1)) ^ P := Nat.mul_le_mul (by omega) (h2.trans h3)
      _ = 2 ^ ((L + 1) * (P + 1)) := by rw [← pow_mul, ← pow_add]; ring_nf
  exact (Nat.pow_le_pow_iff_right (by norm_num)).mp h4

/-- `π(n)^4 ≥ n^3` for `n ≥ 2^30`. -/
theorem cube_le_pi4 (n : ℕ) (hn : 2 ^ 30 ≤ n) : n ^ 3 ≤ Nat.primeCounting n ^ 4 := by
  set L := Nat.log 2 n
  set P := Nat.primeCounting n
  have hL : 30 ≤ L := Nat.le_log_of_pow_le (by norm_num) hn
  have h2L : 2 ^ L ≤ n := Nat.pow_log_le_self 2 (by omega)
  have hpb := pow_bound L hL
  have hle : n ≤ (L + 1) * (P + 1) := le_log_mul_pi n (by omega)
  have hbig : 16 * (L + 1) ^ 4 ≤ n := hpb.trans h2L
  have hL1 : 2 * (L + 1) ≤ 16 * (L + 1) ^ 4 := by
    have : L + 1 ≤ (L + 1) ^ 4 := Nat.le_self_pow (by norm_num) _
    omega
  have hP1 : 1 ≤ P := by
    by_contra h0
    have : P = 0 := by omega
    rw [this] at hle
    omega
  have hn2 : n ≤ 2 * (L + 1) * P := by
    calc n ≤ (L + 1) * (P + 1) := hle
      _ ≤ (L + 1) * (2 * P) := Nat.mul_le_mul_left _ (by omega)
      _ = 2 * (L + 1) * P := by ring
  have h4 : n ^ 4 ≤ 16 * (L + 1) ^ 4 * P ^ 4 := by
    calc n ^ 4 ≤ (2 * (L + 1) * P) ^ 4 := Nat.pow_le_pow_left hn2 4
      _ = 16 * (L + 1) ^ 4 * P ^ 4 := by ring
  have h5 : n * n ^ 3 ≤ n * P ^ 4 := by
    calc n * n ^ 3 = n ^ 4 := by ring
      _ ≤ 16 * (L + 1) ^ 4 * P ^ 4 := h4
      _ ≤ n * P ^ 4 := Nat.mul_le_mul_right _ hbig
  exact Nat.le_of_mul_le_mul_left h5 (by omega)

/-! ## Part 3: three inequalities for the counts of 3, 4, 6 (ANS-027A, Lemma 3, (6), (7), (9)) -/

theorem A_le (t : ℕ) : A t ≤ t + 1 := by rw [a_eq_c_at]; exact c_le t

/-- First occurrence of `x ≥ 3`. -/
noncomputable def fo (x : ℕ) : ℕ := if h : 3 ≤ x then Nat.find (a384336_ge_three h) else 0

theorem fo_spec {x : ℕ} (hx : 3 ≤ x) : A (fo x) = x := by
  unfold fo; rw [dif_pos hx]; exact Nat.find_spec (a384336_ge_three hx)

theorem fo_min {x j : ℕ} (hx : 3 ≤ x) (hj : j < fo x) : A j ≠ x := by
  unfold fo at hj; rw [dif_pos hx] at hj; exact Nat.find_min (a384336_ge_three hx) hj

theorem fo_le {x t : ℕ} (hx : 3 ≤ x) (ht : A t = x) : fo x ≤ t := by
  by_contra h; push Not at h; exact fo_min hx h ht

theorem cnt_fo_zero {x : ℕ} (hx : 3 ≤ x) : ((List.range (fo x)).map A).count x = 0 := by
  rw [cnt_eq_card, card_eq_zero, filter_eq_empty_iff]
  intro j hj; exact fo_min hx (mem_range.mp hj)

theorem first_prime_three {p : ℕ} (hp : p.Prime) (hp2 : 2 < p) : A (fo p + 1) = 3 := by
  have h := fo_spec (show 3 ≤ p by omega)
  rw [prime_succ_C hp hp2 h, C_at h, cnt_fo_zero (show 3 ≤ p by omega)]

theorem C_add_two (n v : ℕ) : C (n + 2) v ≤ C n v + 2 := by
  have h1 := C_succ n v
  have h2 : C (n + 2) v = C (n + 1) v + if A (n + 2) = v then 1 else 0 := C_succ (n + 1) v
  split_ifs at h1 h2 <;> omega

theorem sB_le_of_C {x n : ℕ} (hx : 5 ≤ x) (h : x - 4 ≤ C n 4) : sB x ≤ n := by
  by_contra hlt
  push Not at hlt
  have h1 := C_four_sB hx
  have hs := sB_spec hx
  have : C (sB x - 1) 4 + 1 = C (sB x) 4 := by
    have := C_succ (sB x - 1) 4
    rw [show sB x - 1 + 1 = sB x by omega, if_pos hs.1] at this
    omega
  have := C_mono 4 (show n ≤ sB x - 1 by omega)
  omega

theorem primes_lt_five_card (V : ℕ) : ((Nat.primesLE V).filter (fun p => ¬ 5 ≤ p)).card ≤ 2 := by
  have : (Nat.primesLE V).filter (fun p => ¬ 5 ≤ p) ⊆ {2, 3} := by
    intro p hp
    simp only [mem_filter, Nat.mem_primesLE] at hp
    obtain ⟨⟨_, hpp⟩, h5⟩ := hp
    have h2 := hpp.two_le
    simp only [mem_insert, mem_singleton]
    interval_cases p <;> simp_all <;> exact absurd hpp (by norm_num)
  exact (card_le_card this).trans (card_le_two)

theorem primes_lt_card (V Q : ℕ) : ((Nat.primesLE V).filter (fun p => ¬ Q ≤ p)).card ≤ Q := by
  have : (Nat.primesLE V).filter (fun p => ¬ Q ≤ p) ⊆ range Q := by
    intro p hp
    simp only [mem_filter] at hp
    exact mem_range.mpr (by omega)
  exact (card_le_card this).trans (by simp)

/-- ANS-027A (6): `π(V + 4) ≤ U + 4` (unconditional). -/
theorem I1 (n : ℕ) : Nat.primeCounting (C n 4 + 4) ≤ C n 3 + 4 := by
  classical
  set S := (Nat.primesLE (C n 4 + 4)).filter (fun p => 5 ≤ p)
  have hsplit : S.card + ((Nat.primesLE (C n 4 + 4)).filter (fun p => ¬ 5 ≤ p)).card =
      (Nat.primesLE (C n 4 + 4)).card := card_filter_add_card_filter_not _
  have hsmall := primes_lt_five_card (C n 4 + 4)
  have hmaps : ∀ p ∈ S, fo p + 1 ∈ (range (n + 3)).filter (fun j => A j = 3) := by
    intro p hp
    simp only [S, mem_filter, Nat.mem_primesLE] at hp
    obtain ⟨⟨hpV, hpp⟩, hp5⟩ := hp
    have hsB := sB_le_of_C hp5 (show p - 4 ≤ C n 4 by omega)
    have hfo := fo_le (show 3 ≤ p by omega) (sB_spec hp5).2
    simp only [mem_filter, mem_range]
    exact ⟨by omega, first_prime_three hpp (by omega)⟩
  have hinj : Set.InjOn (fun p => fo p + 1) (S : Set ℕ) := by
    intro p hp p' hp' h
    simp only [S, coe_filter, Set.mem_ofPred_eq, Nat.mem_primesLE] at hp hp'
    have e : fo p = fo p' := by simp only at h; omega
    have := fo_spec (show 3 ≤ p by omega)
    rw [e, fo_spec (show 3 ≤ p' by omega)] at this
    exact this.symm
  have h1 : S.card ≤ C (n + 2) 3 := card_le_card_of_injOn _ hmaps hinj
  have h3 := C_add_two n 3
  rw [← Nat.primesLE_card_eq_primeCounting]
  omega

section W2b

variable (h5 : ¬ {i : ℕ | A i = 5}.Infinite)
include h5

omit h5 in
/-- Three different deliveries of a large prime are impossible. -/
theorem no_third_delivery {p t : ℕ} (hp : p.Prime) (P : ℕ) (hP : ∀ p, p.Prime → P ≤ p → ∀ n, C n p ≤ 2)
    (hpP : P ≤ p) (hp5 : 5 ≤ p) (ht : A (t + 1) = p) (h34 : A t ≠ 3 ∧ A t ≠ 4) : False := by
  have hA := sA_spec (show 3 ≤ p by omega)
  have hB := sB_spec hp5
  have d1 : sA p + 1 ≠ sB p + 1 := sA_ne_sB hp5
  have d2 : sA p + 1 ≠ t + 1 := by intro h; have : sA p = t := by omega
                                   rw [this] at hA; exact h34.1 hA.1
  have d3 : sB p + 1 ≠ t + 1 := by intro h; have : sB p = t := by omega
                                   rw [this] at hB; exact h34.2 hB.1
  obtain ⟨m, hm⟩ := three_visits d1 d2 d3 hA.2 hB.2 ht
  have := hP p hp hpP m
  rw [C_eq_cnt] at this
  have := cnt_mono p (show m ≤ m + 1 by omega)
  omega

omit h5 in
/-- The successor of 6. -/
theorem six_succ {t : ℕ} (ht : 4 ≤ t) (h : A t = 6) : A (t + 1) = 4 + C t 3 + C t 6 := by
  have hs := succ_Cs t (by omega)
  rw [h] at hs
  have hd : ∀ d : ℕ, d ∣ 6 ↔ (d = 1 ∨ (d = 2 ∨ (d = 3 ∨ d = 6))) := by
    intro d
    constructor
    · intro hd
      have := Nat.le_of_dvd (by norm_num) hd
      interval_cases d <;> simp_all
    · rintro (rfl | rfl | rfl | rfl) <;> norm_num
  rw [Cs_congr t hd, Cs_or t _ _ (by intros; omega), Cs_or t _ _ (by intros; omega),
    Cs_or t _ _ (by intros; omega), Cs_eq_C, Cs_eq_C, Cs_eq_C, Cs_eq_C, C_one (by omega),
    C_two_val (by omega)] at hs
  omega

/-- ANS-027A (7): `π(W) ≤ U + c` for the count `W` of 6. -/
theorem I2 : ∃ c, ∀ n, Nat.primeCounting (C n 6) ≤ C n 3 + c := by
  classical
  obtain ⟨P, hP⟩ := primes_le_two h5
  have hPQ : P ≤ max P 10 := le_max_left _ _
  have h10Q : 10 ≤ max P 10 := le_max_right _ _
  generalize max P 10 = Q at hPQ h10Q
  refine ⟨Q, fun n => ?_⟩
  set G : ℕ → ℕ := fun t => C t 3 + C t 6 with hG
  have hG0 : G 0 = 0 := by simp only [hG]; decide
  have hGs : ∀ t, G (t + 1) = G t + (if A (t + 1) = 3 then 1 else 0) + (if A (t + 1) = 6 then 1 else 0) := by
    intro t; simp only [hG]; rw [C_succ, C_succ]; ring
  have hGle : ∀ t, G t ≤ t + 1 := by
    intro t
    have := Cs_or t (· = 3) (· = 6) (by intros; omega)
    have h2 : Cs t (fun v => v = 3 ∨ v = 6) ≤ t + 1 := by
      unfold Cs; exact (card_filter_le _ _).trans (by simp)
    simp only [hG]; rw [← Cs_eq_C, ← Cs_eq_C]; omega
  set S := (Nat.primesLE (G n + 4)).filter (fun p => Q ≤ p)
  have hex : ∀ p ∈ S, ∃ t, p - 4 ≤ G t := fun p hp => by
    simp only [S, mem_filter, Nat.mem_primesLE] at hp
    exact ⟨n, by omega⟩
  -- the crossing time of level p - 4
  have key : ∀ p (hp : p ∈ S), A (Nat.find (hex p hp)) = 3 ∧ Nat.find (hex p hp) ≤ n ∧
      G (Nat.find (hex p hp)) = p - 4 := by
    intro p hp
    have hp' := hp
    simp only [S, mem_filter, Nat.mem_primesLE] at hp'
    obtain ⟨⟨hpV, hpp⟩, hQ⟩ := hp'
    have ht := Nat.find_spec (hex p hp)
    have htn : Nat.find (hex p hp) ≤ n := Nat.find_min' (hex p hp) (by omega)
    have hprev : ∀ m, m < Nat.find (hex p hp) → ¬ p - 4 ≤ G m := fun m hm => Nat.find_min (hex p hp) hm
    generalize Nat.find (hex p hp) = t at ht htn hprev ⊢
    have hp10 : 10 ≤ p := le_trans h10Q hQ
    have ht1 : 1 ≤ t := by
      by_contra h0
      have : t = 0 := by omega
      subst this
      rw [hG0] at ht
      omega
    have hprev := hprev (t - 1) (by omega)
    have hstep := hGs (t - 1)
    rw [show t - 1 + 1 = t by omega] at hstep
    have hGt : G t = p - 4 := by split_ifs at hstep <;> omega
    have h36 : A t = 3 ∨ A t = 6 := by
      by_contra hno
      push Not at hno
      rw [if_neg hno.1, if_neg hno.2] at hstep
      omega
    refine ⟨?_, htn, hGt⟩
    rcases h36 with h3 | h6
    · exact h3
    · exfalso
      have ht5 : 5 ≤ t := by have := hGle t; omega
      have hout := six_succ (show 4 ≤ t by omega) h6
      have : A (t + 1) = p := by
        have : C t 3 + C t 6 = p - 4 := hGt
        omega
      exact no_third_delivery hpp P hP (le_trans hPQ hQ) (by omega) this
        ⟨by omega, by omega⟩
  have hmaps : ∀ p (hp : p ∈ S), Nat.find (hex p hp) ∈ (range (n + 1)).filter (fun j => A j = 3) := by
    intro p hp
    obtain ⟨h1, h2, -⟩ := key p hp
    simp only [mem_filter, mem_range]
    exact ⟨by omega, h1⟩
  have hcard : S.card ≤ C n 3 := by
    have hinj : ∀ p (hp : p ∈ S) p' (hp' : p' ∈ S),
        Nat.find (hex p hp) = Nat.find (hex p' hp') → p = p' := by
      intro p hp p' hp' h
      have e1 := (key p hp).2.2
      have e2 := (key p' hp').2.2
      rw [h] at e1
      have q1 : Q ≤ p := (mem_filter.mp hp).2
      have q2 : Q ≤ p' := (mem_filter.mp hp').2
      omega
    calc S.card = (S.attach.image (fun x => Nat.find (hex x.1 x.2))).card := by
          rw [card_image_of_injOn]
          · simp
          · intro x _ y _ h
            exact Subtype.ext (hinj x.1 x.2 y.1 y.2 h)
      _ ≤ ((range (n + 1)).filter (fun j => A j = 3)).card := by
          apply card_le_card
          intro j hj
          obtain ⟨x, -, rfl⟩ := mem_image.mp hj
          exact hmaps x.1 x.2
      _ = C n 3 := rfl
  have hsplit : S.card + ((Nat.primesLE (G n + 4)).filter (fun p => ¬ Q ≤ p)).card =
      (Nat.primesLE (G n + 4)).card := card_filter_add_card_filter_not _
  have hsmall := primes_lt_card (G n + 4) Q
  have hmono : Nat.primeCounting (C n 6) ≤ Nat.primeCounting (G n + 4) :=
    Nat.monotone_primeCounting (by simp only [hG]; omega)
  rw [← Nat.primesLE_card_eq_primeCounting (G n + 4)] at hmono
  omega

omit h5 in
/-- Two factorizations into two primes agree up to order. -/
theorem two_primes_eq {p q p' q' : ℕ} (hp : p.Prime) (_hq : q.Prime) (hp' : p'.Prime) (hq' : q'.Prime)
    (h : p * q = p' * q') : (p = p' ∧ q = q') ∨ (p = q' ∧ q = p') := by
  have hd : p ∣ p' * q' := ⟨q, h.symm⟩
  rcases (Nat.Prime.dvd_mul hp).mp hd with h1 | h1
  · have e := (Nat.prime_dvd_prime_iff_eq hp hp').mp h1
    subst e
    exact Or.inl ⟨rfl, Nat.eq_of_mul_eq_mul_left hp.pos h⟩
  · have e := (Nat.prime_dvd_prime_iff_eq hp hq').mp h1
    subst e
    exact Or.inr ⟨rfl, Nat.eq_of_mul_eq_mul_left hp.pos (by rw [h]; ring)⟩

/-- The primes in `[Q, L]`. -/
def SP (Q L : ℕ) : Finset ℕ := (Nat.primesLE L).filter (fun p => Q ≤ p)

/-- ANS-027A (9): first visits of products of two large primes, both completed by time `n`, output 3, 4 or 6. -/
theorem I3 : ∃ Q, ∀ n, (SP Q (min (C n 3) (C n 4))).card * (SP Q (min (C n 3) (C n 4))).card -
      (SP Q (min (C n 3) (C n 4))).card ≤ 2 * (C n 3 + C n 4 + C n 6 + 6) ∧
      Nat.primeCounting (min (C n 3) (C n 4)) ≤ (SP Q (min (C n 3) (C n 4))).card + Q := by
  classical
  obtain ⟨P, hP⟩ := primes_le_two h5
  obtain ⟨T, hT⟩ := cutoff h5
  have hQ1 : P ≤ max (max P (T + 2)) 5 := le_trans (le_max_left _ _) (le_max_left _ _)
  have hQ2 : T + 2 ≤ max (max P (T + 2)) 5 := le_trans (le_max_right _ _) (le_max_left _ _)
  have hQ3 : 5 ≤ max (max P (T + 2)) 5 := le_max_right _ _
  generalize max (max P (T + 2)) 5 = Q at hQ1 hQ2 hQ3
  refine ⟨Q, fun n => ?_⟩
  set L := min (C n 3) (C n 4) with hL
  set S := SP Q L with hS
  have memS : ∀ p ∈ S, p.Prime ∧ Q ≤ p ∧ p ≤ C n 3 ∧ p ≤ C n 4 := by
    intro p hp
    simp only [hS, SP, mem_filter, Nat.mem_primesLE] at hp
    exact ⟨hp.1.2, hp.2, le_trans hp.1.1 (min_le_left _ _), le_trans hp.1.1 (min_le_right _ _)⟩
  -- both deliveries of a prime of S happen by time n + 1
  have deliv : ∀ p ∈ S, sA p ≤ n ∧ sB p ≤ n := by
    intro p hp
    obtain ⟨-, hQp, h3, h4⟩ := memS p hp
    exact ⟨sA_le_of_C (by omega) (by omega), sB_le_of_C (by omega) (by omega)⟩
  have cnt2 : ∀ p ∈ S, ∀ f, n + 2 ≤ f → 2 ≤ ((List.range f).map A).count p := by
    intro p hp f hf
    obtain ⟨hA, hB⟩ := deliv p hp
    obtain ⟨-, hQp, -, -⟩ := memS p hp
    have hsA := (sA_spec (show 3 ≤ p by omega)).2
    have hsB := (sB_spec (show 5 ≤ p by omega)).2
    have hne := sA_ne_sB (show 5 ≤ p by omega)
    have h2 : 2 ≤ C (f - 1) p := by
      rcases Nat.lt_or_gt_of_ne hne with h | h
      · exact le_trans (C_two h hsA hsB) (C_mono p (by omega))
      · exact le_trans (C_two h hsB hsA) (C_mono p (by omega))
    rw [C_eq_cnt, show f - 1 + 1 = f by omega] at h2
    exact h2
  have key : ∀ x ∈ S.offDiag, fo (x.1 * x.2) + 1 < n + 3 ∧
      (A (fo (x.1 * x.2) + 1) = 3 ∨ A (fo (x.1 * x.2) + 1) = 4 ∨ A (fo (x.1 * x.2) + 1) = 6) := by
    rintro ⟨p, q⟩ hx
    obtain ⟨hpS, hqS, hpq⟩ := mem_offDiag.mp hx
    obtain ⟨hp, hQp, -, -⟩ := memS p hpS
    obtain ⟨hq, hQq, -, -⟩ := memS q hqS
    simp only
    have hx3 : 3 ≤ p * q := by nlinarith
    have hAf := fo_spec hx3
    have hsucc := semiprime_successor hp hq (by omega) (by omega) hpq hAf (fun j hj => fo_min hx3 hj)
    have cp : ((List.range (fo (p * q))).map A).count p ≤ 2 := by
      have := hP p hp (by omega) (fo (p * q))
      rw [C_eq_cnt] at this
      exact le_trans (cnt_mono p (by omega)) this
    have cq : ((List.range (fo (p * q))).map A).count q ≤ 2 := by
      have := hP q hq (by omega) (fo (p * q))
      rw [C_eq_cnt] at this
      exact le_trans (cnt_mono q (by omega)) this
    have hfT : T ≤ fo (p * q) + 1 := by
      have := A_le (fo (p * q))
      rw [hAf] at this
      have : q ≤ p * q := Nat.le_mul_of_pos_left q (by omega)
      omega
    have hF := hT _ hfT
    unfold Forb at hF
    have hn : fo (p * q) + 1 < n + 3 := by
      by_contra hge
      have := cnt2 p hpS (fo (p * q)) (by omega)
      have := cnt2 q hqS (fo (p * q)) (by omega)
      omega
    refine ⟨hn, ?_⟩
    omega
  have hmaps : ∀ x ∈ S.offDiag, (fo (x.1 * x.2) + 1, decide (x.1 < x.2)) ∈
      ((range (n + 3)).filter (fun j => A j = 3 ∨ A j = 4 ∨ A j = 6)) ×ˢ (univ : Finset Bool) := by
    intro x hx
    obtain ⟨h1, h2⟩ := key x hx
    simp only [mem_product, mem_filter, mem_range, mem_univ, and_true]
    exact ⟨h1, h2⟩
  have hinj : Set.InjOn (fun x : ℕ × ℕ => (fo (x.1 * x.2) + 1, decide (x.1 < x.2))) (S.offDiag : Set (ℕ × ℕ)) := by
    rintro ⟨p, q⟩ hx ⟨p', q'⟩ hx' h
    simp only [coe_offDiag, Set.mem_offDiag, mem_coe] at hx hx'
    simp only [Prod.mk.injEq, decide_eq_decide] at h
    obtain ⟨hp, hQp, -, -⟩ := memS p hx.1
    obtain ⟨hq, hQq, -, -⟩ := memS q hx.2.1
    obtain ⟨hp', hQp', -, -⟩ := memS p' hx'.1
    obtain ⟨hq', hQq', -, -⟩ := memS q' hx'.2.1
    have e1 : fo (p * q) = fo (p' * q') := by omega
    have e2 : p * q = p' * q' := by
      have := fo_spec (show 3 ≤ p * q by nlinarith)
      rw [e1, fo_spec (show 3 ≤ p' * q' by nlinarith)] at this
      exact this.symm
    rcases two_primes_eq hp hq hp' hq' e2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · have := h.2
      have hne := hx.2.2
      exfalso
      rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
      · have := this.mp hlt; omega
      · have := this.mpr hlt; omega
  have hcard := card_le_card_of_injOn _ hmaps hinj
  rw [offDiag_card, card_product, card_univ, Fintype.card_bool] at hcard
  have hT3 : ((range (n + 3)).filter (fun j => A j = 3 ∨ A j = 4 ∨ A j = 6)).card =
      C (n + 2) 3 + C (n + 2) 4 + C (n + 2) 6 := by
    have := Cs_or (n + 2) (· = 3) (fun v => v = 4 ∨ v = 6) (by intros; omega)
    have h2 := Cs_or (n + 2) (· = 4) (· = 6) (by intros; omega)
    rw [Cs_eq_C, h2, Cs_eq_C, Cs_eq_C] at this
    unfold Cs at this
    rw [this]; ring
  have c3 := C_add_two n 3
  have c4 := C_add_two n 4
  have c6 := C_add_two n 6
  refine ⟨by rw [hT3] at hcard; omega, ?_⟩
  have hsplit : S.card + ((Nat.primesLE L).filter (fun p => ¬ Q ≤ p)).card = (Nat.primesLE L).card :=
    card_filter_add_card_filter_not _
  have hsmall := primes_lt_card L Q
  rw [← Nat.primesLE_card_eq_primeCounting]
  omega

omit h5 in
theorem sum3_cube (a b c B : ℕ) (ha : a ^ 3 ≤ B) (hb : b ^ 3 ≤ B) (hc : c ^ 3 ≤ B) :
    (a + b + c) ^ 3 ≤ 27 * B := by
  have hM : ∃ M, a ≤ M ∧ b ≤ M ∧ c ≤ M ∧ M ^ 3 ≤ B := by
    rcases le_total a b with h1 | h1 <;> rcases le_total b c with h2 | h2 <;>
      rcases le_total a c with h3 | h3
    all_goals first
      | exact ⟨c, by omega, by omega, le_rfl, hc⟩
      | exact ⟨b, by omega, le_rfl, by omega, hb⟩
      | exact ⟨a, le_rfl, by omega, by omega, ha⟩
  obtain ⟨M, h1, h2, h3, h4⟩ := hM
  calc (a + b + c) ^ 3 ≤ (3 * M) ^ 3 := Nat.pow_le_pow_left (by omega) 3
    _ = 27 * M ^ 3 := by ring
    _ ≤ 27 * B := Nat.mul_le_mul_left _ h4

omit h5 in
theorem sq_pred_le (m : ℕ) : (m - 1) ^ 2 ≤ m * m - m := by
  cases m with
  | zero => simp
  | succ r =>
    have : (r + 1) * (r + 1) = r ^ 2 + r + (r + 1) := by ring
    rw [this, Nat.add_sub_cancel]
    omega

omit h5 in
theorem sum2_pow12 (z e : ℕ) : (z + e) ^ 12 ≤ 4096 * (z ^ 12 + e ^ 12) := by
  rcases le_total z e with h | h
  · calc (z + e) ^ 12 ≤ (2 * e) ^ 12 := Nat.pow_le_pow_left (by omega) 12
      _ = 4096 * e ^ 12 := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (by omega)
  · calc (z + e) ^ 12 ≤ (2 * z) ^ 12 := Nat.pow_le_pow_left (by omega) 12
      _ = 4096 * z ^ 12 := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (by omega)

/-- **ANS-027A, Lemma 3** (`V = o(U)` in the form needed): for every `k`, eventually `k·(V + 4) ≤ U`. -/
theorem lemma3 (k : ℕ) : ∃ N₀, ∀ n, N₀ ≤ n → k * (C n 4 + 4) ≤ C n 3 := by
  classical
  obtain ⟨c2, hI2⟩ := I2 h5
  obtain ⟨Q, hI3⟩ := I3 h5
  set X := 2 ^ 30 with hX
  set c := c2 + 6 with hc
  set e := Q + 1 with he
  obtain ⟨K1, hK1⟩ : ∃ K1, K1 = 512 * 4096 * k ^ 9 * 432 ^ 2 * 256 := ⟨_, rfl⟩
  obtain ⟨K2, hK2⟩ : ∃ K2, K2 = 512 * 4096 * k ^ 9 * e ^ 12 := ⟨_, rfl⟩
  obtain ⟨U0, hU0⟩ : ∃ U0, U0 = X ^ 3 + c + k * (X + 4) + K1 + K2 + 1 := ⟨_, rfl⟩
  -- 3 recurs, so its count passes U0
  obtain ⟨N₀, hN₀⟩ := unbounded_count 3 (three_and_four_recur a384336_H1).1 U0
  refine ⟨N₀, fun n hn => ?_⟩
  have hU : U0 ≤ C n 3 := by
    rw [C_eq_cnt]; exact le_trans hN₀ (cnt_mono 3 (by omega))
  by_contra hlt
  push Not at hlt
  set U := C n 3
  set V := C n 4
  set W := C n 6
  set u := U + c
  have hk : 1 ≤ k := by
    rcases Nat.eq_zero_or_pos k with h | h
    · rw [h] at hlt; omega
    · exact h
  have hXu : X ^ 3 ≤ u := by omega
  have hu4 : u ≤ u ^ 4 := Nat.le_self_pow (by norm_num) u
  -- bounds for V and W
  have hV3 : V ^ 3 ≤ 2 * u ^ 4 := by
    rcases Nat.lt_or_ge V X with h | h
    · have : V ^ 3 ≤ X ^ 3 := Nat.pow_le_pow_left h.le 3
      omega
    · have h1 := cube_le_pi4 V h
      have h2 : Nat.primeCounting V ≤ U + 4 :=
        le_trans (Nat.monotone_primeCounting (by omega)) (I1 n)
      have h3 : Nat.primeCounting V ^ 4 ≤ u ^ 4 := Nat.pow_le_pow_left (by omega) 4
      omega
  have hW3 : W ^ 3 ≤ 2 * u ^ 4 := by
    rcases Nat.lt_or_ge W X with h | h
    · have : W ^ 3 ≤ X ^ 3 := Nat.pow_le_pow_left h.le 3
      omega
    · have h1 := cube_le_pi4 W h
      have h2 : Nat.primeCounting W ≤ U + c2 := hI2 n
      have h3 : Nat.primeCounting W ^ 4 ≤ u ^ 4 := Nat.pow_le_pow_left (by omega) 4
      omega
  have hU3 : (U + 6) ^ 3 ≤ 2 * u ^ 4 := by
    have : (U + 6) ^ 3 ≤ u ^ 3 := Nat.pow_le_pow_left (by omega) 3
    have : u ^ 3 ≤ u ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
    omega
  have hY3 : (U + 6 + V + W) ^ 3 ≤ 27 * (2 * u ^ 4) := by
    have := sum3_cube (U + 6) V W _ hU3 hV3 hW3
    simpa [add_assoc] using this
  -- the pair inequality
  obtain ⟨hpairs, hpiL⟩ := hI3 n
  set L := min U V
  set m := (SP Q L).card
  have hkL : U ≤ k * (L + 4) := by
    rcases le_total U V with h | h
    · have : L = U := min_eq_left h
      rw [this]; nlinarith
    · have : L = V := min_eq_right h
      rw [this]; omega
  have hLX : X ≤ L := by
    by_contra h
    push Not at h
    have : k * (L + 4) < k * (X + 4) := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
    omega
  have hL3 := cube_le_pi4 L hLX
  set z := m - 1
  have hz2 : z ^ 2 ≤ 2 * (U + 6 + V + W) := by
    have : z ^ 2 ≤ m * m - m := sq_pred_le m
    omega
  have hz6 : z ^ 6 ≤ 8 * (27 * (2 * u ^ 4)) := by
    calc z ^ 6 = (z ^ 2) ^ 3 := by ring
      _ ≤ (2 * (U + 6 + V + W)) ^ 3 := Nat.pow_le_pow_left hz2 3
      _ = 8 * (U + 6 + V + W) ^ 3 := by ring
      _ ≤ 8 * (27 * (2 * u ^ 4)) := Nat.mul_le_mul_left _ hY3
  have hz12 : z ^ 12 ≤ 432 ^ 2 * u ^ 8 := by
    calc z ^ 12 = (z ^ 6) ^ 2 := by ring
      _ ≤ (8 * (27 * (2 * u ^ 4))) ^ 2 := Nat.pow_le_pow_left hz6 2
      _ = 432 ^ 2 * u ^ 8 := by ring
  have hpiz : Nat.primeCounting L ≤ z + e := by omega
  have hL9 : L ^ 9 ≤ 4096 * (432 ^ 2 * u ^ 8 + e ^ 12) := by
    calc L ^ 9 = (L ^ 3) ^ 3 := by ring
      _ ≤ (Nat.primeCounting L ^ 4) ^ 3 := Nat.pow_le_pow_left hL3 3
      _ ≤ ((z + e) ^ 4) ^ 3 := Nat.pow_le_pow_left (Nat.pow_le_pow_left hpiz 4) 3
      _ = (z + e) ^ 12 := by ring
      _ ≤ 4096 * (z ^ 12 + e ^ 12) := sum2_pow12 z e
      _ ≤ 4096 * (432 ^ 2 * u ^ 8 + e ^ 12) := Nat.mul_le_mul_left _ (by omega)
  have hU2kL : U ≤ 2 * k * L := by
    have : 4 ≤ L := le_trans (by norm_num) hLX
    nlinarith
  have hu2U : u ≤ 2 * U := by omega
  have hu8 : u ^ 8 ≤ 256 * U ^ 8 := by
    calc u ^ 8 ≤ (2 * U) ^ 8 := Nat.pow_le_pow_left hu2U 8
      _ = 256 * U ^ 8 := by ring
  have hU9 : U ^ 9 ≤ K1 * U ^ 8 + K2 := by
    calc U ^ 9 ≤ (2 * k * L) ^ 9 := Nat.pow_le_pow_left hU2kL 9
      _ = 512 * k ^ 9 * L ^ 9 := by ring
      _ ≤ 512 * k ^ 9 * (4096 * (432 ^ 2 * u ^ 8 + e ^ 12)) := Nat.mul_le_mul_left _ hL9
      _ ≤ 512 * k ^ 9 * (4096 * (432 ^ 2 * (256 * U ^ 8) + e ^ 12)) := by
          apply Nat.mul_le_mul_left; apply Nat.mul_le_mul_left
          exact Nat.add_le_add_right (Nat.mul_le_mul_left _ hu8) _
      _ = K1 * U ^ 8 + K2 := by rw [hK1, hK2]; ring
  have hU8 : 1 ≤ U ^ 8 := Nat.one_le_pow _ _ (by omega)
  have hbig : (K1 + K2 + 1) * U ^ 8 ≤ U * U ^ 8 := Nat.mul_le_mul_right _ (by omega)
  have e0 : U * U ^ 8 = U ^ 9 := by ring
  have e1 : (K1 + K2 + 1) * U ^ 8 = K1 * U ^ 8 + K2 * U ^ 8 + U ^ 8 := by ring
  have e2 : K2 ≤ K2 * U ^ 8 := Nat.le_mul_of_pos_right _ hU8
  omega

/-- **Separation of the two delivery streams** (ANS-027A (5)): for every `k ≥ 1`, large primes `q` satisfy
`sA (k * q) < sB q`, i.e. 3 delivers `kq` before 4 delivers `q`. -/
theorem sep (k : ℕ) (hk : 1 ≤ k) : ∃ Q, ∀ q, Q ≤ q → sA (k * q) < sB q := by
  obtain ⟨N₀, hN₀⟩ := lemma3 h5 k
  refine ⟨N₀ + 7, fun q hq => ?_⟩
  have hB := sB_spec (show 5 ≤ q by omega)
  have hBq : q ≤ sB q + 2 := by have := A_le (sB q + 1); rw [hB.2] at this; omega
  have h4 := C_four_sB (show 5 ≤ q by omega)
  have h3 := hN₀ (sB q) (by omega)
  rw [h4, show q - 4 + 4 = q by omega] at h3
  have hle : sA (k * q) ≤ sB q := sA_le_of_C (by nlinarith) (by omega)
  rcases Nat.lt_or_eq_of_le hle with h | h
  · exact h
  · exfalso
    have hA := (sA_spec (show 3 ≤ k * q by nlinarith)).1
    rw [h, hB.1] at hA
    omega

end W2b

/-! ## Part 4: divisor counts of `2q`, `pq`, `2pq` -/

theorem dvd_p2_iff {p d : ℕ} (hp : p.Prime) (hp2 : 2 < p) : d ∣ p * 2 ↔ d = 1 ∨ d = 2 ∨ d = p ∨ d = p * 2 := by
  have hnd : ¬ p ∣ 2 := fun h => by have := Nat.le_of_dvd (by norm_num) h; omega
  rw [dvd_prime_mul_iff hp hnd, Nat.dvd_prime Nat.prime_two]
  constructor
  · rintro (h | ⟨e, he, rfl⟩)
    · omega
    · rcases (Nat.dvd_prime Nat.prime_two).mp he with rfl | rfl
      · right; right; left; ring
      · right; right; right; rfl
  · rintro (rfl | rfl | rfl | rfl)
    · left; left; rfl
    · left; right; rfl
    · right; exact ⟨1, one_dvd _, by ring⟩
    · right; exact ⟨2, dvd_rfl, rfl⟩

theorem dvd_qp_iff {p q d : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    d ∣ q * p ↔ d = 1 ∨ d = p ∨ d = q ∨ d = q * p := by
  have hnd : ¬ q ∣ p := fun h => hpq ((Nat.prime_dvd_prime_iff_eq hq hp).mp h).symm
  rw [dvd_prime_mul_iff hq hnd, Nat.dvd_prime hp]
  constructor
  · rintro (h | ⟨e, he, rfl⟩)
    · omega
    · rcases (Nat.dvd_prime hp).mp he with rfl | rfl
      · right; right; left; ring
      · right; right; right; rfl
  · rintro (rfl | rfl | rfl | rfl)
    · left; left; rfl
    · left; right; rfl
    · right; exact ⟨1, one_dvd _, by ring⟩
    · right; exact ⟨p, dvd_rfl, rfl⟩

theorem dvd_q2p_iff {p q d : ℕ} (hp : p.Prime) (hq : q.Prime) (hp2 : 2 < p) (hq2 : 2 < q) (hpq : p ≠ q) :
    d ∣ q * (p * 2) ↔ (d = 1 ∨ d = 2 ∨ d = p ∨ d = p * 2) ∨ (d = q ∨ d = q * 2 ∨ d = q * p ∨ d = q * (p * 2)) := by
  have hnd : ¬ q ∣ p * 2 := by
    intro h
    rcases (Nat.Prime.dvd_mul hq).mp h with h1 | h1
    · exact hpq ((Nat.prime_dvd_prime_iff_eq hq hp).mp h1).symm
    · have := Nat.le_of_dvd (by norm_num) h1; omega
  rw [dvd_prime_mul_iff hq hnd, dvd_p2_iff hp hp2]
  constructor
  · rintro (h | ⟨e, he, rfl⟩)
    · exact Or.inl h
    · right
      rcases (dvd_p2_iff hp hp2).mp he with rfl | rfl | rfl | rfl
      · left; ring
      · right; left; rfl
      · right; right; left; rfl
      · right; right; right; rfl
  · rintro (h | (rfl | rfl | rfl | rfl))
    · exact Or.inl h
    · right; exact ⟨1, one_dvd _, by ring⟩
    · right; exact ⟨2, (dvd_p2_iff hp hp2).mpr (by simp), rfl⟩
    · right; exact ⟨p, (dvd_p2_iff hp hp2).mpr (by simp), rfl⟩
    · right; exact ⟨p * 2, dvd_rfl, rfl⟩

/-- Visit of `2q`: successor `4 + C(q) + C(2q)`. -/
theorem succ_q2 {t q : ℕ} (hq : q.Prime) (hq2 : 2 < q) (ht : 4 ≤ t) (h : A t = q * 2) :
    A (t + 1) = 4 + C t q + C t (q * 2) := by
  have hs := succ_Cs t (by omega)
  rw [h, Cs_congr t (fun d => dvd_p2_iff hq hq2)] at hs
  rw [Cs_or t _ _ (by intros; omega), Cs_or t _ _ (by intros; omega), Cs_or t _ _ (by intros; omega),
    Cs_eq_C, Cs_eq_C, Cs_eq_C, Cs_eq_C, C_one (by omega), C_two_val ht] at hs
  omega

/-- Visit of `pq`: successor `2 + C(p) + C(q) + C(pq)`. -/
theorem succ_qp {t p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hp2 : 2 < p) (hq2 : 2 < q) (hpq : p ≠ q)
    (ht : 4 ≤ t) (h : A t = q * p) : A (t + 1) = 2 + C t p + C t q + C t (q * p) := by
  have hs := succ_Cs t (by omega)
  have h1 : 3 * q ≤ q * p := by nlinarith
  have h2 : 3 * p ≤ q * p := by nlinarith
  rw [h, Cs_congr t (fun d => dvd_qp_iff hp hq hpq)] at hs
  rw [Cs_or t _ _ (by intros; omega), Cs_or t _ _ (by intros; omega), Cs_or t _ _ (by intros; omega),
    Cs_eq_C, Cs_eq_C, Cs_eq_C, Cs_eq_C, C_one (by omega)] at hs
  omega

/-- Visit of `2pq`. -/
theorem succ_q2p {t p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hp2 : 2 < p) (hq2 : 2 < q) (hpq : p ≠ q)
    (ht : 4 ≤ t) (h : A t = q * (p * 2)) :
    A (t + 1) + 1 = 5 + C t p + C t (p * 2) + C t q + C t (q * 2) + C t (q * p) + C t (q * (p * 2)) := by
  have hs := succ_Cs t (by omega)
  have hpo : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  have hqo : q % 2 = 1 := Nat.odd_iff.mp (hq.odd_of_ne_two (by omega))
  have h1 : 3 * q ≤ q * p := by nlinarith
  have h2 : 3 * p ≤ q * p := by nlinarith
  have h3 : q * (p * 2) = 2 * (q * p) := by ring
  rw [h, Cs_congr t (fun d => dvd_q2p_iff hp hq hp2 hq2 hpq)] at hs
  rw [Cs_or t _ _ (by intros; omega)] at hs
  rw [Cs_or t _ _ (by intros; omega), Cs_or t _ _ (by intros; omega), Cs_or t _ _ (by intros; omega),
    Cs_or t _ _ (by intros; omega), Cs_or t _ _ (by intros; omega), Cs_or t _ _ (by intros; omega)] at hs
  simp only [Cs_eq_C] at hs
  rw [C_one (by omega), C_two_val ht] at hs
  omega

/-! ## Part 5: Theorem 4 for `2p`, and "5 or 12 recurs" -/

/-- An occurrence of rank `r`. -/
theorem rank_occ {v r n : ℕ} (hr : 1 ≤ r) (h : r ≤ C n v) : ∃ s, s ≤ n ∧ A s = v ∧ C s v = r := by
  rw [C_eq_cnt] at h
  obtain ⟨i, hi, hc⟩ := ranked_visit v (r - 1) (n := n + 1) (by omega)
  refine ⟨i, ?_, hi, by rw [C_at hi, hc]; omega⟩
  by_contra hlt
  push Not at hlt
  have := cnt_mono v (show n + 1 ≤ i by omega)
  omega

theorem late {t v : ℕ} (h : A t = v) : v ≤ t + 1 := by rw [← h]; exact A_le t

section W2c

variable (h5 : ¬ {i : ℕ | A i = 5}.Infinite)
include h5

omit h5 in
/-- The two-step table of `2q` and of `pq` (ANS-027A, Lemma 2 and the remark after it), in the form used:
a value `x` whose visits output `4 + C(q) + C(x)` is first visited after `q`, and has at most one visit while
`q` has at most one visit. -/
theorem LQ {x q T : ℕ} (hT : ∀ t, T ≤ t → ¬ Forb (A t)) (hx3 : 3 ≤ x) (hlate : ∀ t, A t = x → T ≤ t + 1)
    (hform : ∀ t, A t = x → A (t + 1) = 4 + C t q + C t x) :
    (∀ t, A t = x → 1 ≤ C t q) ∧ (∀ n, 2 ≤ C n x → 2 ≤ C n q) := by
  have hf := fo_spec hx3
  have hCf : C (fo x) x = 1 := by rw [C_at hf, cnt_fo_zero hx3]
  have h1 : 1 ≤ C (fo x) q := by
    have := hform _ hf
    have hF := hT _ (hlate _ hf)
    unfold Forb at hF
    omega
  refine ⟨fun t ht => le_trans h1 (C_mono q (fo_le hx3 ht)), fun n hn => ?_⟩
  obtain ⟨s, hsn, hs, hCs⟩ := rank_occ (show 1 ≤ 2 by norm_num) hn
  have hfs : fo x ≤ s := fo_le hx3 hs
  have h1s := le_trans h1 (C_mono q hfs)
  have := hform _ hs
  have hF := hT _ (hlate _ hs)
  unfold Forb at hF
  have : 2 ≤ C s q := by omega
  exact le_trans this (C_mono q hsn)

omit h5 in
/-- Occurrences of a large prime are exactly its two deliveries. -/
theorem occ_prime {P p t : ℕ} (hP : ∀ p, p.Prime → P ≤ p → ∀ n, C n p ≤ 2) (hp : p.Prime) (hPp : P ≤ p)
    (hp5 : 5 ≤ p) (h : A t = p) : t = sA p + 1 ∨ t = sB p + 1 := by
  by_contra hne
  push Not at hne
  have hA := (sA_spec (show 3 ≤ p by omega)).2
  have hB := (sB_spec hp5).2
  obtain ⟨m, hm⟩ := three_visits (sA_ne_sB hp5) (Ne.symm hne.1) (Ne.symm hne.2) hA hB h
  have := hP p hp hPp m
  rw [C_eq_cnt] at this
  have := cnt_mono p (show m ≤ m + 1 by omega)
  omega

omit h5 in
/-- Before 4 delivers a large prime `q`, its count is at most 1. -/
theorem C_le_one_before {P q n : ℕ} (hP : ∀ p, p.Prime → P ≤ p → ∀ n, C n p ≤ 2) (hq : q.Prime)
    (hPq : P ≤ q) (hq5 : 5 ≤ q) (hn : n < sB q + 1) : C n q ≤ 1 := by
  unfold C
  have : (range (n + 1)).filter (fun j => A j = q) ⊆ {sA q + 1} := by
    intro j hj
    simp only [mem_filter, mem_range] at hj
    rcases occ_prime hP hq hPq hq5 hj.2 with h | h
    · simp [h]
    · omega
  exact (card_le_card this).trans (by simp)

omit h5 in
/-- The common core of Theorem 4 and Corollary 6: at the delivery of `2pq` by 3, the counts of `q, 2q, pq`
are all 1. -/
theorem D_three {P T p q : ℕ} (hP : ∀ p, p.Prime → P ≤ p → ∀ n, C n p ≤ 2) (hT : ∀ t, T ≤ t → ¬ Forb (A t))
    (hp : p.Prime) (hq : q.Prime) (hp5 : 5 ≤ p) (hpq : p < q) (hPq : P ≤ q) (hTq : T ≤ q)
    (hp2fin : ∀ t, q ≤ t + 1 → C t p = 2)
    (hsep : sA ((p * 2) * q) < sB q) :
    C (sA ((p * 2) * q) + 1) q = 1 ∧ C (sA ((p * 2) * q) + 1) (q * 2) = 1 ∧
      C (sA ((p * 2) * q) + 1) (q * p) = 1 := by
  set a := sA ((p * 2) * q) + 1 with ha
  have hq5 : 5 ≤ q := by omega
  have hx : 3 ≤ (p * 2) * q := by nlinarith
  -- the deliveries of q, 2q, pq by 3 come before a
  have lt1 : sA q < sA (q * 2) := sA_lt (by omega) (by omega)
  have lt2 : sA (q * 2) < sA (q * p) := sA_lt (by omega) (by nlinarith)
  have lt3 : sA (q * p) < sA ((p * 2) * q) := sA_lt (by nlinarith) (by nlinarith)
  have dq := (sA_spec (show 3 ≤ q by omega)).2
  have d2q := (sA_spec (show 3 ≤ q * 2 by omega)).2
  have dqp := (sA_spec (show 3 ≤ q * p by nlinarith)).2
  have hCq : C a q = 1 := by
    have h1 := C_le_one_before hP hq hPq hq5 (show a < sB q + 1 by omega)
    have h2 := le_trans (C_pos dq) (C_mono q (show sA q + 1 ≤ a by omega))
    omega
  -- 2q: visits output 4 + C(q) + C(2q)
  have L2 := LQ (q := q) hT (show 3 ≤ q * 2 by omega)
    (fun t ht => by have := late ht; omega)
    (fun t ht => succ_q2 hq (by omega) (by have := late ht; omega) ht)
  have hC2 : C a (q * 2) = 1 := by
    have h2 := le_trans (C_pos d2q) (C_mono (q * 2) (show sA (q * 2) + 1 ≤ a by omega))
    by_contra hne
    have := L2.2 a (by omega)
    omega
  -- pq: visits output 2 + C(p) + C(q) + C(pq) = 4 + C(q) + C(pq), since p is finished
  have Lp := LQ (q := q) hT (show 3 ≤ q * p by nlinarith)
    (fun t ht => by have := late ht; have : q ≤ q * p := Nat.le_mul_of_pos_right q (by omega); omega)
    (fun t ht => by
      have hl := late ht
      have hqp : q ≤ q * p := Nat.le_mul_of_pos_right q (by omega)
      have e1 := succ_qp hp hq (by omega) (by omega) (by omega) (by omega) ht
      have e2 := hp2fin t (by omega)
      omega)
  have hCp : C a (q * p) = 1 := by
    have h2 := le_trans (C_pos dqp) (C_mono (q * p) (show sA (q * p) + 1 ≤ a by omega))
    by_contra hne
    have := Lp.2 a (by omega)
    omega
  exact ⟨hCq, hC2, hCp⟩

/-- **ANS-027A, Theorem 4, the `2p` part** (under `h5`): large primes `p` have `2p` visited at most twice. -/
theorem mu2p : ∃ P₂, ∀ p, p.Prime → P₂ ≤ p → ∀ n, C n (p * 2) ≤ 2 := by
  classical
  obtain ⟨P, hP⟩ := primes_le_two h5
  obtain ⟨T, hT⟩ := cutoff h5
  refine ⟨P + T + 5, fun p hp hpb n => ?_⟩
  by_contra hn
  push Not at hn
  have hp5 : 5 ≤ p := by omega
  have hx2 : 3 ≤ p * 2 := by omega
  -- the table of 2p: its visits output 4 + C(p) + C(2p)
  have L1 := LQ (q := p) hT hx2 (fun t ht => by have := late ht; omega)
    (fun t ht => succ_q2 hp (by omega) (by have := late ht; omega) ht)
  -- 2p has no fourth visit
  have h4 : ∀ m, C m (p * 2) ≤ 3 := by
    intro m
    by_contra hm
    push Not at hm
    obtain ⟨s, -, hs, hCs⟩ := rank_occ (show 1 ≤ 4 by norm_num) hm
    have hq2 := L1.2 s (by omega)
    have hqle := hP p hp (by omega) s
    have := succ_q2 hp (by omega) (by have := late hs; omega) hs
    have hF := hT (s + 1) (by have := late hs; omega)
    unfold Forb at hF
    omega
  -- after time T₂ the counts of p and 2p are final: 2 and 3
  have hB := sB_spec hp5
  have hA := sA_spec (show 3 ≤ p by omega)
  set T₂ := n + sB p + sA p + 2 with hT₂
  have hCp2 : ∀ t, T₂ ≤ t → C t p = 2 := by
    intro t ht
    have h1 := hP p hp (by omega) t
    have h2 : 2 ≤ C t p := by
      rcases Nat.lt_or_gt_of_ne (sA_ne_sB hp5) with h | h
      · exact le_trans (C_two h hA.2 hB.2) (C_mono p (by omega))
      · exact le_trans (C_two h hB.2 hA.2) (C_mono p (by omega))
    omega
  have hC2p : ∀ t, T₂ ≤ t → C t (p * 2) = 3 := by
    intro t ht
    have := h4 t
    have := C_mono (p * 2) (show n ≤ t by omega)
    omega
  -- choose a large prime q
  obtain ⟨Qs, hQs⟩ := sep h5 (p * 2) (by omega)
  obtain ⟨q, hqb, hq⟩ := Nat.exists_infinite_primes (P + T + T₂ + Qs + p + 5)
  have hpq : p < q := by omega
  have hsep := hQs q (by omega)
  have hD := D_three hP hT hp hq hp5 hpq (by omega) (by omega)
    (fun t ht => hCp2 t (by omega)) hsep
  set a := sA ((p * 2) * q) + 1
  have hx : 3 ≤ (p * 2) * q := by nlinarith
  have hAa : A a = (p * 2) * q := (sA_spec hx).2
  have hqx : q ≤ (p * 2) * q := Nat.le_mul_of_pos_left q (by omega)
  -- the successor formula of 2pq at its late visits
  have hform : ∀ t, A t = (p * 2) * q → A (t + 1) + 1 =
      5 + 2 + 3 + C t q + C t (q * 2) + C t (q * p) + C t ((p * 2) * q) := by
    intro t ht
    have hl := late ht
    have ht' : A t = q * (p * 2) := by rw [ht]; ring
    have := succ_q2p hp hq (by omega) (by omega) (by omega) (by omega) ht'
    rw [hCp2 t (by omega), hC2p t (by omega), show q * (p * 2) = (p * 2) * q by ring] at this
    omega
  have hFa := hT (a + 1) (by have := late hAa; omega)
  have hfa := hform a hAa
  obtain ⟨d1, d2, d3⟩ := hD
  have hj := C_pos hAa
  unfold Forb at hFa
  -- j = C a (2pq) is at least 3
  have hj3 : 3 ≤ C a ((p * 2) * q) := by omega
  -- the first and second visits of 2pq come before a
  obtain ⟨f1, hf1a, hf1, hCf1⟩ := rank_occ (show 1 ≤ 1 by norm_num) (show 1 ≤ C a ((p * 2) * q) by omega)
  obtain ⟨s2, hs2a, hs2, hCs2⟩ := rank_occ (show 1 ≤ 2 by norm_num) (show 2 ≤ C a ((p * 2) * q) by omega)
  have hf1s2 : f1 ≤ s2 := by
    by_contra h
    push Not at h
    have := C_mono ((p * 2) * q) h.le
    omega
  have m1 := C_mono q hf1s2
  have m2 := C_mono (q * 2) hf1s2
  have m3 := C_mono (q * p) hf1s2
  have n1 := C_mono q hs2a
  have n2 := C_mono (q * 2) hs2a
  have n3 := C_mono (q * p) hs2a
  have e1 := hform f1 hf1
  have e2 := hform s2 hs2
  have F1 := hT (f1 + 1) (by have := late hf1; omega)
  have F2 := hT (s2 + 1) (by have := late hs2; omega)
  unfold Forb at F1 F2
  omega

omit h5 in
/-- **ANS-027A, Corollary 6, first half, unconditional form: 5 or 12 occurs infinitely often.** -/
theorem five_or_twelve : {i : ℕ | A i = 5}.Infinite ∨ {i : ℕ | A i = 12}.Infinite := by
  classical
  by_cases h5' : {i : ℕ | A i = 5}.Infinite
  · exact Or.inl h5'
  right
  obtain ⟨P, hP⟩ := primes_le_two h5'
  obtain ⟨T, hT⟩ := cutoff h5'
  obtain ⟨P₂, hP₂⟩ := mu2p h5'
  obtain ⟨p, hpb, hp⟩ := Nat.exists_infinite_primes (P + T + P₂ + 5)
  have hp5 : 5 ≤ p := by omega
  have hB := sB_spec hp5
  have hA := sA_spec (show 3 ≤ p by omega)
  have hA2 := sA_spec (show 3 ≤ p * 2 by omega)
  have hB2 := sB_spec (show 5 ≤ p * 2 by omega)
  set T₂ := sB p + sA p + sB (p * 2) + sA (p * 2) + 2 with hT₂
  have hCp2 : ∀ t, T₂ ≤ t → C t p = 2 := by
    intro t ht
    have h1 := hP p hp (by omega) t
    have h2 : 2 ≤ C t p := by
      rcases Nat.lt_or_gt_of_ne (sA_ne_sB hp5) with h | h
      · exact le_trans (C_two h hA.2 hB.2) (C_mono p (by omega))
      · exact le_trans (C_two h hB.2 hA.2) (C_mono p (by omega))
    omega
  have hC2p : ∀ t, T₂ ≤ t → C t (p * 2) = 2 := by
    intro t ht
    have h1 := hP₂ p hp (by omega) t
    have h2 : 2 ≤ C t (p * 2) := by
      rcases Nat.lt_or_gt_of_ne (sA_ne_sB (show 5 ≤ p * 2 by omega)) with h | h
      · exact le_trans (C_two h hA2.2 hB2.2) (C_mono _ (by omega))
      · exact le_trans (C_two h hB2.2 hA2.2) (C_mono _ (by omega))
    omega
  obtain ⟨Qs, hQs⟩ := sep h5' (p * 2) (by omega)
  refine Set.infinite_of_forall_exists_gt fun b => ?_
  obtain ⟨q, hqb, hq⟩ := Nat.exists_infinite_primes (P + T + T₂ + Qs + p + b + 5)
  have hpq : p < q := by omega
  have hsep := hQs q (by omega)
  obtain ⟨d1, d2, d3⟩ := D_three hP hT hp hq hp5 hpq (by omega) (by omega)
    (fun t ht => hCp2 t (by omega)) hsep
  set a := sA ((p * 2) * q) + 1
  have hx : 3 ≤ (p * 2) * q := by nlinarith
  have hAa : A a = (p * 2) * q := (sA_spec hx).2
  have hqx : q ≤ (p * 2) * q := Nat.le_mul_of_pos_left q (by omega)
  have hform : ∀ t, A t = (p * 2) * q → A (t + 1) + 1 =
      5 + 2 + 2 + C t q + C t (q * 2) + C t (q * p) + C t ((p * 2) * q) := by
    intro t ht
    have hl := late ht
    have ht' : A t = q * (p * 2) := by rw [ht]; ring
    have := succ_q2p hp hq (by omega) (by omega) (by omega) (by omega) ht'
    rw [hCp2 t (by omega), hC2p t (by omega), show q * (p * 2) = (p * 2) * q by ring] at this
    omega
  have hfa := hform a hAa
  have hFa := hT (a + 1) (by have := late hAa; omega)
  unfold Forb at hFa
  have hj := C_pos hAa
  have hla := late hAa
  -- some visit of 2pq up to a outputs 12
  rcases Nat.lt_or_ge (C a ((p * 2) * q)) 2 with hj1 | hj2
  · exact ⟨a + 1, show A (a + 1) = 12 by omega, by omega⟩
  · obtain ⟨f1, hf1a, hf1, hCf1⟩ := rank_occ (show 1 ≤ 1 by norm_num) (show 1 ≤ C a ((p * 2) * q) by omega)
    obtain ⟨s2, hs2a, hs2, hCs2⟩ := rank_occ (show 1 ≤ 2 by norm_num) hj2
    have hf1s2 : f1 ≤ s2 := by
      by_contra h
      push Not at h
      have := C_mono ((p * 2) * q) h.le
      omega
    have m1 := C_mono q hf1s2
    have m2 := C_mono (q * 2) hf1s2
    have m3 := C_mono (q * p) hf1s2
    have n1 := C_mono q hs2a
    have n2 := C_mono (q * 2) hs2a
    have n3 := C_mono (q * p) hs2a
    have e1 := hform f1 hf1
    have e2 := hform s2 hs2
    have lf1 := late hf1
    have ls2 := late hs2
    have F1 := hT (f1 + 1) (by omega)
    have F2 := hT (s2 + 1) (by omega)
    unfold Forb at F1 F2
    by_cases h12 : A (f1 + 1) = 12
    · exact ⟨f1 + 1, h12, by omega⟩
    · exact ⟨s2 + 1, show A (s2 + 1) = 12 by omega, by omega⟩

/-! ## Part 6: Theorem 4 for `pq` (p fixed, q large) and "5 or 16 recurs" -/

omit h5 in
theorem dvd_rqp_iff {p q r d : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hpq : p ≠ q) (hrp : r ≠ p)
    (hrq : r ≠ q) : d ∣ r * (q * p) ↔ (d = 1 ∨ d = p ∨ d = q ∨ d = q * p) ∨
      (d = r ∨ d = r * p ∨ d = r * q ∨ d = r * (q * p)) := by
  have hnd : ¬ r ∣ q * p := by
    intro h
    rcases (Nat.Prime.dvd_mul hr).mp h with h1 | h1
    · exact hrq ((Nat.prime_dvd_prime_iff_eq hr hq).mp h1)
    · exact hrp ((Nat.prime_dvd_prime_iff_eq hr hp).mp h1)
  rw [dvd_prime_mul_iff hr hnd, dvd_qp_iff hp hq hpq]
  constructor
  · rintro (h | ⟨e, he, rfl⟩)
    · exact Or.inl h
    · right
      rcases (dvd_qp_iff hp hq hpq).mp he with rfl | rfl | rfl | rfl
      · left; ring
      · right; left; rfl
      · right; right; left; rfl
      · right; right; right; rfl
  · rintro (h | (rfl | rfl | rfl | rfl))
    · exact Or.inl h
    · right; exact ⟨1, one_dvd _, by ring⟩
    · right; exact ⟨p, (dvd_qp_iff hp hq hpq).mpr (by simp), rfl⟩
    · right; exact ⟨q, (dvd_qp_iff hp hq hpq).mpr (by simp), rfl⟩
    · right; exact ⟨q * p, dvd_rfl, rfl⟩

omit h5 in
/-- Visit of `pqr` (`p < q`, `qp < r`). -/
theorem succ_rqp {t p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hp5 : 5 ≤ p) (hpq : p < q)
    (hqr : q * p < r) (ht : 4 ≤ t) (h : A t = r * (q * p)) :
    A (t + 1) + 1 = 3 + C t p + C t q + C t (q * p) + C t r + C t (r * p) + C t (r * q) + C t (r * (q * p)) := by
  have hs := succ_Cs t (by omega)
  have h1 : 5 * q ≤ q * p := by nlinarith
  have h2 : 5 * r ≤ r * p := by nlinarith
  have h3 : r * p < r * q := Nat.mul_lt_mul_of_pos_left hpq (by omega)
  have h4 : 5 * (r * q) ≤ r * (q * p) := by nlinarith
  rw [h, Cs_congr t (fun d => dvd_rqp_iff hp hq hr (by omega) (by omega) (by omega))] at hs
  rw [Cs_or t _ _ (by intros; omega)] at hs
  rw [Cs_or t _ _ (by intros; omega), Cs_or t _ _ (by intros; omega), Cs_or t _ _ (by intros; omega),
    Cs_or t _ _ (by intros; omega), Cs_or t _ _ (by intros; omega), Cs_or t _ _ (by intros; omega)] at hs
  simp only [Cs_eq_C] at hs
  rw [C_one (by omega)] at hs
  omega

omit h5 in
/-- General form of `D_three`: at the delivery of `X` by 3, the counts of `r`, `r u`, `r v` are 1. -/
theorem D_gen {P T r u v X : ℕ} (hP : ∀ p, p.Prime → P ≤ p → ∀ n, C n p ≤ 2) (hT : ∀ t, T ≤ t → ¬ Forb (A t))
    (hr : r.Prime) (hPr : P ≤ r) (hr5 : 5 ≤ r) (hTr : T ≤ r) (hu : 2 ≤ u) (huv : u < v) (hvX : r * v < X)
    (hfu : ∀ t, A t = r * u → A (t + 1) = 4 + C t r + C t (r * u))
    (hfv : ∀ t, A t = r * v → A (t + 1) = 4 + C t r + C t (r * v))
    (hsep : sA X < sB r) :
    C (sA X + 1) r = 1 ∧ C (sA X + 1) (r * u) = 1 ∧ C (sA X + 1) (r * v) = 1 := by
  set a := sA X + 1 with ha
  have hru : r < r * u := by nlinarith
  have hruv : r * u < r * v := Nat.mul_lt_mul_of_pos_left huv (by omega)
  have lt1 : sA r < sA (r * u) := sA_lt (by omega) hru
  have lt2 : sA (r * u) < sA (r * v) := sA_lt (by omega) hruv
  have lt3 : sA (r * v) < sA X := sA_lt (by omega) hvX
  have dq := (sA_spec (show 3 ≤ r by omega)).2
  have du := (sA_spec (show 3 ≤ r * u by omega)).2
  have dv := (sA_spec (show 3 ≤ r * v by omega)).2
  have hCr : C a r = 1 := by
    have h1 := C_le_one_before hP hr hPr hr5 (show a < sB r + 1 by omega)
    have h2 := le_trans (C_pos dq) (C_mono r (show sA r + 1 ≤ a by omega))
    omega
  have Lu := LQ (q := r) hT (show 3 ≤ r * u by omega) (fun t ht => by have := late ht; omega) hfu
  have Lv := LQ (q := r) hT (show 3 ≤ r * v by omega) (fun t ht => by have := late ht; omega) hfv
  have hCu : C a (r * u) = 1 := by
    have h2 := le_trans (C_pos du) (C_mono (r * u) (show sA (r * u) + 1 ≤ a by omega))
    by_contra hne
    have := Lu.2 a (by omega)
    omega
  have hCv : C a (r * v) = 1 := by
    have h2 := le_trans (C_pos dv) (C_mono (r * v) (show sA (r * v) + 1 ≤ a by omega))
    by_contra hne
    have := Lv.2 a (by omega)
    omega
  exact ⟨hCr, hCu, hCv⟩

/-- **ANS-027A, Theorem 4 for `pq`, in the separated form**: for a fixed large prime `p`, every large prime `q`
has `pq` visited at most twice. -/
theorem mu_pq : ∃ P₃, ∀ p, p.Prime → P₃ ≤ p → ∃ Q, ∀ q, q.Prime → Q ≤ q → ∀ n, C n (q * p) ≤ 2 := by
  classical
  obtain ⟨P, hP⟩ := primes_le_two h5
  obtain ⟨T, hT⟩ := cutoff h5
  refine ⟨P + T + 5, fun p hp hpb => ?_⟩
  have hp5 : 5 ≤ p := by omega
  have hAp := sA_spec (show 3 ≤ p by omega)
  have hBp := sB_spec hp5
  set Tp := sB p + sA p + 2 with hTp
  have hCp : ∀ t, Tp ≤ t → C t p = 2 := by
    intro t ht
    have h1 := hP p hp (by omega) t
    have h2 : 2 ≤ C t p := by
      rcases Nat.lt_or_gt_of_ne (sA_ne_sB hp5) with h | h
      · exact le_trans (C_two h hAp.2 hBp.2) (C_mono p (by omega))
      · exact le_trans (C_two h hBp.2 hAp.2) (C_mono p (by omega))
    omega
  refine ⟨Tp + P + T + p + 5, fun q hq hqb n => ?_⟩
  by_contra hn
  push Not at hn
  have hq5 : 5 ≤ q := by omega
  have hpq : p < q := by omega
  have hqp : q ≤ q * p := Nat.le_mul_of_pos_right q (by omega)
  have hx : 3 ≤ q * p := by omega
  have hformx : ∀ t, A t = q * p → A (t + 1) = 4 + C t q + C t (q * p) := by
    intro t ht
    have hl := late ht
    have e1 := succ_qp hp hq (by omega) (by omega) (by omega) (by omega) ht
    have e2 := hCp t (by omega)
    omega
  have L1 := LQ (q := q) hT hx (fun t ht => by have := late ht; omega) hformx
  have h4 : ∀ m, C m (q * p) ≤ 3 := by
    intro m
    by_contra hm
    push Not at hm
    obtain ⟨s, -, hs, hCs⟩ := rank_occ (show 1 ≤ 4 by norm_num) hm
    have hq2 := L1.2 s (by omega)
    have hqle := hP q hq (by omega) s
    have := hformx s hs
    have hF := hT (s + 1) (by have := late hs; omega)
    unfold Forb at hF
    omega
  have hAq := sA_spec (show 3 ≤ q by omega)
  have hBq := sB_spec hq5
  set T₃ := n + sB q + sA q + Tp + 2 with hT₃
  have hCq : ∀ t, T₃ ≤ t → C t q = 2 := by
    intro t ht
    have h1 := hP q hq (by omega) t
    have h2 : 2 ≤ C t q := by
      rcases Nat.lt_or_gt_of_ne (sA_ne_sB hq5) with h | h
      · exact le_trans (C_two h hAq.2 hBq.2) (C_mono q (by omega))
      · exact le_trans (C_two h hBq.2 hAq.2) (C_mono q (by omega))
    omega
  have hCx : ∀ t, T₃ ≤ t → C t (q * p) = 3 := by
    intro t ht
    have := h4 t
    have := C_mono (q * p) (show n ≤ t by omega)
    omega
  obtain ⟨Qs, hQs⟩ := sep h5 (q * p) (by omega)
  obtain ⟨r, hrb, hr⟩ := Nat.exists_infinite_primes (P + T + T₃ + Qs + q * p + 5)
  have hsep := hQs r (by omega)
  have hqpr : q * p < r := by omega
  have hrp : r ≤ r * p := Nat.le_mul_of_pos_right r (by omega)
  have hrq : r ≤ r * q := Nat.le_mul_of_pos_right r (by omega)
  have hvX : r * q < (q * p) * r := by
    have : r * q * 1 < r * q * p := Nat.mul_lt_mul_of_pos_left (by omega) (Nat.mul_pos (by omega) (by omega))
    calc r * q = r * q * 1 := by ring
      _ < r * q * p := this
      _ = (q * p) * r := by ring
  obtain ⟨d1, d2, d3⟩ := D_gen hP hT hr (by omega) (by omega) (by omega) (show 2 ≤ p by omega) hpq hvX
    (fun t ht => by
      have hl := late ht
      have e1 := succ_qp hp hr (by omega) (by omega) (by omega) (by omega) ht
      have e2 := hCp t (by omega)
      omega)
    (fun t ht => by
      have hl := late ht
      have e1 := succ_qp hq hr (by omega) (by omega) (by omega) (by omega) ht
      have e2 := hCq t (by omega)
      omega)
    hsep
  set a := sA ((q * p) * r) + 1
  have hX : 3 ≤ (q * p) * r := by nlinarith
  have hAa : A a = (q * p) * r := (sA_spec hX).2
  have hrX : r ≤ (q * p) * r := Nat.le_mul_of_pos_left r (by positivity)
  have hform : ∀ t, A t = (q * p) * r → A (t + 1) + 1 =
      3 + 2 + 2 + 3 + C t r + C t (r * p) + C t (r * q) + C t ((q * p) * r) := by
    intro t ht
    have hl := late ht
    have ht' : A t = r * (q * p) := by rw [ht]; ring
    have := succ_rqp hp hq hr hp5 hpq hqpr (by omega) ht'
    rw [hCp t (by omega), hCq t (by omega), hCx t (by omega), show r * (q * p) = (q * p) * r by ring] at this
    omega
  have hFa := hT (a + 1) (by have := late hAa; omega)
  have hfa := hform a hAa
  have hj := C_pos hAa
  unfold Forb at hFa
  have hj3 : 3 ≤ C a ((q * p) * r) := by omega
  obtain ⟨f1, hf1a, hf1, hCf1⟩ := rank_occ (show 1 ≤ 1 by norm_num) (show 1 ≤ C a ((q * p) * r) by omega)
  obtain ⟨s2, hs2a, hs2, hCs2⟩ := rank_occ (show 1 ≤ 2 by norm_num) (show 2 ≤ C a ((q * p) * r) by omega)
  have hf1s2 : f1 ≤ s2 := by
    by_contra h
    push Not at h
    have := C_mono ((q * p) * r) h.le
    omega
  have m1 := C_mono r hf1s2
  have m2 := C_mono (r * p) hf1s2
  have m3 := C_mono (r * q) hf1s2
  have n1 := C_mono r hs2a
  have n2 := C_mono (r * p) hs2a
  have n3 := C_mono (r * q) hs2a
  have e1 := hform f1 hf1
  have e2 := hform s2 hs2
  have F1 := hT (f1 + 1) (by have := late hf1; omega)
  have F2 := hT (s2 + 1) (by have := late hs2; omega)
  unfold Forb at F1 F2
  omega

/-- **ANS-027A, Theorem 4, `pq` part, the step "μ(pq) ≠ 3"** (under `h5`): for all large primes `p < q`, the
count of `pq` is not eventually 3. (With the table of Lemma 2, μ(pq) ∈ {2, 3, 6}, this gives μ(pq) ∈ {2, 6}; the
table itself is not formalized here.) -/
theorem mu_pq_ne3 : ∃ P₃, ∀ p q, p.Prime → q.Prime → P₃ ≤ p → p < q → ¬ ∃ n, ∀ m, n ≤ m → C m (q * p) = 3 := by
  classical
  obtain ⟨P, hP⟩ := primes_le_two h5
  obtain ⟨T, hT⟩ := cutoff h5
  refine ⟨P + T + 5, fun p q hp hq hpb hpq => ?_⟩
  rintro ⟨n, hn⟩
  have hp5 : 5 ≤ p := by omega
  have hq5 : 5 ≤ q := by omega
  have hAp := sA_spec (show 3 ≤ p by omega)
  have hBp := sB_spec hp5
  set Tp := sB p + sA p + 2 with hTp
  have hCp : ∀ t, Tp ≤ t → C t p = 2 := by
    intro t ht
    have h1 := hP p hp (by omega) t
    have h2 : 2 ≤ C t p := by
      rcases Nat.lt_or_gt_of_ne (sA_ne_sB hp5) with h | h
      · exact le_trans (C_two h hAp.2 hBp.2) (C_mono p (by omega))
      · exact le_trans (C_two h hBp.2 hAp.2) (C_mono p (by omega))
    omega
  have hqp : q ≤ q * p := Nat.le_mul_of_pos_right q (by omega)
  have hAq := sA_spec (show 3 ≤ q by omega)
  have hBq := sB_spec hq5
  set T₃ := n + sB q + sA q + Tp + 2 with hT₃
  have hCq : ∀ t, T₃ ≤ t → C t q = 2 := by
    intro t ht
    have h1 := hP q hq (by omega) t
    have h2 : 2 ≤ C t q := by
      rcases Nat.lt_or_gt_of_ne (sA_ne_sB hq5) with h | h
      · exact le_trans (C_two h hAq.2 hBq.2) (C_mono q (by omega))
      · exact le_trans (C_two h hBq.2 hAq.2) (C_mono q (by omega))
    omega
  have hCx : ∀ t, T₃ ≤ t → C t (q * p) = 3 := fun t ht => hn t (by omega)
  obtain ⟨Qs, hQs⟩ := sep h5 (q * p) (by omega)
  obtain ⟨r, hrb, hr⟩ := Nat.exists_infinite_primes (P + T + T₃ + Qs + q * p + 5)
  have hsep := hQs r (by omega)
  have hqpr : q * p < r := by omega
  have hrp : r ≤ r * p := Nat.le_mul_of_pos_right r (by omega)
  have hrq : r ≤ r * q := Nat.le_mul_of_pos_right r (by omega)
  have hvX : r * q < (q * p) * r := by
    have : r * q * 1 < r * q * p := Nat.mul_lt_mul_of_pos_left (by omega) (Nat.mul_pos (by omega) (by omega))
    calc r * q = r * q * 1 := by ring
      _ < r * q * p := this
      _ = (q * p) * r := by ring
  obtain ⟨d1, d2, d3⟩ := D_gen hP hT hr (by omega) (by omega) (by omega) (show 2 ≤ p by omega) hpq hvX
    (fun t ht => by
      have hl := late ht
      have e1 := succ_qp hp hr (by omega) (by omega) (by omega) (by omega) ht
      have e2 := hCp t (by omega)
      omega)
    (fun t ht => by
      have hl := late ht
      have e1 := succ_qp hq hr (by omega) (by omega) (by omega) (by omega) ht
      have e2 := hCq t (by omega)
      omega)
    hsep
  set a := sA ((q * p) * r) + 1
  have hX : 3 ≤ (q * p) * r := by nlinarith
  have hAa : A a = (q * p) * r := (sA_spec hX).2
  have hrX : r ≤ (q * p) * r := Nat.le_mul_of_pos_left r (by positivity)
  have hform : ∀ t, A t = (q * p) * r → A (t + 1) + 1 =
      3 + 2 + 2 + 3 + C t r + C t (r * p) + C t (r * q) + C t ((q * p) * r) := by
    intro t ht
    have hl := late ht
    have ht' : A t = r * (q * p) := by rw [ht]; ring
    have := succ_rqp hp hq hr hp5 hpq hqpr (by omega) ht'
    rw [hCp t (by omega), hCq t (by omega), hCx t (by omega), show r * (q * p) = (q * p) * r by ring] at this
    omega
  have hFa := hT (a + 1) (by have := late hAa; omega)
  have hfa := hform a hAa
  have hj := C_pos hAa
  unfold Forb at hFa
  have hj3 : 3 ≤ C a ((q * p) * r) := by omega
  obtain ⟨f1, hf1a, hf1, hCf1⟩ := rank_occ (show 1 ≤ 1 by norm_num) (show 1 ≤ C a ((q * p) * r) by omega)
  obtain ⟨s2, hs2a, hs2, hCs2⟩ := rank_occ (show 1 ≤ 2 by norm_num) (show 2 ≤ C a ((q * p) * r) by omega)
  have hf1s2 : f1 ≤ s2 := by
    by_contra h
    push Not at h
    have := C_mono ((q * p) * r) h.le
    omega
  have m1 := C_mono r hf1s2
  have m2 := C_mono (r * p) hf1s2
  have m3 := C_mono (r * q) hf1s2
  have n1 := C_mono r hs2a
  have n2 := C_mono (r * p) hs2a
  have n3 := C_mono (r * q) hs2a
  have e1 := hform f1 hf1
  have e2 := hform s2 hs2
  have F1 := hT (f1 + 1) (by have := late hf1; omega)
  have F2 := hT (s2 + 1) (by have := late hs2; omega)
  unfold Forb at F1 F2
  omega


omit h5 in
/-- The scalar core of the 16-half: a value `x` whose visits output `8 + D + C(x)` (D the total count of three
values `q, u, v`), with all counts ≤ 2, counts ≤ 1 before time `tB`, the delivery `a < tB` at `D = 3`, and a later
visit `bb` at `D = 6`, has a visit that outputs 16. -/
theorem sixteen_core {T x q u v a bb tB : ℕ} (hT : ∀ t, T ≤ t → ¬ Forb (A t))
    (hform : ∀ t, A t = x → A (t + 1) + 1 = 9 + C t q + C t u + C t v + C t x)
    (hlx : ∀ t, A t = x → T ≤ t + 1)
    (hle : ∀ t, C t q ≤ 2 ∧ C t u ≤ 2 ∧ C t v ≤ 2)
    (hbefore : ∀ t, t < tB → C t q ≤ 1 ∧ C t u ≤ 1 ∧ C t v ≤ 1)
    (hqB : ∀ t, tB ≤ t → 2 ≤ C t q)
    (hAa : A a = x) (hatB : a < tB) (ha3 : C a q = 1 ∧ C a u = 1 ∧ C a v = 1)
    (hbbx : A bb = x) (hab : a < bb) (hbb6 : C bb q = 2 ∧ C bb u = 2 ∧ C bb v = 2) :
    ∃ t, A t = x ∧ A (t + 1) = 16 := by
  -- at most one visit before tB
  have hone : C (tB - 1) x ≤ 1 := by
    by_contra hgt
    push Not at hgt
    obtain ⟨f1, hf1b, hf1, hCf1⟩ := rank_occ (show 1 ≤ 1 by norm_num) (show 1 ≤ C (tB - 1) x by omega)
    obtain ⟨s2, hs2b, hs2, hCs2⟩ := rank_occ (show 1 ≤ 2 by norm_num) hgt
    have hf1s2 : f1 ≤ s2 := by
      by_contra h; push Not at h; have := C_mono x h.le; omega
    have bf := hbefore f1 (by omega)
    have bs := hbefore s2 (by omega)
    have e1 := hform f1 hf1
    have e2 := hform s2 hs2
    have F1 := hT (f1 + 1) (hlx _ hf1)
    have F2 := hT (s2 + 1) (hlx _ hs2)
    unfold Forb at F1 F2
    have m1 := C_mono q hf1s2
    have m2 := C_mono u hf1s2
    have m3 := C_mono v hf1s2
    have hs2a : s2 < a := by
      by_contra h; push Not at h
      have := C_mono q h; have := C_mono u h; have := C_mono v h
      omega
    have hsucc : C (a - 1) x + 1 = C a x := by
      have := C_succ (a - 1) x
      rw [show a - 1 + 1 = a by omega, if_pos hAa] at this; omega
    have := C_mono x (show s2 ≤ a - 1 by omega)
    obtain ⟨s3, hs3a, hs3, hCs3⟩ := rank_occ (show 1 ≤ 3 by norm_num) (show 3 ≤ C a x by omega)
    have hs2s3 : s2 ≤ s3 := by
      by_contra h; push Not at h; have := C_mono x h.le; omega
    have bs3 := hbefore s3 (by omega)
    have e3 := hform s3 hs3
    have F3 := hT (s3 + 1) (hlx _ hs3)
    unfold Forb at F3
    have k1 := C_mono q hs2s3
    have k2 := C_mono u hs2s3
    have k3 := C_mono v hs2s3
    have l1 := C_mono q hs3a
    have l2 := C_mono u hs3a
    have l3 := C_mono v hs3a
    omega
  -- the second visit
  have h2bb : 2 ≤ C bb x := C_two hab hAa hbbx
  obtain ⟨s2, hs2b, hs2, hCs2⟩ := rank_occ (show 1 ≤ 2 by norm_num) h2bb
  have hs2q : tB ≤ s2 := by
    by_contra h; push Not at h; have := C_mono x (show s2 ≤ tB - 1 by omega); omega
  have hs2a : a ≤ s2 := by omega
  have c1 := hqB s2 hs2q
  have c2 := C_mono u hs2a
  have c3 := C_mono v hs2a
  have u0 := hle s2
  have e2 := hform s2 hs2
  have F2 := hT (s2 + 1) (hlx _ hs2)
  unfold Forb at F2
  by_cases h16 : A (s2 + 1) = 16
  · exact ⟨s2, hs2, h16⟩
  · have hD5 : C s2 q + C s2 u + C s2 v = 5 := by omega
    have hs2bb : s2 < bb := by
      rcases Nat.lt_or_eq_of_le hs2b with h | h
      · exact h
      · exfalso; rw [h] at hD5; omega
    have hsucc : C (bb - 1) x + 1 = C bb x := by
      have := C_succ (bb - 1) x
      rw [show bb - 1 + 1 = bb by omega, if_pos hbbx] at this; omega
    have := C_mono x (show s2 ≤ bb - 1 by omega)
    obtain ⟨s3, hs3b, hs3, hCs3⟩ := rank_occ (show 1 ≤ 3 by norm_num) (show 3 ≤ C bb x by omega)
    have hs2s3 : s2 ≤ s3 := by
      by_contra h; push Not at h; have := C_mono x h.le; omega
    have k1 := C_mono q hs2s3
    have k2 := C_mono u hs2s3
    have k3 := C_mono v hs2s3
    have w := hle s3
    have e3 := hform s3 hs3
    have F3 := hT (s3 + 1) (hlx _ hs3)
    unfold Forb at F3
    exact ⟨s3, hs3, by omega⟩

set_option maxHeartbeats 4000000 in
omit h5 in
/-- **ANS-027A, Corollary 6, second half, unconditional form: 5 or 16 occurs infinitely often.** -/
theorem five_or_sixteen : {i : ℕ | A i = 5}.Infinite ∨ {i : ℕ | A i = 16}.Infinite := by
  classical
  by_cases h5' : {i : ℕ | A i = 5}.Infinite
  · exact Or.inl h5'
  right
  obtain ⟨P, hP⟩ := primes_le_two h5'
  obtain ⟨T, hT⟩ := cutoff h5'
  obtain ⟨P₂, hP₂⟩ := mu2p h5'
  obtain ⟨P₃, hP₃⟩ := mu_pq h5'
  obtain ⟨p, hpb, hp⟩ := Nat.exists_infinite_primes (P + T + P₂ + P₃ + 5)
  have hp5 : 5 ≤ p := by omega
  obtain ⟨Qp, hQp⟩ := hP₃ p hp (by omega)
  have hB := sB_spec hp5
  have hA := sA_spec (show 3 ≤ p by omega)
  have hA2 := sA_spec (show 3 ≤ p * 2 by omega)
  have hB2 := sB_spec (show 5 ≤ p * 2 by omega)
  obtain ⟨T₂, hT₂⟩ : ∃ T₂, T₂ = sB p + sA p + sB (p * 2) + sA (p * 2) + 2 := ⟨_, rfl⟩
  have hCp2 : ∀ t, T₂ ≤ t → C t p = 2 := by
    intro t ht
    have h1 := hP p hp (by omega) t
    have h2 : 2 ≤ C t p := by
      rcases Nat.lt_or_gt_of_ne (sA_ne_sB hp5) with h | h
      · exact le_trans (C_two h hA.2 hB.2) (C_mono p (by omega))
      · exact le_trans (C_two h hB.2 hA.2) (C_mono p (by omega))
    omega
  have hC2p : ∀ t, T₂ ≤ t → C t (p * 2) = 2 := by
    intro t ht
    have h1 := hP₂ p hp (by omega) t
    have h2 : 2 ≤ C t (p * 2) := by
      rcases Nat.lt_or_gt_of_ne (sA_ne_sB (show 5 ≤ p * 2 by omega)) with h | h
      · exact le_trans (C_two h hA2.2 hB2.2) (C_mono _ (by omega))
      · exact le_trans (C_two h hB2.2 hA2.2) (C_mono _ (by omega))
    omega
  obtain ⟨Qs, hQs⟩ := sep h5' (p * 2) (by omega)
  refine Set.infinite_of_forall_exists_gt fun b => ?_
  obtain ⟨q, hqb, hq⟩ := Nat.exists_infinite_primes (P + T + T₂ + Qs + Qp + P₂ + p + b + 5)
  have hpq : p < q := by omega
  have hq5 : 5 ≤ q := by omega
  have hsep := hQs q (by omega)
  obtain ⟨d1, d2, d3⟩ := D_three hP hT hp hq hp5 hpq (by omega) (by omega)
    (fun t ht => hCp2 t (by omega)) hsep
  have hx : 3 ≤ (p * 2) * q := by nlinarith
  have hqx : q ≤ (p * 2) * q := Nat.le_mul_of_pos_left q (by omega)
  have hqp : q ≤ q * p := Nat.le_mul_of_pos_right q (by omega)
  have hAa : A (sA ((p * 2) * q) + 1) = (p * 2) * q := (sA_spec hx).2
  have hform : ∀ t, A t = (p * 2) * q → A (t + 1) + 1 =
      9 + C t q + C t (q * 2) + C t (q * p) + C t ((p * 2) * q) := by
    intro t ht
    have hl := late ht
    have ht' : A t = q * (p * 2) := by rw [ht]; ring
    have := succ_q2p hp hq (by omega) (by omega) (by omega) (by omega) ht'
    rw [hCp2 t (by omega), hC2p t (by omega), show q * (p * 2) = (p * 2) * q by ring] at this
    omega
  have L2 := LQ (q := q) hT (show 3 ≤ q * 2 by omega)
    (fun t ht => by have := late ht; omega)
    (fun t ht => succ_q2 hq (by omega) (by have := late ht; omega) ht)
  have Lp := LQ (q := q) hT (show 3 ≤ q * p by nlinarith)
    (fun t ht => by have := late ht; omega)
    (fun t ht => by
      have hl := late ht
      have e1 := succ_qp hp hq (by omega) (by omega) (by omega) (by omega) ht
      have e2 := hCp2 t (by omega)
      omega)
  -- orders of the deliveries
  have o1 : sB q < sB (q * 2) := sB_lt hq5 (by omega)
  have o2 : sB (q * 2) < sB (q * p) := sB_lt (by omega) (by nlinarith)
  have o3 : sB (q * p) < sB ((p * 2) * q) := sB_lt (by nlinarith) (by nlinarith)
  have hAq := sA_spec (show 3 ≤ q by omega)
  have hBq := sB_spec hq5
  have hA2q := sA_spec (show 3 ≤ q * 2 by omega)
  have hB2q := sB_spec (show 5 ≤ q * 2 by omega)
  have hAqp := sA_spec (show 3 ≤ q * p by nlinarith)
  have hBqp := sB_spec (show 5 ≤ q * p by nlinarith)
  have hBx := sB_spec (show 5 ≤ (p * 2) * q by omega)
  have lt1 : sA q < sA (q * 2) := sA_lt (by omega) (by omega)
  have lt2 : sA (q * 2) < sA (q * p) := sA_lt (by omega) (by nlinarith)
  have lt3 : sA (q * p) < sA ((p * 2) * q) := sA_lt (by nlinarith) (by nlinarith)
  have two_at : ∀ (v i j : ℕ), A (i + 1) = v → A (j + 1) = v → i + 1 ≠ j + 1 → i < sB ((p * 2) * q) →
      j < sB ((p * 2) * q) → 2 ≤ C (sB ((p * 2) * q) + 1) v := by
    intro v i j hi hj hne hix hjx
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · exact le_trans (C_two h hi hj) (C_mono v (by omega))
    · exact le_trans (C_two h hj hi) (C_mono v (by omega))
  have b1 := two_at q _ _ hAq.2 hBq.2 (sA_ne_sB hq5) (by omega) (by omega)
  have b2 := two_at (q * 2) _ _ hA2q.2 hB2q.2 (sA_ne_sB (by omega)) (by omega) (by omega)
  have b3 := two_at (q * p) _ _ hAqp.2 hBqp.2 (sA_ne_sB (by nlinarith)) (by omega) (by omega)
  have hle : ∀ t, C t q ≤ 2 ∧ C t (q * 2) ≤ 2 ∧ C t (q * p) ≤ 2 :=
    fun t => ⟨hP q hq (by omega) t, hP₂ q hq (by omega) t, hQp q hq (by omega) t⟩
  have hqB : ∀ t, sB q + 1 ≤ t → 2 ≤ C t q := by
    intro t ht
    rcases Nat.lt_or_gt_of_ne (sA_ne_sB hq5) with h | h
    · exact le_trans (C_two h hAq.2 hBq.2) (C_mono q (by omega))
    · omega
  have hbefore : ∀ t, t < sB q + 1 → C t q ≤ 1 ∧ C t (q * 2) ≤ 1 ∧ C t (q * p) ≤ 1 := by
    intro t ht
    have h1 := C_le_one_before hP hq (by omega) hq5 ht
    refine ⟨h1, ?_, ?_⟩
    · by_contra h; have := L2.2 t (by omega); omega
    · by_contra h; have := Lp.2 t (by omega); omega
  have hb6 : C (sB ((p * 2) * q) + 1) q = 2 ∧ C (sB ((p * 2) * q) + 1) (q * 2) = 2 ∧
      C (sB ((p * 2) * q) + 1) (q * p) = 2 := by
    have := hle (sB ((p * 2) * q) + 1)
    omega
  obtain ⟨t, ht, h16⟩ := sixteen_core hT hform (fun t ht => by have := late ht; omega) hle hbefore hqB
    hAa (by omega) ⟨d1, d2, d3⟩ hBx.2 (by omega) hb6
  exact ⟨t + 1, h16, by have := late ht; omega⟩

end W2c

end FactorCounting.Adjoin

#print axioms FactorCounting.Adjoin.lemma3
#print axioms FactorCounting.Adjoin.sep
#print axioms FactorCounting.Adjoin.mu2p
#print axioms FactorCounting.Adjoin.five_or_twelve
#print axioms FactorCounting.Adjoin.mu_pq
#print axioms FactorCounting.Adjoin.mu_pq_ne3
#print axioms FactorCounting.Adjoin.five_or_sixteen

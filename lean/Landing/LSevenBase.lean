import Landing.LAdjoin
import Landing.LSevenHist

/-!
# Emitters and the visits of `2q` in A384336

For the official sequence `OMA.S_oeis_a384336.a` (0-based).

* `Emits v`: `v` outputs every large integer. `emits_of`: a recurring `v ≥ 3` whose proper divisors `≥ 3` are
  finite does (`emitter_general`).
* `last_delivery`: for a finite set `E` of such values and a large prime `q`, some `e ∈ E` outputs `2q` at a time
  when `q` and `2q` have occurred at least `|E|` times (the output at the visits of `e` is strictly increasing, so
  `e` outputs `q` before `2q`).
* If 7 is finite, a large prime has at most four visits, so `|E| ≤ 4` (`card_le_four`).
* `hist_of`: the visits of `2q` form a history (`Hist` of `LSevenHist`); the output is `4 + C(q) + C(2q)` (`succ_q2`).
* `setup`: what the final proof uses.
-/

namespace FactorCounting.Seven

open Finset FactorCounting.Adjoin FactorCounting.Lag

local notation3 "A" => OMA.S_oeis_a384336.a

/-- `v` outputs every large integer. -/
def Emits (v : ℕ) : Prop := ∃ M, ∀ x, M ≤ x → ∃ i, A i = v ∧ A (i + 1) = x

theorem emits_of {v : ℕ} (hv3 : 3 ≤ v) (hrec : {i : ℕ | A i = v}.Infinite)
    (hmin : ∀ d, d ∣ v → 3 ≤ d → d ≠ v → {i : ℕ | A i = d}.Finite) : Emits v :=
  emitter_general hv3 hrec hmin

theorem emits_prime {v : ℕ} (hv : v.Prime) (hv3 : 3 ≤ v) (hrec : {i : ℕ | A i = v}.Infinite) : Emits v :=
  emits_of hv3 hrec fun d hd h3 hne => by
    rcases (Nat.dvd_prime hv).mp hd with rfl | rfl
    · omega
    · exact absurd rfl hne

theorem emits_three : Emits 3 := emits_prime (by norm_num) le_rfl a384336_three_four_infinite.1

theorem emits_four : Emits 4 := emits_of (by norm_num) a384336_three_four_infinite.2 fun d hd h3 hne => by
  have := Nat.le_of_dvd (by norm_num) hd
  interval_cases d <;> omega

/-- The outputs at the visits of a value are strictly increasing. -/
theorem out_lt {i j : ℕ} (hi : 1 ≤ i) (hij : i < j) (h : A i = A j) : A (i + 1) < A (j + 1) := by
  have h' : id (c id i) = id (c id j) := by
    change c id i = c id j
    rw [← a_eq_c_at, ← a_eq_c_at]; exact h
  have := class_succ_lt hi hij h'
  rwa [← a_eq_c_at, ← a_eq_c_at] at this

theorem card_le_C {n x : ℕ} (S : Finset ℕ) (hS : ∀ t ∈ S, t ≤ n ∧ A t = x) : S.card ≤ C n x := by
  unfold C
  refine card_le_card fun t ht => ?_
  simp only [mem_filter, mem_range]
  exact ⟨by have := (hS t ht).1; omega, (hS t ht).2⟩

theorem C_lt {x d d' : ℕ} (h : d < d') (h' : A d' = x) : C d x < C d' x := by
  obtain ⟨n, rfl⟩ : ∃ n, d' = n + 1 := ⟨d' - 1, by omega⟩
  have h1 := C_succ n x
  rw [if_pos h'] at h1
  have := C_mono x (show d ≤ n by omega)
  omega

/-- The last delivery of `2q` by the members of `E`. -/
theorem last_delivery (E : Finset ℕ) (hE : E.Nonempty) (h : ∀ v ∈ E, Emits v) :
    ∃ Q, ∀ q, Q ≤ q → ∃ e ∈ E, ∃ t, A t = e ∧ A (t + 1) = q * 2 ∧ E.card ≤ C (t + 1) q ∧
      E.card ≤ C (t + 1) (q * 2) := by
  classical
  choose! M hM using h
  refine ⟨E.sup M + 5, fun q hq => ?_⟩
  have hMq : ∀ v ∈ E, M v ≤ q := fun v hv => (le_sup (f := M) hv).trans (by omega)
  have h1 : ∀ v ∈ E, ∃ i, A i = v ∧ A (i + 1) = q := fun v hv => hM v hv q (hMq v hv)
  have h2 : ∀ v ∈ E, ∃ i, A i = v ∧ A (i + 1) = q * 2 := fun v hv =>
    hM v hv (q * 2) ((hMq v hv).trans (by omega))
  choose! r hr using h1
  choose! s hs using h2
  have hrs : ∀ v ∈ E, r v < s v := fun v hv => by
    have a := hr v hv
    have b := hs v hv
    have hb := A_le (s v + 1)
    by_contra hle
    rcases Nat.eq_or_lt_of_le (not_lt.mp hle) with e | hlt
    · have := a.2; rw [← e, b.2] at this; omega
    · have := out_lt (by omega) hlt (b.1.trans a.1.symm)
      omega
  obtain ⟨e, he, hmax⟩ := E.exists_max_image s hE
  refine ⟨e, he, s e, (hs e he).1, (hs e he).2, ?_, ?_⟩
  · rw [← card_image_of_injOn (s := E) (f := fun v => r v + 1) (fun v hv w hw hvw => by
      have hvw : r v = r w := by simpa using hvw
      rw [← (hr v hv).1, ← (hr w hw).1, hvw])]
    refine card_le_C _ fun t ht => ?_
    obtain ⟨v, hv, rfl⟩ := mem_image.mp ht
    exact ⟨by have := hrs v hv; have := hmax v hv; omega, (hr v hv).2⟩
  · rw [← card_image_of_injOn (s := E) (f := fun v => s v + 1) (fun v hv w hw hvw => by
      have hvw : s v = s w := by simpa using hvw
      rw [← (hs v hv).1, ← (hs w hw).1, hvw])]
    refine card_le_C _ fun t ht => ?_
    obtain ⟨v, hv, rfl⟩ := mem_image.mp ht
    exact ⟨by have := hmax v hv; omega, (hs v hv).2⟩

section fin7

variable (h7 : {i : ℕ | A i = 7}.Finite)
include h7

/-- Large primes have at most four visits (a fifth visit outputs 7). -/
theorem primes_le_four : ∃ P, ∀ p, p.Prime → P ≤ p → ∀ n, C n p ≤ 4 := by
  have hfin : {p : ℕ | p.Prime ∧ 2 < p ∧ ∃ n, 4 < ((List.range n).map A).count p}.Finite := by
    by_contra hinf
    exact OMA.R_oeis_a384336_R1.ranked_successor 4 hinf h7
  obtain ⟨P, hP⟩ := hfin.bddAbove
  refine ⟨P + 3, fun p hp hpP n => ?_⟩
  by_contra hn
  push Not at hn
  have : p ∈ {p : ℕ | p.Prime ∧ 2 < p ∧ ∃ n, 4 < ((List.range n).map A).count p} :=
    ⟨hp, by omega, n + 1, by rw [← C_eq_cnt]; omega⟩
  have := hP this
  omega

theorem card_le_four (E : Finset ℕ) (h : ∀ v ∈ E, Emits v) : E.card ≤ 4 := by
  rcases E.eq_empty_or_nonempty with rfl | hE
  · simp
  obtain ⟨Q, hQ⟩ := last_delivery E hE h
  obtain ⟨P, hP⟩ := primes_le_four h7
  obtain ⟨q, hqb, hq⟩ := Nat.exists_infinite_primes (P + Q)
  obtain ⟨-, -, t, -, -, h1, -⟩ := hQ q (by omega)
  exact h1.trans (hP q hq (by omega) _)

end fin7

/-- The visits of `2q` up to the time `N`, as a history: `c j` is the count of `q` at the `j`-th visit. The output
at the `j`-th visit is an output `4 + c j + j` of the sequence after the time `T`, so it avoids every value in `B`. -/
theorem hist_of {T q : ℕ} {B : Set ℕ} (hT : ∀ t, T ≤ t → A t ∉ B) (hq : q.Prime) (hqT : T + 5 ≤ q) (N : ℕ) :
    ∃ c : ℕ → ℕ, (∀ i j, 1 ≤ i → i ≤ j → j ≤ C N (q * 2) → c i ≤ c j) ∧
      (∀ j, 1 ≤ j → j ≤ C N (q * 2) → 4 + c j + j ∉ B) ∧
      (∀ j, 1 ≤ j → j ≤ C N (q * 2) → ∃ t, c j = C t q) ∧
      ∀ t ≤ N, A t = q * 2 → c (C t (q * 2)) = C t q := by
  classical
  have ex : ∀ j, 1 ≤ j ∧ j ≤ C N (q * 2) → ∃ s, s ≤ N ∧ A s = q * 2 ∧ C s (q * 2) = j :=
    fun j hj => rank_occ hj.1 hj.2
  choose! s hs using ex
  refine ⟨fun j => C (s j) q, fun i j h1 hij hj => ?_, fun j h1 hj => ?_, fun j _ _ => ⟨s j, rfl⟩,
    fun t htN ht => ?_⟩
  · have a := hs i ⟨h1, by omega⟩
    have b := hs j ⟨by omega, hj⟩
    refine C_mono q ?_
    by_contra hlt
    have := C_lt (not_le.mp hlt) a.2.1
    omega
  · have a := hs j ⟨h1, hj⟩
    have hl := A_le (s j)
    have := succ_q2 hq (by omega) (by omega) a.2.1
    rw [a.2.2] at this
    rw [← this]
    exact hT _ (by omega)
  · have a := hs (C t (q * 2)) ⟨C_pos ht, C_mono _ htN⟩
    have e : s (C t (q * 2)) = t := by
      rcases lt_trichotomy (s (C t (q * 2))) t with h | h | h
      · have := C_lt h ht; omega
      · exact h
      · have := C_lt h a.2.1; omega
    change C (s (C t (q * 2))) q = C t q
    rw [e]

theorem cutoff_of {B : Finset ℕ} (h : ∀ v ∈ B, {i : ℕ | A i = v}.Finite) :
    ∃ T, ∀ t, T ≤ t → A t ∉ (B : Set ℕ) := by
  have hfin : (⋃ v ∈ B, {i : ℕ | A i = v}).Finite := Set.Finite.biUnion B.finite_toSet h
  obtain ⟨T, hT⟩ := hfin.bddAbove
  refine ⟨T + 1, fun t ht hB => ?_⟩
  have := hT (a := t) (by simp only [Set.mem_iUnion]; exact ⟨A t, hB, rfl⟩)
  omega

/-- All that is used about a large prime `q`: a history `c` of length `J`, whose outputs avoid `B`, and two
deliveries: one at a visit `j` with `j, c j ≥ |E|`, one at another visit with `j', c j' ≥ |E| - 1`. -/
theorem setup (h7 : {i : ℕ | A i = 7}.Finite) (h10 : {i : ℕ | A i = 10}.Finite)
    (h12 : {i : ℕ | A i = 12}.Finite) (E B : Finset ℕ) (hE : 2 ≤ E.card) (h : ∀ v ∈ E, Emits v)
    (hB : ∀ v ∈ B, {i : ℕ | A i = v}.Finite) :
    ∃ J c, Hist J c ∧ (∀ j, 1 ≤ j → j ≤ J → 4 + c j + j ∉ B) ∧
      ∃ j j', j ≠ j' ∧ j ≤ J ∧ j' ≤ J ∧ E.card ≤ j ∧ E.card ≤ c j ∧ E.card - 1 ≤ j' ∧ E.card - 1 ≤ c j' := by
  classical
  obtain ⟨P, hP⟩ := primes_le_four h7
  obtain ⟨T, hT⟩ := cutoff_of (B := B ∪ {7, 10, 12}) (fun v hv => by
    simp only [mem_union, mem_insert, mem_singleton] at hv
    rcases hv with hv | rfl | rfl | rfl
    · exact hB v hv
    · exact h7
    · exact h10
    · exact h12)
  obtain ⟨Q, hQ⟩ := last_delivery E (card_pos.mp (by omega)) h
  have hQ' : ∃ Q', ∀ e ∈ E, ∀ q, Q' ≤ q → ∃ e' ∈ E.erase e, ∃ t, A t = e' ∧ A (t + 1) = q * 2 ∧
      E.card - 1 ≤ C (t + 1) q ∧ E.card - 1 ≤ C (t + 1) (q * 2) := by
    have : ∀ e ∈ E, ∃ Q', ∀ q, Q' ≤ q → ∃ e' ∈ E.erase e, ∃ t, A t = e' ∧ A (t + 1) = q * 2 ∧
        E.card - 1 ≤ C (t + 1) q ∧ E.card - 1 ≤ C (t + 1) (q * 2) := fun e he => by
      have hc := card_erase_of_mem he
      have := last_delivery (E.erase e) (card_pos.mp (by omega)) fun v hv => h v (mem_of_mem_erase hv)
      rwa [hc] at this
    choose! f hf using this
    exact ⟨E.sup f, fun e he q hq => hf e he q ((le_sup (f := f) he).trans hq)⟩
  obtain ⟨Q', hQ'⟩ := hQ'
  obtain ⟨q, hqb, hq⟩ := Nat.exists_infinite_primes (P + T + Q + Q' + 5)
  obtain ⟨e, he, t, h1, h2, h3, h4⟩ := hQ q (by omega)
  obtain ⟨e', he', t', h1', h2', h3', h4'⟩ := hQ' e he q (by omega)
  have hne : t ≠ t' := by
    rintro rfl
    exact ne_of_mem_erase he' (h1'.symm.trans h1)
  obtain ⟨c, m, a, b, d⟩ := hist_of hT hq (by omega) (t + t' + 1)
  have key : ∀ j, 1 ≤ j → j ≤ C (t + t' + 1) (q * 2) → 4 + c j + j ∉ B ∧ 4 + c j + j ≠ 7 ∧
      4 + c j + j ≠ 10 ∧ 4 + c j + j ≠ 12 := fun j hj hJ => by
    have := a j hj hJ
    simp only [coe_union, coe_insert, coe_singleton, Set.mem_union, Set.mem_insert_iff,
      Set.mem_singleton_iff, mem_coe, not_or] at this
    exact ⟨this.1, this.2.1, this.2.2.1, this.2.2.2⟩
  refine ⟨C (t + t' + 1) (q * 2), c, ⟨m, fun j hj hJ => ?_, fun j hj hJ => (key j hj hJ).2.1,
    fun j hj hJ => (key j hj hJ).2.2.1, fun j hj hJ => (key j hj hJ).2.2.2⟩,
    fun j hj hJ => (key j hj hJ).1, C (t + 1) (q * 2), C (t' + 1) (q * 2), ?_,
    C_mono _ (by omega), C_mono _ (by omega), h4, ?_, h4', ?_⟩
  · obtain ⟨u, hu⟩ := b j hj hJ
    rw [hu]; exact hP q hq (by omega) u
  · intro heq
    rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · have := C_lt (show t + 1 < t' + 1 by omega) h2'; omega
    · have := C_lt (show t' + 1 < t + 1 by omega) h2; omega
  · rw [d (t + 1) (by omega) h2]; exact h3
  · rw [d (t' + 1) (by omega) h2']; exact h3'

end FactorCounting.Seven

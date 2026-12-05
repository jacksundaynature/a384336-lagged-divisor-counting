import Landing.LCapacity

/-!
# A384336: infinitely many values occur infinitely often

Theorem 7 of reviews/ANS-005 (an independent AI model's result), formalized with a simplification: the products
used are `p ^ m * q` for one fixed prime `p` and varying primes `q`, so only the divisors `p ^ i` and `p ^ i * q`
occur.

Proof (by contradiction). Suppose only values `≤ R₀` recur.
1. Only finitely many odd primes occur more than `R₀` times (else `R₀ + 3` recurs, by R1's `ranked_successor`).
   Let `R₁` be beyond them.
2. Fix a prime `p > R₁`. For each `j` the values `p ^ j * q` (`q` prime, `q > R₁`, `q ≠ p`) have uniformly bounded
   multiplicity (`family_bound`). The proof is by induction on `j`, with the capacity lemma.
3. At the first occurrence of `p ^ m * q` the successor lies in `[m, U]`, with `U` independent of `q`. By pigeonhole
   some value `≥ m` recurs. With `m = R₀ + 1` this is a contradiction.
-/

namespace FactorCounting.Lag

open OMA.R_oeis_a384336_R1

local notation3 "A" => OMA.S_oeis_a384336.a

theorem dvd_ppq {p q j d : ℕ} (hp : p.Prime) (hq : q.Prime) (hd : d ∣ p ^ j * q) :
    ∃ i ≤ j, d = p ^ i ∨ d = p ^ i * q := by
  obtain ⟨d₁, d₂, h₁, h₂, rfl⟩ := dvd_mul.mp hd
  obtain ⟨i, hi, rfl⟩ := (Nat.dvd_prime_pow hp).mp h₁
  rcases (Nat.dvd_prime hq).mp h₂ with rfl | rfl
  · exact ⟨i, hi, Or.inl (mul_one _)⟩
  · exact ⟨i, hi, Or.inr rfl⟩

theorem succ_eq_card {t : ℕ} (ht : 1 ≤ t) :
    A (t + 1) = ((Finset.range t).filter (fun i => A i ∣ A t)).card := by
  rw [successor_eq t ht, ← List.countP_eq_length_filter, List.countP_map,
    show ((fun v => decide (v ∣ A t)) ∘ A) = (fun j => decide (A j ∣ A t)) from rfl,
    countP_range_eq (fun i => A i ∣ A t) t]

theorem A_le (i : ℕ) : A i ≤ i + 1 := by rw [a_eq_c_at]; exact c_le i

/-- Proper divisors `≥ 3` of `p ^ j * q` are `p ^ i` (`1 ≤ i ≤ j`) or `p ^ i * q` (`i < j`). -/
theorem pi_bound {p q j : ℕ} (hp : p.Prime) (hq : q.Prime) (N : ℕ) :
    ((Finset.range (N + 1)).filter (fun t => 3 ≤ A t ∧ A t ∣ p ^ j * q ∧ A t ≠ p ^ j * q)).card ≤
      ∑ i ∈ Finset.Icc 1 j, occ (N + 1) (p ^ i) + ∑ i ∈ Finset.range j, occ (N + 1) (p ^ i * q) := by
  classical
  have hsub : (Finset.range (N + 1)).filter (fun t => 3 ≤ A t ∧ A t ∣ p ^ j * q ∧ A t ≠ p ^ j * q) ⊆
      (Finset.Icc 1 j).biUnion (fun i => (Finset.range (N + 1)).filter (fun t => A t = p ^ i)) ∪
      (Finset.range j).biUnion (fun i => (Finset.range (N + 1)).filter (fun t => A t = p ^ i * q)) := by
    intro t ht
    simp only [Finset.mem_filter] at ht
    obtain ⟨htr, h3, hd, hne⟩ := ht
    obtain ⟨i, hij, hi | hi⟩ := dvd_ppq hp hq hd
    · apply Finset.mem_union_left
      simp only [Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_filter]
      refine ⟨i, ⟨?_, hij⟩, htr, hi⟩
      by_contra h0
      have : i = 0 := by omega
      subst this; rw [pow_zero] at hi; omega
    · apply Finset.mem_union_right
      simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
      refine ⟨i, ?_, Finset.mem_range.mp htr, hi⟩
      by_contra hji
      have : i = j := by omega
      subst this; exact hne hi
  refine (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (add_le_add ?_ ?_))
  · exact Finset.card_biUnion_le
  · exact Finset.card_biUnion_le

/-- Arithmetic of the capacity bound: `c (L - B) ≤ r L` with `L = (r+1) B + 1` forces `c ≤ r`. -/
theorem capacity_arith {c r B : ℕ} (h : c * ((r + 1) * B + 1 - B) ≤ r * ((r + 1) * B + 1)) : c ≤ r := by
  have e : (r + 1) * B + 1 - B = r * B + 1 := by
    have : (r + 1) * B + 1 = r * B + 1 + B := by ring
    omega
  rw [e] at h
  by_contra hc
  push Not at hc
  have h2 : (r + 1) * (r * B + 1) ≤ c * (r * B + 1) := Nat.mul_le_mul_right _ hc
  have h3 : r * ((r + 1) * B + 1) < (r + 1) * (r * B + 1) := by nlinarith
  omega

section Contra

variable {R₀ R₁ p : ℕ} (hR : ∀ v, R₀ < v → {i : ℕ | A i = v}.Finite)
  (hR₁ : ∀ q, q.Prime → R₁ < q → ∀ n, occ n q ≤ R₀) (hR01 : R₀ + 5 ≤ R₁)
  (hp : p.Prime) (hpR : R₁ < p)
include hR hR₁ hR01 hp hpR

/-- Uniform bound for the family `p ^ j * q`. -/
theorem family_bound (j : ℕ) :
    ∃ M, ∀ q, q.Prime → R₁ < q → q ≠ p → ∀ n, occ n (p ^ j * q) ≤ M := by
  classical
  induction j using Nat.strong_induction_on with
  | _ j ih =>
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · exact ⟨R₀, fun q hq hqR _ n => by simpa using hR₁ q hq hqR n⟩
  -- bounds for the smaller levels and for the powers of p
  have ih' : ∀ i, ∃ M, i < j → ∀ q, q.Prime → R₁ < q → q ≠ p → ∀ n, occ n (p ^ i * q) ≤ M := by
    intro i
    by_cases hi : i < j
    · obtain ⟨M, hM⟩ := ih i hi; exact ⟨M, fun _ => hM⟩
    · exact ⟨0, fun h => absurd h hi⟩
  choose Mf hMf using ih'
  have hpow : ∀ i, ∃ M, 1 ≤ i → ∀ n, occ n (p ^ i) ≤ M := by
    intro i
    by_cases hi : 1 ≤ i
    · have hbig : R₀ < p ^ i := lt_of_lt_of_le (by omega) (Nat.le_self_pow (by omega) p)
      obtain ⟨M, hM⟩ := bounded_of_finite (hR _ hbig)
      exact ⟨M, fun _ => hM⟩
    · exact ⟨0, fun h => absurd h hi⟩
  choose Mp hMp using hpow
  set B := ∑ i ∈ Finset.Icc 1 j, Mp i + ∑ i ∈ Finset.range j, Mf i with hB
  have hPi : ∀ q, q.Prime → R₁ < q → q ≠ p → ∀ N,
      ((Finset.range (N + 1)).filter (fun t => 3 ≤ A t ∧ A t ∣ p ^ j * q ∧ A t ≠ p ^ j * q)).card ≤ B := by
    intro q hq hqR hqp N
    refine (pi_bound hp hq N).trans (add_le_add (Finset.sum_le_sum fun i hi => ?_)
      (Finset.sum_le_sum fun i hi => ?_))
    · exact hMp i (Finset.mem_Icc.mp hi).1 (N + 1)
    · exact hMf i (Finset.mem_range.mp hi) q hq hqR hqp (N + 1)
  -- the probe primes
  set L := (R₀ + 1) * B + 1 with hL
  have hprimes : {q : ℕ | q.Prime ∧ R₁ < q}.Infinite := by
    refine Set.infinite_of_forall_exists_gt fun b => ?_
    obtain ⟨q, hqb, hq⟩ := Nat.exists_infinite_primes (b + R₁ + 1)
    exact ⟨q, ⟨hq, by omega⟩, by omega⟩
  obtain ⟨Q, hQs, hQcard⟩ := hprimes.exists_subset_card_eq L
  set P := Q.sup id with hP
  have hQ5 : ∀ q ∈ Q, 5 ≤ q := fun q hq => by have := (hQs hq).2; omega
  have hQP : ∀ q ∈ Q, q ≤ P := fun q hq => Finset.le_sup (f := id) hq
  have hQr : ∀ q ∈ Q, ∀ n, occ n q ≤ R₀ := fun q hq => hR₁ q (hQs hq).1 (hQs hq).2
  -- the exceptional q
  set Hs := {q : ℕ | q.Prime ∧ R₁ < q ∧ q ≠ p ∧ ∃ n, P < occ n (p ^ j * q)} with hHs
  have hp2 : 2 ≤ p := hp.two_le
  have hpj : 1 ≤ p ^ j := Nat.one_le_pow _ _ (by omega)
  have hsmall : ∀ Hq : Finset ℕ, ↑Hq ⊆ Hs → Hq.card ≤ R₀ := by
    intro Hq hHq
    have hinj : Set.InjOn (fun q => p ^ j * q) Hq := fun a _ b _ hab =>
      Nat.eq_of_mul_eq_mul_left (by omega) hab
    have hcap := capacity (B := B) (r := R₀) (P := P) Q hQ5 hQP hQr (Hq.image (fun q => p ^ j * q))
      (by
        intro x hx
        obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hx
        have := (hHq hq).2.1
        nlinarith)
      (by
        intro x hx N
        obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hx
        obtain ⟨hq1, hq2, hq3, -⟩ := hHq hq
        exact hPi q hq1 hq2 hq3 N)
      (by
        intro x hx
        obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hx
        exact (hHq hq).2.2.2)
    rw [Finset.card_image_of_injOn hinj, hQcard] at hcap
    exact capacity_arith hcap
  have hfin : Hs.Finite := by
    by_contra hinf
    obtain ⟨Hq, hHq, hcard⟩ := Set.Infinite.exists_subset_card_eq hinf (R₀ + 1)
    have := hsmall Hq hHq
    omega
  have hexc : ∀ q ∈ hfin.toFinset, ∃ M, ∀ n, occ n (p ^ j * q) ≤ M := by
    intro q hq
    rw [Set.Finite.mem_toFinset] at hq
    have : R₀ < p ^ j * q := by
      have := hq.2.1
      nlinarith
    exact bounded_of_finite (hR _ this)
  choose! Mx hMx using hexc
  refine ⟨max P (hfin.toFinset.sup Mx), fun q hq hqR hqp n => ?_⟩
  by_cases hqH : q ∈ Hs
  · have hq' : q ∈ hfin.toFinset := (Set.Finite.mem_toFinset hfin).mpr hqH
    exact (hMx q hq' n).trans ((Finset.le_sup (f := Mx) hq').trans (le_max_right _ _))
  · have : occ n (p ^ j * q) ≤ P := by
      by_contra hlt
      push Not at hlt
      exact hqH ⟨hq, hqR, hqp, n, hlt⟩
    exact this.trans (le_max_left _ _)

/-- Successors of first occurrences of `p ^ m * q` give a recurring value `≥ m`. -/
theorem recurring_ge (m : ℕ) : ∃ v, m ≤ v ∧ {i : ℕ | A i = v}.Infinite := by
  classical
  have hp2 : 2 ≤ p := hp.two_le
  -- bounds
  have hlev : ∀ i, ∃ M, ∀ q, q.Prime → R₁ < q → q ≠ p → ∀ n, occ n (p ^ i * q) ≤ M :=
    fun i => family_bound hR hR₁ hR01 hp hpR i
  choose Mf hMf using hlev
  have hpow : ∀ i, ∃ M, 1 ≤ i → ∀ n, occ n (p ^ i) ≤ M := by
    intro i
    by_cases hi : 1 ≤ i
    · have hbig : R₀ < p ^ i := lt_of_lt_of_le (by omega) (Nat.le_self_pow (by omega) p)
      obtain ⟨M, hM⟩ := bounded_of_finite (hR _ hbig)
      exact ⟨M, fun _ => hM⟩
    · exact ⟨0, fun h => absurd h hi⟩
  choose Mp hMp using hpow
  set U := 3 + ∑ i ∈ Finset.Icc 1 m, Mp i + ∑ i ∈ Finset.range m, Mf i with hU
  -- first positions of the powers p ^ i
  have hpos : ∀ i, ∃ s, A s = p ^ i ∨ i = 0 := by
    intro i
    rcases Nat.eq_zero_or_pos i with h | h
    · exact ⟨0, Or.inr h⟩
    · have h3 : 3 ≤ p ^ i := le_trans (by omega) (Nat.le_self_pow (by omega) p)
      obtain ⟨s, hs⟩ := a384336_ge_three h3
      exact ⟨s, Or.inl hs⟩
  choose pos hposA using hpos
  set T := (Finset.Icc 1 m).sup pos with hT
  have hW : {k : ℕ | m ≤ A k ∧ A k ≤ U}.Infinite := by
    refine Set.infinite_of_forall_exists_gt fun b => ?_
    obtain ⟨q, hqb, hq⟩ := Nat.exists_infinite_primes (b + T + R₁ + p + 3)
    have hqp : q ≠ p := by omega
    have hx3 : 3 ≤ p ^ m * q := le_trans (by omega) (Nat.le_mul_of_pos_left q (pow_pos (by omega : 0 < p) m))
    have hex : ∃ i, A i = p ^ m * q := a384336_ge_three hx3
    set t := Nat.find hex
    have ht : A t = p ^ m * q := Nat.find_spec hex
    have hfirst : ∀ s < t, A s ≠ p ^ m * q := fun s hs => Nat.find_min hex hs
    have hqx : q ≤ p ^ m * q := Nat.le_mul_of_pos_left q (pow_pos (by omega : 0 < p) m)
    have htq : q ≤ t + 1 := hqx.trans (ht ▸ A_le t)
    have ht1 : 1 ≤ t := by omega
    have hsucc := succ_eq_card ht1
    rw [ht] at hsucc
    refine ⟨t + 1, ⟨?_, ?_⟩, by omega⟩
    · -- lower bound: the powers p ^ i, 1 ≤ i ≤ m, occur before t
      rw [hsucc]
      have hmaps : ∀ i ∈ Finset.Icc 1 m, pos i ∈ (Finset.range t).filter (fun s => A s ∣ p ^ m * q) := by
        intro i hi
        have hi' := Finset.mem_Icc.mp hi
        have hA : A (pos i) = p ^ i := (hposA i).resolve_right (by omega)
        have hle : pos i ≤ T := Finset.le_sup (f := pos) hi
        simp only [Finset.mem_filter, Finset.mem_range]
        refine ⟨by omega, ?_⟩
        rw [hA]
        exact Dvd.dvd.mul_right (pow_dvd_pow p hi'.2) q
      have hinj : Set.InjOn pos (Finset.Icc 1 m : Set ℕ) := by
        intro i hi j hj hij
        have hi' := Finset.mem_Icc.mp hi
        have hj' := Finset.mem_Icc.mp hj
        have e1 : A (pos i) = p ^ i := (hposA i).resolve_right (by omega)
        have e2 : A (pos j) = p ^ j := (hposA j).resolve_right (by omega)
        rw [hij, e2] at e1
        exact (Nat.pow_right_injective hp2 e1).symm
      have := Finset.card_le_card_of_injOn pos hmaps hinj
      simpa using this
    · -- upper bound: the divisors of p ^ m * q before t
      rw [hsucc]
      have hsub : (Finset.range t).filter (fun s => A s ∣ p ^ m * q) ⊆
          (Finset.range t).filter (fun s => A s = 1) ∪
          ((Finset.Icc 1 m).biUnion (fun i => (Finset.range t).filter (fun s => A s = p ^ i)) ∪
          (Finset.range m).biUnion (fun i => (Finset.range t).filter (fun s => A s = p ^ i * q))) := by
        intro s hs
        simp only [Finset.mem_filter, Finset.mem_range] at hs
        obtain ⟨hst, hd⟩ := hs
        obtain ⟨i, him, hi | hi⟩ := dvd_ppq hp hq hd
        · rcases Nat.eq_zero_or_pos i with h0 | h0
          · subst h0
            apply Finset.mem_union_left
            simp only [Finset.mem_filter, Finset.mem_range]
            exact ⟨hst, by rw [hi, pow_zero]⟩
          · apply Finset.mem_union_right; apply Finset.mem_union_left
            simp only [Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_filter, Finset.mem_range]
            exact ⟨i, ⟨h0, him⟩, hst, hi⟩
        · apply Finset.mem_union_right; apply Finset.mem_union_right
          simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
          refine ⟨i, ?_, hst, hi⟩
          by_contra hmi
          have : i = m := by omega
          subst this
          exact hfirst s hst hi
      have h1 : ((Finset.range t).filter (fun s => A s = 1)).card ≤ 3 := by
        have := ones_count (t - 4)
        rw [Nat.sub_add_cancel (show 4 ≤ t by omega), cnt_eq_card] at this
        omega
      have h2 : ((Finset.Icc 1 m).biUnion (fun i => (Finset.range t).filter (fun s => A s = p ^ i))).card ≤
          ∑ i ∈ Finset.Icc 1 m, Mp i :=
        Finset.card_biUnion_le.trans (Finset.sum_le_sum fun i hi => hMp i (Finset.mem_Icc.mp hi).1 t)
      have h3 : ((Finset.range m).biUnion (fun i => (Finset.range t).filter (fun s => A s = p ^ i * q))).card ≤
          ∑ i ∈ Finset.range m, Mf i :=
        Finset.card_biUnion_le.trans (Finset.sum_le_sum fun i _ => hMf i q hq (by omega) hqp t)
      have := Finset.card_le_card hsub
      have := Finset.card_union_le ((Finset.range t).filter (fun s => A s = 1))
        ((Finset.Icc 1 m).biUnion (fun i => (Finset.range t).filter (fun s => A s = p ^ i)) ∪
          (Finset.range m).biUnion (fun i => (Finset.range t).filter (fun s => A s = p ^ i * q)))
      have := Finset.card_union_le
        ((Finset.Icc 1 m).biUnion (fun i => (Finset.range t).filter (fun s => A s = p ^ i)))
        ((Finset.range m).biUnion (fun i => (Finset.range t).filter (fun s => A s = p ^ i * q)))
      omega
  -- pigeonhole
  by_contra hno
  push Not at hno
  apply hW
  have hfin : (⋃ v ∈ Finset.Icc m U, {i : ℕ | A i = v}).Finite :=
    Set.Finite.biUnion (Finset.finite_toSet _) fun v hv => by
      have hv' := Finset.mem_Icc.mp hv
      exact hno v hv'.1
  apply hfin.subset
  intro k hk
  simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Finset.mem_Icc, exists_prop]
  exact ⟨A k, ⟨hk.1, hk.2⟩, rfl⟩

end Contra

/-- **Theorem 7 of ANS-005**: infinitely many values occur infinitely often in A384336. -/
theorem infinitely_many_recurring : {v : ℕ | {i : ℕ | A i = v}.Infinite}.Infinite := by
  classical
  intro hfin
  obtain ⟨R₀, hR₀⟩ := hfin.bddAbove
  have hR : ∀ v, R₀ < v → {i : ℕ | A i = v}.Finite := by
    intro v hv
    by_contra hinf
    have := hR₀ hinf
    omega
  -- only finitely many odd primes occur more than R₀ times
  have hX : {p : ℕ | p.Prime ∧ 2 < p ∧ ∃ n, R₀ < ((List.range n).map A).count p}.Finite := by
    by_contra hinf
    exact (ranked_successor R₀ hinf) (hR (R₀ + 3) (by omega))
  obtain ⟨X₀, hX₀⟩ := hX.bddAbove
  set R₁ := X₀ + R₀ + 5
  have hR₁ : ∀ q, q.Prime → R₁ < q → ∀ n, occ n q ≤ R₀ := by
    intro q hq hqR n
    by_contra hlt
    push Not at hlt
    have := hX₀ ⟨hq, by omega, n, by rw [← occ_eq_cnt]; exact hlt⟩
    omega
  obtain ⟨p, hpb, hp⟩ := Nat.exists_infinite_primes (R₁ + 1)
  obtain ⟨v, hv, hvinf⟩ := recurring_ge hR hR₁ (by omega) hp (by omega) (R₀ + 1)
  exact hvinf (hR v (by omega))

end FactorCounting.Lag

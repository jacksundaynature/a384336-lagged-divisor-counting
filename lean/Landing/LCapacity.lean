import Landing.LEmitter

/-!
# A384336: the finite-capacity lemma (Lemma 4 of reviews/ANS-005)

`occ n v = #{i < n : a i = v}`.

* `finite_iff_bounded`: a value occurs finitely often iff its occurrence counts are bounded.
* `capacity`: let `Q` be a finite set of integers `≥ 5`, each occurring at most `r` times, all `≤ P`. Let `H` be a
  finite set of integers `x ≥ 3` such that, at every time, proper divisors `≥ 3` of `x` have occurred at most `B`
  times, and such that `x` occurs more than `P` times. Then `|H| (|Q| - B) ≤ r |Q|`.
-/

namespace FactorCounting.Lag

open OMA.R_oeis_a384336_R1

local notation3 "A" => OMA.S_oeis_a384336.a

/-- Number of occurrences of `v` among the first `n` terms. -/
def occ (n v : ℕ) : ℕ := ((Finset.range n).filter (fun i => A i = v)).card

theorem occ_eq_cnt (n v : ℕ) : occ n v = ((List.range n).map A).count v := (cnt_eq_card n v).symm

theorem occ_mono (v : ℕ) {n m : ℕ} (h : n ≤ m) : occ n v ≤ occ m v := by
  rw [occ_eq_cnt, occ_eq_cnt]; exact cnt_mono v h

theorem bounded_of_finite {v : ℕ} (h : {i : ℕ | A i = v}.Finite) : ∃ M, ∀ n, occ n v ≤ M := by
  classical
  refine ⟨h.toFinset.card, fun n => Finset.card_le_card ?_⟩
  intro i hi
  simp only [Finset.mem_filter] at hi
  simp [hi.2]

theorem finite_of_bounded {v M : ℕ} (h : ∀ n, occ n v ≤ M) : {i : ℕ | A i = v}.Finite := by
  classical
  by_contra hinf
  obtain ⟨s, hs, hcard⟩ := Set.Infinite.exists_subset_card_eq hinf (M + 1)
  have hsub : s ⊆ (Finset.range (s.sup id + 1)).filter (fun i => A i = v) := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨Nat.lt_succ_of_le (Finset.le_sup (f := id) hi), hs hi⟩
  have := Finset.card_le_card hsub
  have := h (s.sup id + 1)
  unfold occ at this
  omega

/-- A visit with exactly `r` earlier occurrences. -/
theorem ranked_occ {v r n : ℕ} (h : r < occ n v) : ∃ i, A i = v ∧ occ i v = r := by
  rw [occ_eq_cnt] at h
  obtain ⟨i, hi, hr⟩ := ranked_visit v r h
  exact ⟨i, hi, by rw [occ_eq_cnt]; exact hr⟩

/-- The successor of a visit to `x ≥ 3` is at least the number of earlier visits of `x`. -/
theorem succ_ge_occ {t x : ℕ} (hx : 3 ≤ x) (ht : A t = x) : occ t x ≤ A (t + 1) := by
  have ht5 : 5 ≤ t := by
    by_contra h
    have : A t ≤ 2 := by interval_cases t <;> decide
    omega
  rw [successor_eq t (by omega), ht, ← List.countP_eq_length_filter, List.countP_map,
    show ((fun v => decide (v ∣ x)) ∘ A) = (fun j => decide (A j ∣ x)) from rfl,
    countP_range_eq (fun i => A i ∣ x) t, occ]
  apply Finset.card_le_card
  intro i
  simp only [Finset.mem_filter]
  rintro ⟨h1, h2⟩
  exact ⟨h1, h2 ▸ dvd_rfl⟩

/-- **Lemma 4 of ANS-005 (finite capacity).** -/
theorem capacity {B r P : ℕ} (Q : Finset ℕ) (hQ5 : ∀ q ∈ Q, 5 ≤ q) (hQP : ∀ q ∈ Q, q ≤ P)
    (hQr : ∀ q ∈ Q, ∀ n, occ n q ≤ r) (H : Finset ℕ) (hH3 : ∀ x ∈ H, 3 ≤ x)
    (hHB : ∀ x ∈ H, ∀ N,
      ((Finset.range (N + 1)).filter (fun j => 3 ≤ A j ∧ A j ∣ x ∧ A j ≠ x)).card ≤ B)
    (hHP : ∀ x ∈ H, ∃ n, P < occ n x) :
    H.card * (Q.card - B) ≤ r * Q.card := by
  classical
  -- the (P+1)-st visit of each x
  have hex : ∀ x ∈ H, ∃ t, A t = x ∧ occ t x = P := by
    intro x hx
    obtain ⟨n, hn⟩ := hHP x hx
    exact ranked_occ hn
  choose! τ hτ using hex
  -- the members of Q output by x by time τ x
  let O : ℕ → Finset ℕ := fun x => Q.filter (fun q => ∃ s ≤ τ x, A s = x ∧ A (s + 1) = q)
  have hO : ∀ x ∈ H, Q.card - B ≤ (O x).card := by
    intro x hx
    obtain ⟨ht, hocc⟩ := hτ x hx
    have hsucc : P ≤ A (τ x + 1) := hocc ▸ succ_ge_occ (hH3 x hx) ht
    have hmiss : (Q \ O x).card ≤ B := by
      by_contra hlt
      push Not at hlt
      obtain ⟨S, hS, hScard⟩ := Finset.exists_subset_card_eq (show B + 1 ≤ (Q \ O x).card by omega)
      obtain ⟨q, hqS, s, hs, hsx, hsq⟩ := slot_lemma (hH3 x hx) (hHB x hx (τ x)) le_rfl ht S hScard
        (fun q hq => hQ5 q (Finset.mem_sdiff.mp (hS hq)).1)
        (fun q hq => (hQP q (Finset.mem_sdiff.mp (hS hq)).1).trans hsucc)
      have hq := Finset.mem_sdiff.mp (hS hqS)
      exact hq.2 (Finset.mem_filter.mpr ⟨hq.1, s, hs, hsx, hsq⟩)
    have := Finset.card_sdiff_add_card_inter Q (O x)
    have hinter : Q ∩ O x = O x := Finset.inter_eq_right.mpr (Finset.filter_subset _ _)
    rw [hinter] at this
    omega
  -- pairs (x, q) with q output by x
  have hpairs : H.card * (Q.card - B) ≤ (H.sigma O).card := by
    rw [Finset.card_sigma]
    calc H.card * (Q.card - B) = ∑ _x ∈ H, (Q.card - B) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ x ∈ H, (O x).card := Finset.sum_le_sum hO
  have hpos : ∀ z ∈ H.sigma O, ∃ s, s ≤ τ z.1 ∧ A s = z.1 ∧ A (s + 1) = z.2 := by
    intro z hz
    obtain ⟨-, hz2⟩ := Finset.mem_sigma.mp hz
    obtain ⟨-, s, hs, hsx, hsq⟩ := Finset.mem_filter.mp hz2
    exact ⟨s, hs, hsx, hsq⟩
  choose! σ hσ using hpos
  set Nb := H.sup τ + 2
  have hmaps : ∀ z ∈ H.sigma O, σ z + 1 ∈ (Finset.range Nb).filter (fun i => A i ∈ Q) := by
    intro z hz
    obtain ⟨h1, -, h3⟩ := hσ z hz
    have hz1 := (Finset.mem_sigma.mp hz).1
    have hzq := (Finset.mem_filter.mp (Finset.mem_sigma.mp hz).2).1
    have := Finset.le_sup (f := τ) hz1
    simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, h3 ▸ hzq⟩
  have hinj : Set.InjOn (fun z => σ z + 1) (H.sigma O : Set ((_ : ℕ) × ℕ)) := by
    intro z hz w hw hzw
    simp only at hzw
    have e : σ z = σ w := by omega
    obtain ⟨-, hz2, hz3⟩ := hσ z hz
    obtain ⟨-, hw2, hw3⟩ := hσ w hw
    have h1 : z.1 = w.1 := by rw [← hz2, ← hw2, e]
    have h2 : z.2 = w.2 := by rw [← hz3, ← hw3, e]
    exact Sigma.ext h1 (heq_of_eq h2)
  have hcount := Finset.card_le_card_of_injOn _ hmaps hinj
  -- occurrences of members of Q
  have hfib : ((Finset.range Nb).filter (fun i => A i ∈ Q)).card = ∑ q ∈ Q, occ Nb q := by
    rw [Finset.card_eq_sum_card_fiberwise (f := A) (t := Q)]
    · apply Finset.sum_congr rfl
      intro q hq
      unfold occ
      congr 1
      ext i
      simp only [Finset.mem_filter, Finset.mem_range]
      constructor
      · rintro ⟨⟨h1, -⟩, h3⟩; exact ⟨h1, h3⟩
      · rintro ⟨h1, h3⟩; exact ⟨⟨h1, h3 ▸ hq⟩, h3⟩
    · intro i hi
      exact (Finset.mem_filter.mp hi).2
  have hsum : ∑ q ∈ Q, occ Nb q ≤ r * Q.card := by
    calc ∑ q ∈ Q, occ Nb q ≤ ∑ _q ∈ Q, r := Finset.sum_le_sum fun q hq => hQr q hq Nb
      _ = r * Q.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  omega

end FactorCounting.Lag

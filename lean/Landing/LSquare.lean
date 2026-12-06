import Landing.LAdjoin2

/-!
# Squares, the six-visit semiprimes, and the count of non-closed rough semiprimes (ANS-029B §4, (9))

Under `h5 : ¬ {i | A i = 5}.Infinite` (0-based `A`, inclusive counts `C`):

* `sq_two_four_five`: for large primes `p`, the count of `p²` is eventually 2, 4 or 5 (ANS-027A Lemma 2, `p²` rows).
* `sq_second_visit`: if the count of `p²` is not eventually 2, then its second visit happens while `p` is still
  unseen (`C t p = 0`) and outputs 4.
* `pq_second_visit`: for large primes `p < q`, if the count of `pq` is not eventually 2 (so it is eventually 6), then
  its second visit happens while both `p` and `q` are unseen and outputs 4.
* `nonclosed_count`: for a finite set `F` of pairs `(r, s)` of primes with `P ≤ r ≤ s ≤ ...`, `r ≤ X`, whose product
  `s·r` is not closed (count not eventually 2), `#F ≤ C (sA X + 1) 4`: the second visits of these values give distinct
  occurrences of 4, all before 3 delivers `X`.
* `nonclosed_count_sqrt`: the same with `V_le_sqrt_U`: once `#F` is large, `2·⌊#F/4⌋² ≤ X + 1` (ANS-029B (9), (10)).
-/

namespace FactorCounting.Adjoin

open Finset FactorCounting.Lag

local notation3 "A" => OMA.S_oeis_a384336.a

theorem dvd_sq_iff {p d : ℕ} (hp : p.Prime) : d ∣ p * p ↔ d = 1 ∨ d = p ∨ d = p * p := by
  rw [← sq, Nat.dvd_prime_pow hp]
  constructor
  · rintro ⟨i, hi, rfl⟩
    interval_cases i <;> simp [sq]
  · rintro (rfl | rfl | rfl)
    · exact ⟨0, by norm_num, by simp⟩
    · exact ⟨1, by norm_num, by simp⟩
    · exact ⟨2, le_rfl, by simp [sq]⟩

/-- Visit of `p²`: successor `2 + C(p) + C(p²)`. -/
theorem succ_sq {t p : ℕ} (hp : p.Prime) (hp2 : 2 < p) (ht : 4 ≤ t) (h : A t = p * p) :
    A (t + 1) = 2 + C t p + C t (p * p) := by
  have hs := succ_Cs t (by omega)
  have h1 : 3 * p ≤ p * p := by nlinarith
  rw [h, Cs_congr t (fun d => dvd_sq_iff hp)] at hs
  rw [Cs_or t _ _ (by intros; omega), Cs_or t _ _ (by intros; omega), Cs_eq_C, Cs_eq_C, Cs_eq_C,
    C_one (by omega)] at hs
  omega

section W2e

variable (h5 : ¬ {i : ℕ | A i = 5}.Infinite)
include h5

/-- Common facts for a large prime square. -/
theorem sq_setting : ∃ P, ∀ p, p.Prime → P ≤ p →
    (∀ n, C n p ≤ 2) ∧ (∀ t, p * p ≤ t + 2 → ¬ Forb (A (t + 1))) ∧ sA (p * p) < sB (p * p) ∧
    (∀ t, A t = p * p → A (t + 1) = 2 + C t p + C t (p * p)) := by
  obtain ⟨P, hP⟩ := primes_le_two h5
  obtain ⟨T, hT⟩ := cutoff h5
  obtain ⟨Q₁, hQ₁⟩ := sep h5 1 le_rfl
  refine ⟨P + T + Q₁ + 5, fun p hp hpb => ?_⟩
  have hpp : p ≤ p * p := Nat.le_mul_of_pos_right p (by omega)
  have hsep := hQ₁ (p * p) (by omega)
  rw [one_mul] at hsep
  refine ⟨hP p hp (by omega), fun t ht => hT (t + 1) (by omega), hsep, fun t ht => ?_⟩
  have := late ht
  exact succ_sq hp (by omega) (by omega) ht

omit h5 in
/-- After the delivery of `p²` by 4, the count of `p` is 2. -/
theorem sq_p_complete {p t : ℕ} (hp5 : 5 ≤ p) (hpP : ∀ n, C n p ≤ 2) (hsep : sA (p * p) < sB (p * p))
    (ht : sB (p * p) + 1 ≤ t) : C t p = 2 := by
  have hpp : p < p * p := by nlinarith
  have hpA := sA_spec (show 3 ≤ p by omega)
  have hpB := sB_spec hp5
  have o1 : sB p < sB (p * p) := sB_lt hp5 hpp
  have o2 : sA p < sA (p * p) := sA_lt (by omega) hpp
  have h2 : 2 ≤ C t p := by
    rcases Nat.lt_or_gt_of_ne (sA_ne_sB hp5) with h | h
    · exact le_trans (C_two h hpA.2 hpB.2) (C_mono p (by omega))
    · exact le_trans (C_two h hpB.2 hpA.2) (C_mono p (by omega))
  have := hpP t
  omega

/-- **The `p²` table**: the count of `p²` is eventually 2, 4 or 5. -/
theorem sq_two_four_five : ∃ P, ∀ p, p.Prime → P ≤ p →
    ∃ n, ∀ m, n ≤ m → (C m (p * p) = 2 ∨ C m (p * p) = 4 ∨ C m (p * p) = 5) := by
  classical
  obtain ⟨P, hP⟩ := sq_setting h5
  refine ⟨P + 5, fun p hp hpb => ?_⟩
  obtain ⟨bp, hF, hsep, hform⟩ := hP p hp (by omega)
  have hpp : p ≤ p * p := Nat.le_mul_of_pos_right p (by omega)
  -- at most five visits
  have h5v : ∀ n, C n (p * p) ≤ 5 := by
    intro n
    by_contra hn
    push Not at hn
    have hv : ∀ j, 1 ≤ j → j ≤ 6 → ∃ t, A t = p * p ∧ C t (p * p) = j := by
      intro j hj1 hj6
      obtain ⟨t, -, ht, hCt⟩ := rank_occ hj1 (show j ≤ C n (p * p) by omega)
      exact ⟨t, ht, hCt⟩
    obtain ⟨t1, a1, c1⟩ := hv 1 (by norm_num) (by norm_num)
    obtain ⟨t2, a2, c2⟩ := hv 2 (by norm_num) (by norm_num)
    obtain ⟨t3, a3, c3⟩ := hv 3 (by norm_num) (by norm_num)
    obtain ⟨t4, a4, c4⟩ := hv 4 (by norm_num) (by norm_num)
    obtain ⟨t5, a5, c5⟩ := hv 5 (by norm_num) (by norm_num)
    obtain ⟨t6, a6, c6⟩ := hv 6 (by norm_num) (by norm_num)
    have l12 := rank_lt c1 c2 (by norm_num)
    have l23 := rank_lt c2 c3 (by norm_num)
    have l34 := rank_lt c3 c4 (by norm_num)
    have l45 := rank_lt c4 c5 (by norm_num)
    have l56 := rank_lt c5 c6 (by norm_num)
    have m1 := C_mono p l12.le; have m2 := C_mono p l23.le; have m3 := C_mono p l34.le
    have m4 := C_mono p l45.le; have m5 := C_mono p l56.le
    have e1 := hform t1 a1; have e2 := hform t2 a2; have e3 := hform t3 a3
    have e4 := hform t4 a4; have e5 := hform t5 a5; have e6 := hform t6 a6
    have F1 := hF t1 (le_trans (late a1) (Nat.le_succ _)); have F2 := hF t2 (le_trans (late a2) (Nat.le_succ _))
    have F3 := hF t3 (le_trans (late a3) (Nat.le_succ _)); have F4 := hF t4 (le_trans (late a4) (Nat.le_succ _))
    have F5 := hF t5 (le_trans (late a5) (Nat.le_succ _)); have F6 := hF t6 (le_trans (late a6) (Nat.le_succ _))
    unfold Forb at F1 F2 F3 F4 F5 F6
    have := bp t6
    omega
  obtain ⟨n, hn⟩ := C_eventually_const (p * p) 5 h5v
  obtain ⟨μ, hμ⟩ : ∃ μ, μ = C n (p * p) := ⟨_, rfl⟩
  have hconst : ∀ m, n ≤ m → C m (p * p) = μ := fun m hm => by rw [hμ]; exact hn m hm
  have hAx := sA_spec (show 3 ≤ p * p by nlinarith)
  have hBx := sB_spec (show 5 ≤ p * p by nlinarith)
  have h2 : 2 ≤ μ := by
    have := C_two (show sA (p * p) + 1 < sB (p * p) + 1 by omega) hAx.2 hBx.2
    have := hconst (n + sB (p * p) + 1) (by omega)
    have := C_mono (p * p) (show sB (p * p) + 1 ≤ n + sB (p * p) + 1 by omega)
    omega
  obtain ⟨t, hbt, ht, hCt⟩ := last_visit_after hconst hBx.2 (by omega)
  have cp := sq_p_complete (show 5 ≤ p by omega) bp hsep hbt
  have hout := hform t ht
  have hF1 := hF t (le_trans (late ht) (Nat.le_succ _))
  unfold Forb at hF1
  have hμ5 := h5v n
  rw [← hμ] at hμ5
  refine ⟨n, fun m hm => ?_⟩
  rw [hconst m hm]
  omega

set_option maxHeartbeats 4000000 in
/-- **A non-closed large `p²` has its second visit while `p` is unseen, and that visit outputs 4.** -/
theorem sq_second_visit : ∃ P, ∀ p, p.Prime → P ≤ p → ¬ (∃ n, ∀ m, n ≤ m → C m (p * p) = 2) →
    ∃ t, A t = p * p ∧ C t (p * p) = 2 ∧ C t p = 0 ∧ A (t + 1) = 4 := by
  classical
  obtain ⟨P, hP⟩ := sq_setting h5
  obtain ⟨P', hP'⟩ := sq_two_four_five h5
  refine ⟨P + P' + 5, fun p hp hpb hnc => ?_⟩
  obtain ⟨bp, hF, hsep, hform⟩ := hP p hp (by omega)
  obtain ⟨n, hn⟩ := hP' p hp (by omega)
  have hpp : p ≤ p * p := Nat.le_mul_of_pos_right p (by omega)
  have hBx := sB_spec (show 5 ≤ p * p by nlinarith)
  -- the eventual count is 4 or 5
  have hle5 : ∀ m, C m (p * p) ≤ 5 := by
    intro m
    have h1 := C_mono (p * p) (show m ≤ m + n by omega)
    rcases hn (m + n) (by omega) with h | h | h <;> omega
  have hev : ∃ n', ∀ m, n' ≤ m → (C m (p * p) = 4 ∨ C m (p * p) = 5) := by
    obtain ⟨n0, hn0⟩ := C_eventually_const (p * p) 5 hle5
    refine ⟨n0 + n, fun m hm => ?_⟩
    have e := hn0 m (by omega)
    rcases hn (n0 + n) (by omega) with h | h | h
    · exfalso; apply hnc
      exact ⟨n0 + n, fun m' hm' => by rw [hn0 m' (by omega), ← hn0 (n0 + n) (by omega)]; exact h⟩
    · left; rw [e, ← hn0 (n0 + n) (by omega)]; exact h
    · right; rw [e, ← hn0 (n0 + n) (by omega)]; exact h
  obtain ⟨n', hn'⟩ := hev
  set N := n' + n + sB (p * p) + 1 with hN
  have hcN := hn' N (by omega)
  have hv : ∀ j, 1 ≤ j → j ≤ 3 → ∃ t, A t = p * p ∧ C t (p * p) = j := by
    intro j hj1 hj3
    obtain ⟨t, -, ht, hCt⟩ := rank_occ hj1 (show j ≤ C N (p * p) by omega)
    exact ⟨t, ht, hCt⟩
  obtain ⟨t2, a2, c2⟩ := hv 2 (by norm_num) (by norm_num)
  obtain ⟨t3, a3, c3⟩ := hv 3 (by norm_num) (by norm_num)
  have l23 := rank_lt c2 c3 (by norm_num)
  have m2 := C_mono p l23.le
  have e2 := hform t2 a2; have e3 := hform t3 a3
  have F2 := hF t2 (le_trans (late a2) (Nat.le_succ _))
  have F3 := hF t3 (le_trans (late a3) (Nat.le_succ _))
  unfold Forb at F2 F3
  have := bp t3
  -- the third visit outputs 5 + C(p), which forces C(p) = 1 there; the second outputs 4 + C(p), forcing C(p) = 0
  refine ⟨t2, a2, c2, by omega, by omega⟩

/-- **A six-visit `pq` has its second visit while both primes are unseen, and that visit outputs 4.** -/
theorem pq_second_visit : ∃ P, ∀ p q, p.Prime → q.Prime → P ≤ p → p < q →
    ¬ (∃ n, ∀ m, n ≤ m → C m (q * p) = 2) →
    ∃ t, A t = q * p ∧ C t (q * p) = 2 ∧ C t p = 0 ∧ C t q = 0 ∧ A (t + 1) = 4 := by
  classical
  obtain ⟨P, hP⟩ := pq_setting h5
  refine ⟨P + 5, fun p q hp hq hpb hpq hnc => ?_⟩
  obtain ⟨bp, bq, hF, hsep, ⟨n, hn⟩, hform⟩ := hP p q hp hq (by omega) hpq
  have hqp : q ≤ q * p := Nat.le_mul_of_pos_right q (by omega)
  -- some late time has count 6
  have h6 : ∃ N, 6 ≤ C N (q * p) := by
    by_contra hno
    push Not at hno
    apply hnc
    exact ⟨n, fun m hm => by have := hno m; rcases hn m hm with h | h <;> omega⟩
  obtain ⟨N, hN⟩ := h6
  have hv : ∀ j, 1 ≤ j → j ≤ 6 → ∃ t, A t = q * p ∧ C t (q * p) = j := by
    intro j hj1 hj6
    obtain ⟨t, -, ht, hCt⟩ := rank_occ hj1 (show j ≤ C N (q * p) by omega)
    exact ⟨t, ht, hCt⟩
  obtain ⟨t1, a1, c1⟩ := hv 1 (by norm_num) (by norm_num)
  obtain ⟨t2, a2, c2⟩ := hv 2 (by norm_num) (by norm_num)
  obtain ⟨t3, a3, c3⟩ := hv 3 (by norm_num) (by norm_num)
  obtain ⟨t4, a4, c4⟩ := hv 4 (by norm_num) (by norm_num)
  obtain ⟨t5, a5, c5⟩ := hv 5 (by norm_num) (by norm_num)
  obtain ⟨t6, a6, c6⟩ := hv 6 (by norm_num) (by norm_num)
  have l12 := rank_lt c1 c2 (by norm_num)
  have l23 := rank_lt c2 c3 (by norm_num)
  have l34 := rank_lt c3 c4 (by norm_num)
  have l45 := rank_lt c4 c5 (by norm_num)
  have l56 := rank_lt c5 c6 (by norm_num)
  have mp1 := C_mono p l12.le; have mq1 := C_mono q l12.le
  have mp2 := C_mono p l23.le; have mq2 := C_mono q l23.le
  have mp3 := C_mono p l34.le; have mq3 := C_mono q l34.le
  have mp4 := C_mono p l45.le; have mq4 := C_mono q l45.le
  have mp5 := C_mono p l56.le; have mq5 := C_mono q l56.le
  have e1 := hform t1 a1; have e2 := hform t2 a2; have e3 := hform t3 a3
  have e4 := hform t4 a4; have e5 := hform t5 a5; have e6 := hform t6 a6
  have F1 := hF t1 (le_trans (late a1) (Nat.le_succ _)); have F2 := hF t2 (le_trans (late a2) (Nat.le_succ _))
  have F3 := hF t3 (le_trans (late a3) (Nat.le_succ _)); have F4 := hF t4 (le_trans (late a4) (Nat.le_succ _))
  have F5 := hF t5 (le_trans (late a5) (Nat.le_succ _)); have F6 := hF t6 (le_trans (late a6) (Nat.le_succ _))
  unfold Forb at F1 F2 F3 F4 F5 F6
  have := bp t6; have := bq t6
  exact ⟨t2, a2, c2, by omega, by omega, by omega⟩

/-- **Non-closed rough semiprimes and squares give distinct early occurrences of 4** (ANS-029B (10), finite form):
for pairs `(r, s)` of primes with `P ≤ r ≤ s` and `r ≤ X` whose product `s·r` is not closed, the number of pairs is
at most the count of 4 at position `sA X + 1`. -/
theorem nonclosed_count : ∃ P, ∀ X, 3 ≤ X → ∀ F : Finset (ℕ × ℕ),
    (∀ x ∈ F, x.1.Prime ∧ x.2.Prime ∧ P ≤ x.1 ∧ x.1 ≤ x.2 ∧ x.1 ≤ X ∧
      ¬ (∃ n, ∀ m, n ≤ m → C m (x.2 * x.1) = 2)) →
    F.card ≤ C (sA X + 1) 4 := by
  classical
  obtain ⟨P₁, hP₁⟩ := sq_second_visit h5
  obtain ⟨P₂, hP₂⟩ := pq_second_visit h5
  refine ⟨P₁ + P₂ + 5, fun X hX F hF => ?_⟩
  have hex : ∀ x ∈ F, ∃ t, A t = x.2 * x.1 ∧ C t x.1 = 0 ∧ A (t + 1) = 4 := by
    intro x hx
    obtain ⟨hr, hs, hPr, hrs, -, hnc⟩ := hF x hx
    rcases Nat.lt_or_ge x.1 x.2 with hlt | hge
    · obtain ⟨t, ht, -, h0, -, h4⟩ := hP₂ x.1 x.2 hr hs (by omega) hlt hnc
      exact ⟨t, ht, h0, h4⟩
    · have he : x.2 = x.1 := le_antisymm hge hrs
      rw [he] at hnc ⊢
      obtain ⟨t, ht, -, h0, h4⟩ := hP₁ x.1 hr (by omega) hnc
      exact ⟨t, ht, h0, h4⟩
  choose! g hg using hex
  have hmaps : ∀ x ∈ F, g x + 1 ∈ (range (sA X + 1 + 1)).filter (fun j => A j = 4) := by
    intro x hx
    obtain ⟨ht, h0, h4⟩ := hg x hx
    obtain ⟨hr, -, hPr, -, hrX, -⟩ := hF x hx
    have hAr := sA_spec (show 3 ≤ x.1 by omega)
    -- C (g x) r = 0, so g x comes before the delivery of r by 3
    have hlt : g x < sA x.1 + 1 := by
      by_contra hge
      push Not at hge
      have := le_trans (C_pos hAr.2) (C_mono x.1 hge)
      omega
    have hle : sA x.1 ≤ sA X := by
      rcases Nat.lt_or_eq_of_le hrX with h | h
      · exact (sA_lt (by omega) h).le
      · rw [h]
    simp only [mem_filter, mem_range]
    exact ⟨by omega, h4⟩
  have hinj : Set.InjOn (fun x => g x + 1) (F : Set (ℕ × ℕ)) := by
    intro x hx y hy hxy
    simp only at hxy
    have hx' := hg x hx; have hy' := hg y hy
    have e : x.2 * x.1 = y.2 * y.1 := by
      have := hx'.1; rw [show g x = g y by omega, hy'.1] at this; exact this.symm
    obtain ⟨hr, hs, -, hrs, -⟩ := hF x hx
    obtain ⟨hr', hs', -, hrs', -⟩ := hF y hy
    rcases two_primes_eq hs hr hs' hr' e with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Prod.ext h2 h1
    · exact Prod.ext (by omega) (by omega)
  have := card_le_card_of_injOn _ hmaps hinj
  exact this

/-- **ANS-029B (9) with `V ≤ C√U`**: the number of such pairs is at most `V₀`, or else `2·⌊#F/4⌋² ≤ X + 1`. -/
theorem nonclosed_count_sqrt : ∃ P V₀, ∀ X, 3 ≤ X → ∀ F : Finset (ℕ × ℕ),
    (∀ x ∈ F, x.1.Prime ∧ x.2.Prime ∧ P ≤ x.1 ∧ x.1 ≤ x.2 ∧ x.1 ≤ X ∧
      ¬ (∃ n, ∀ m, n ≤ m → C m (x.2 * x.1) = 2)) →
    F.card ≤ V₀ ∨ 2 * (F.card / 4) ^ 2 ≤ X + 1 := by
  obtain ⟨P, hP⟩ := nonclosed_count h5
  obtain ⟨V₀, hV⟩ := V_le_sqrt_U h5
  refine ⟨P, V₀, fun X hX F hF => ?_⟩
  have hc := hP X hX F hF
  rcases Nat.lt_or_ge (C (sA X + 1) 4) V₀ with h | h
  · left; omega
  · right
    have h1 := hV (sA X + 1) h
    have h3 : C (sA X + 1) 3 ≤ X - 1 := by
      have := C_succ (sA X) 3
      have hs := sA_spec hX
      have h32 := C_three_sA hX
      split_ifs at this with h'
      · rw [hs.2] at h'; omega
      · omega
    have h2 : 2 * (F.card / 4) ^ 2 ≤ 2 * (C (sA X + 1) 4 / 4) ^ 2 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.div_le_div_right hc) 2)
    omega

end W2e

end FactorCounting.Adjoin

#print axioms FactorCounting.Adjoin.sq_two_four_five
#print axioms FactorCounting.Adjoin.sq_second_visit
#print axioms FactorCounting.Adjoin.pq_second_visit
#print axioms FactorCounting.Adjoin.nonclosed_count
#print axioms FactorCounting.Adjoin.nonclosed_count_sqrt

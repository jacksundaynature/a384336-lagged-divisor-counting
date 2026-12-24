import Landing.LSlowMain
import Landing.LFifthSlow
import Landing.LFifthHist

/-!
# 8, 12 or 16 occurs infinitely often in A384336

* **`eight_twelve_or_sixteen`**, for the official sequence `OMA.S_oeis_a384336.a` (0-based), without hypotheses.
* `deliveries_four`, `setup_four`: `deliveries` and `setup_k` with a fourth delivery.
* `no_history`: `no_three` for any set of at least three emitters.

Proof: if 8, 12 and 16 are finite, then 7 is an emitter, large primes have at most five visits, and infinitely many
primes have exactly five (`eight_or_twelve_or_five_visits`). Let `p₀` be one of them. If 17 is finite, the source `p₀q`
has no history. If 17 is infinite, the source `2q` has one history, and it gives `SlowFifth 17`.
-/

namespace FactorCounting.Slow

open Finset FactorCounting.Adjoin FactorCounting.Lag FactorCounting.Seven FactorCounting.Six

local notation3 "A" => OMA.S_oeis_a384336.a

/-- Four deliveries of `qk` by different emitters. -/
theorem deliveries_four (E : Finset ℕ) (hn : 4 ≤ E.card) (em : ∀ v ∈ E, Emits v) {k : ℕ} (hk : 2 ≤ k) :
    ∃ Q, ∀ q, Q ≤ q → ∃ e₁ ∈ E, ∃ e₂ ∈ E, ∃ e₃ ∈ E, ∃ e₄ ∈ E,
      (e₁ ≠ e₂ ∧ e₁ ≠ e₃ ∧ e₂ ≠ e₃ ∧ e₁ ≠ e₄ ∧ e₂ ≠ e₄ ∧ e₃ ≠ e₄) ∧ ∃ t₁ t₂ t₃ t₄,
      (A t₁ = e₁ ∧ A (t₁ + 1) = q * k ∧ E.card ≤ C (t₁ + 1) q ∧ E.card ≤ C (t₁ + 1) (q * k)) ∧
      (A t₂ = e₂ ∧ A (t₂ + 1) = q * k ∧ E.card ≤ C (t₂ + 1) q + 1 ∧ E.card ≤ C (t₂ + 1) (q * k) + 1) ∧
      (A t₃ = e₃ ∧ A (t₃ + 1) = q * k ∧ E.card ≤ C (t₃ + 1) q + 2) ∧
      (A t₄ = e₄ ∧ A (t₄ + 1) = q * k ∧ E.card ≤ C (t₄ + 1) q + 3) := by
  classical
  choose! M hM using em
  refine ⟨E.sup M + 5, fun q hq => ?_⟩
  have hqk : 2 * q ≤ q * k := by nlinarith
  have hMq : ∀ v ∈ E, M v ≤ q := fun v hv => (le_sup (f := M) hv).trans (by omega)
  have h1 : ∀ v ∈ E, ∃ i, A i = v ∧ A (i + 1) = q := fun v hv => hM v hv q (hMq v hv)
  have h2 : ∀ v ∈ E, ∃ i, A i = v ∧ A (i + 1) = q * k := fun v hv =>
    hM v hv (q * k) ((hMq v hv).trans (by omega))
  choose! r hr using h1
  choose! s hs using h2
  have hrs : ∀ v ∈ E, r v < s v := fun v hv => by
    have a := hr v hv
    have b := hs v hv
    have hb := A_le (s v + 1)
    by_contra hle
    rcases Nat.eq_or_lt_of_le (not_lt.mp hle) with e | hlt
    · have := a.2; rw [← e, b.2] at this; omega
    · have := Seven.out_lt (by omega) hlt (b.1.trans a.1.symm)
      omega
  obtain ⟨e₁, he₁, a₁, b₁⟩ := last_of E (card_pos.mp (by omega)) r s hr hs hrs
  have c₁ := card_erase_of_mem he₁
  have sub₁ : ∀ v ∈ E.erase e₁, v ∈ E := fun v hv => mem_of_mem_erase hv
  obtain ⟨e₂, he₂, a₂, b₂⟩ := last_of (E.erase e₁) (card_pos.mp (by omega)) r s (fun v hv => hr v (sub₁ v hv))
    (fun v hv => hs v (sub₁ v hv)) (fun v hv => hrs v (sub₁ v hv))
  have c₂ := card_erase_of_mem he₂
  have sub₂ : ∀ v ∈ (E.erase e₁).erase e₂, v ∈ E := fun v hv => sub₁ v (mem_of_mem_erase hv)
  obtain ⟨e₃, he₃, a₃, -⟩ := last_of ((E.erase e₁).erase e₂) (card_pos.mp (by omega)) r s
    (fun v hv => hr v (sub₂ v hv)) (fun v hv => hs v (sub₂ v hv)) (fun v hv => hrs v (sub₂ v hv))
  have c₃ := card_erase_of_mem he₃
  have sub₃ : ∀ v ∈ ((E.erase e₁).erase e₂).erase e₃, v ∈ E := fun v hv => sub₂ v (mem_of_mem_erase hv)
  obtain ⟨e₄, he₄, a₄, -⟩ := last_of (((E.erase e₁).erase e₂).erase e₃) (card_pos.mp (by omega)) r s
    (fun v hv => hr v (sub₃ v hv)) (fun v hv => hs v (sub₃ v hv)) (fun v hv => hrs v (sub₃ v hv))
  have m₃ := mem_of_mem_erase he₃
  have m₄ := mem_of_mem_erase he₄
  refine ⟨e₁, he₁, e₂, sub₁ _ he₂, e₃, sub₂ _ he₃, e₄, sub₃ _ he₄,
    ⟨(ne_of_mem_erase he₂).symm, (ne_of_mem_erase m₃).symm, (ne_of_mem_erase he₃).symm,
      (ne_of_mem_erase (mem_of_mem_erase m₄)).symm, (ne_of_mem_erase m₄).symm, (ne_of_mem_erase he₄).symm⟩,
    s e₁, s e₂, s e₃, s e₄,
    ⟨(hs _ he₁).1, (hs _ he₁).2, a₁, b₁⟩, ⟨(hs _ (sub₁ _ he₂)).1, (hs _ (sub₁ _ he₂)).2, by omega, by omega⟩,
    ⟨(hs _ (sub₂ _ he₃)).1, (hs _ (sub₂ _ he₃)).2, by omega⟩, (hs _ (sub₃ _ he₄)).1, (hs _ (sub₃ _ he₄)).2, by omega⟩

/-- `setup_k` with four deliveries, and with the visits of `qk` themselves. -/
theorem setup_four (E B : Finset ℕ) (hn : 4 ≤ E.card) (em : ∀ v ∈ E, Emits v) {k β n : ℕ} (hk : 2 ≤ k)
    (hout : ∃ T, ∀ q, q.Prime → T ≤ q → ∀ s, A s = q * k → A (s + 1) = β + C s q + C s (q * k))
    (hB : ∀ v ∈ B, {i : ℕ | A i = v}.Finite) (hP : ∃ P, ∀ p, p.Prime → P ≤ p → ∀ m, C m p ≤ n) :
    ∃ Q, ∀ q, q.Prime → Q ≤ q → ∃ J c j₁ j₂ j₃ j₄, DlFour E.card J c j₁ j₂ j₃ j₄ ∧
      (∀ j, 1 ≤ j → j ≤ J → c j ≤ n) ∧ (∀ j, 1 ≤ j → j ≤ J → β + c j + j ∉ B) ∧
      (∀ j, 1 ≤ j → j ≤ J → ∃ t, A t = q * k ∧ C t (q * k) = j ∧ C t q = c j) ∧
      ∃ e₁ ∈ E, ∃ e₂ ∈ E, ∃ e₃ ∈ E, ∃ e₄ ∈ E, (e₁ ≠ e₂ ∧ e₁ ≠ e₃ ∧ e₁ ≠ e₄) ∧ ∃ t₁ t₂ t₃ t₄,
        (A t₁ = e₁ ∧ A (t₁ + 1) = q * k ∧ C (t₁ + 1) q = c j₁) ∧
        (A t₂ = e₂ ∧ A (t₂ + 1) = q * k ∧ C (t₂ + 1) q = c j₂) ∧
        (A t₃ = e₃ ∧ A (t₃ + 1) = q * k ∧ C (t₃ + 1) q = c j₃) ∧
        (A t₄ = e₄ ∧ A (t₄ + 1) = q * k ∧ C (t₄ + 1) q = c j₄) := by
  classical
  obtain ⟨Q, hQ⟩ := deliveries_four E hn em hk
  obtain ⟨T, hT⟩ := hout
  obtain ⟨T', hT'⟩ := cutoff_of hB
  obtain ⟨P, hP⟩ := hP
  refine ⟨Q + T + T' + P + 5, fun q hq hqb => ?_⟩
  obtain ⟨e₁, he₁, e₂, he₂, e₃, he₃, e₄, he₄, ⟨n12, n13, n23, n14, n24, n34⟩, t₁, t₂, t₃, t₄, d₁, d₂, d₃, d₄⟩ :=
    hQ q (by omega)
  have hqk : 2 * q ≤ q * k := by nlinarith
  obtain ⟨c, mono, av, ct, link⟩ := hist_k (q := q) (k := k) (β := β) (N := t₁ + t₂ + t₃ + t₄ + 1) (B := B)
    (fun s hs => ⟨hT q hq (by omega) s hs, fun h =>
      hT' (s + 1) (by have := pos_ge hs; omega) (mem_coe.mpr h)⟩)
  have l₁ := link (t₁ + 1) (by omega) d₁.2.1
  have l₂ := link (t₂ + 1) (by omega) d₂.2.1
  have l₃ := link (t₃ + 1) (by omega) d₃.2.1
  have l₄ := link (t₄ + 1) (by omega) d₄.2.1
  have ne : ∀ {s s' e e' : ℕ}, A s = e → A s' = e' → e ≠ e' → A (s + 1) = q * k → A (s' + 1) = q * k →
      C (s + 1) (q * k) ≠ C (s' + 1) (q * k) := by
    intro s s' e e' h h' hne a a' heq
    have : s ≠ s' := by rintro rfl; exact hne (h.symm.trans h')
    rcases Nat.lt_or_gt_of_ne this with hlt | hlt
    · have := C_lt (show s + 1 < s' + 1 by omega) a'; omega
    · have := C_lt (show s' + 1 < s + 1 by omega) a; omega
  refine ⟨C (t₁ + t₂ + t₃ + t₄ + 1) (q * k), c, C (t₁ + 1) (q * k), C (t₂ + 1) (q * k), C (t₃ + 1) (q * k),
    C (t₄ + 1) (q * k),
    ⟨⟨mono, C_pos d₁.2.1, C_pos d₂.2.1, C_pos d₃.2.1, C_mono _ (by omega), C_mono _ (by omega), C_mono _ (by omega),
      ne d₁.1 d₂.1 n12 d₁.2.1 d₂.2.1, ne d₁.1 d₃.1 n13 d₁.2.1 d₃.2.1, ne d₂.1 d₃.1 n23 d₂.2.1 d₃.2.1,
      d₁.2.2.2, d₂.2.2.2, by rw [l₁]; exact d₁.2.2.1, by rw [l₂]; exact d₂.2.2.1, by rw [l₃]; exact d₃.2.2⟩,
      C_pos d₄.2.1, C_mono _ (by omega), ne d₁.1 d₄.1 n14 d₁.2.1 d₄.2.1, ne d₂.1 d₄.1 n24 d₂.2.1 d₄.2.1,
      ne d₃.1 d₄.1 n34 d₃.2.1 d₄.2.1, by rw [l₄]; exact d₄.2.2⟩,
    fun j _ _ => ?_, av, fun j h1 hj => ?_, e₁, he₁, e₂, he₂, e₃, he₃, e₄, he₄, ⟨n12, n13, n14⟩, t₁, t₂, t₃, t₄,
    ⟨d₁.1, d₁.2.1, l₁.symm⟩, ⟨d₂.1, d₂.2.1, l₂.symm⟩, ⟨d₃.1, d₃.2.1, l₃.symm⟩, d₄.1, d₄.2.1, l₄.symm⟩
  · obtain ⟨u, hu⟩ := ct j
    rw [hu]; exact hP q hq (by omega) u
  · obtain ⟨t, htN, ht, htj⟩ := rank_occ h1 hj
    have := link t htN ht
    rw [htj] at this
    exact ⟨t, ht, htj, this.symm⟩

/-- A combinatorial lemma about `p₀q` gives a contradiction, for any set of at least three emitters. -/
theorem no_history (E : Finset ℕ) (hn : 3 ≤ E.card) (em : ∀ v ∈ E, Emits v) {p₀ c₀ β n : ℕ} (hp : p₀.Prime)
    (h5 : 5 ≤ p₀) (hc : ∃ T, ∀ t, T ≤ t → C t p₀ = c₀) (hβ : β = 2 + c₀)
    (hP : ∃ P, ∀ p, p.Prime → P ≤ p → ∀ m, C m p ≤ n)
    (B : Finset ℕ) (hB : ∀ v ∈ B, {i : ℕ | A i = v}.Finite)
    (pure : ∀ J c j₁ j₂ j₃, Dl E.card J c j₁ j₂ j₃ → (∀ j, 1 ≤ j → j ≤ J → c j ≤ n) →
      (∀ j, 1 ≤ j → j ≤ J → β + c j + j ∉ B) → False) : False := by
  obtain ⟨Q, hQ⟩ := setup_k E B hn em (by omega) (out_prime hp h5 hc hβ) hB hP
  obtain ⟨q, hqb, hq⟩ := Nat.exists_infinite_primes Q
  obtain ⟨J, c, j₁, j₂, j₃, D, le, av, -⟩ := hQ q hq hqb 0
  exact pure J c j₁ j₂ j₃ D le av

/-- If 8 and 12 are finite, some prime `p₀ ≥ 5` has exactly five visits. -/
theorem five_visit_prime (h8 : {i : ℕ | A i = 8}.Finite) (h12 : {i : ℕ | A i = 12}.Finite) :
    ∃ p₀, p₀.Prime ∧ 5 ≤ p₀ ∧ ∃ T, ∀ t, T ≤ t → C t p₀ = 5 := by
  have inf := (eight_or_twelve_or_five_visits.resolve_left (Set.not_infinite.mpr h8)).resolve_left
    (Set.not_infinite.mpr h12)
  obtain ⟨P, hP⟩ := primes_le_five h8
  obtain ⟨p, ⟨hp, hc⟩, hpb⟩ := inf.exists_gt (P + 5)
  refine ⟨p, hp, by omega, life (hP p hp (by omega)) ?_⟩
  have hf : {i : ℕ | A i = p}.Finite := Set.finite_of_encard_eq_coe (k := 5) hc
  have h5 : hf.toFinset.card = 5 := by
    rw [hf.encard_eq_coe_toFinset_card] at hc
    exact_mod_cast hc
  have := card_le_C (n := hf.toFinset.sup id) (x := p) hf.toFinset fun t ht =>
    ⟨le_sup (f := id) ht, hf.mem_toFinset.mp ht⟩
  exact ⟨_, h5 ▸ this⟩

theorem em3457 (e7 : Emits 7) : ∀ v ∈ ({3, 4, 5, 7} : Finset ℕ), Emits v := fun v hv => by
  simp only [mem_insert, mem_singleton] at hv
  rcases hv with rfl | rfl | rfl | rfl
  exacts [em345 _ (by decide), em345 _ (by decide), em345 _ (by decide), e7]

/-- Two more emitters besides 3, 4, 5, 7 are impossible if large primes have at most five visits. -/
theorem no_six (five : ∃ P, ∀ p, p.Prime → P ≤ p → ∀ n, C n p ≤ 5) (e7 : Emits 7) {e e' : ℕ} (he : Emits e)
    (he' : Emits e') (h1 : e' ∉ insert e ({3, 4, 5, 7} : Finset ℕ)) (h2 : e ∉ ({3, 4, 5, 7} : Finset ℕ)) :
    False := by
  have := card_le_of five (insert e' (insert e ({3, 4, 5, 7} : Finset ℕ))) fun v hv => by
    rcases mem_insert.mp hv with rfl | hv
    · exact he'
    · rcases mem_insert.mp hv with rfl | hv
      exacts [he, em3457 e7 v hv]
  rw [card_insert_of_notMem h1, card_insert_of_notMem h2] at this
  simp at this

/-- The case in which 17 is infinite. -/
theorem slowFifth_seventeen (e7 : Emits 7) (e17 : Emits 17)
    (five : ∃ P, ∀ p, p.Prime → P ≤ p → ∀ n, C n p ≤ 5)
    (hB : ∀ v ∈ ({8, 11, 12, 13, 16, 19} : Finset ℕ), {i : ℕ | A i = v}.Finite) : SlowFifth 17 := by
  classical
  obtain ⟨Q, hQ⟩ := setup_four (insert 17 {3, 4, 5, 7}) {8, 11, 12, 13, 16, 19} (by decide) (fun v hv => by
    rcases mem_insert.mp hv with rfl | hv
    exacts [e17, em3457 e7 v hv]) le_rfl out_two hB five
  rw [show (insert 17 {3, 4, 5, 7} : Finset ℕ).card = 5 by decide] at hQ
  refine ⟨by norm_num, e7, clocked_prime (by norm_num) (by norm_num), e17, clocked_prime (by norm_num) (by norm_num),
    five, fun v hv => hB v ?_, ⟨Q, fun q hq hqQ => ?_⟩, ⟨Q, fun q hq hqQ => ?_⟩⟩
  · simp only [mem_insert, mem_singleton] at hv ⊢
    omega
  · obtain ⟨J, c, j₁, j₂, j₃, j₄, D, le, av, vis, -⟩ := hQ q hq hqQ
    obtain ⟨h3, h0, -⟩ := hist_case3 D le fun j a b => by
      have := av j a b; simp only [mem_insert, mem_singleton, not_or] at this; exact this
    obtain ⟨t, ht, ht3, htc⟩ := vis 3 (by norm_num) h3
    exact ⟨t, ht, ht3, htc.trans h0⟩
  · obtain ⟨J, c, j₁, j₂, j₃, j₄, D, le, av, -, e₁, he₁, e₂, he₂, e₃, he₃, e₄, he₄, ⟨n12, n13, n14⟩,
      t₁, t₂, t₃, t₄, d₁, d₂, d₃, d₄⟩ := hQ q hq hqQ
    obtain ⟨-, -, h5⟩ := hist_case3 D le fun j a b => by
      have := av j a b; simp only [mem_insert, mem_singleton, not_or] at this; exact this
    have c1 := D.three.c1
    by_cases h : e₁ = 17
    · rcases h5 with h5 | h5 | h5
      · exact ⟨e₂, (mem_insert.mp he₂).resolve_left (by omega), t₂, d₂.1, d₂.2.1, by omega⟩
      · exact ⟨e₃, (mem_insert.mp he₃).resolve_left (by omega), t₃, d₃.1, d₃.2.1, by omega⟩
      · exact ⟨e₄, (mem_insert.mp he₄).resolve_left (by omega), t₄, d₄.1, d₄.2.1, by omega⟩
    · exact ⟨e₁, (mem_insert.mp he₁).resolve_left h, t₁, d₁.1, d₁.2.1, by omega⟩

/-- **8, 12 or 16 occurs infinitely often in A384336.** -/
theorem eight_twelve_or_sixteen : {i : ℕ | A i = 8}.Infinite ∨ {i : ℕ | A i = 12}.Infinite ∨
    {i : ℕ | A i = 16}.Infinite := by
  classical
  by_contra hno
  simp only [not_or, Set.not_infinite] at hno
  obtain ⟨h8, h12, h16⟩ := hno
  have e7 : Emits 7 := emits_prime (by norm_num) (by norm_num)
    (seven_or_twelve.resolve_right (Set.not_infinite.mpr h12))
  have five := primes_le_five h8
  have e11 : {i : ℕ | A i = 11}.Infinite → Emits 11 := emits_prime (by norm_num) (by norm_num)
  have e13 : {i : ℕ | A i = 13}.Infinite → Emits 13 := emits_prime (by norm_num) (by norm_num)
  have e17 : {i : ℕ | A i = 17}.Infinite → Emits 17 := emits_prime (by norm_num) (by norm_num)
  have e19 : {i : ℕ | A i = 19}.Infinite → Emits 19 := emits_prime (by norm_num) (by norm_num)
  by_cases i17 : {i : ℕ | A i = 17}.Infinite
  · have f11 := Set.not_infinite.mp fun h => no_six five e7 (e17 i17) (e11 h) (by decide) (by decide)
    have f13 := Set.not_infinite.mp fun h => no_six five e7 (e17 i17) (e13 h) (by decide) (by decide)
    have f19 := Set.not_infinite.mp fun h => no_six five e7 (e17 i17) (e19 h) (by decide) (by decide)
    exact no_slow_fifth (slowFifth_seventeen e7 (e17 i17) five fun v hv => by
      simp only [mem_insert, mem_singleton] at hv
      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption)
  rw [Set.not_infinite] at i17
  obtain ⟨p₀, hp, hp5, hc⟩ := five_visit_prime h8 h12
  by_cases i11 : {i : ℕ | A i = 11}.Infinite
  · have f13 := Set.not_infinite.mp fun h => no_six five e7 (e11 i11) (e13 h) (by decide) (by decide)
    have f19 := Set.not_infinite.mp fun h => no_six five e7 (e11 i11) (e19 h) (by decide) (by decide)
    exact no_history (insert 11 {3, 4, 5, 7}) (by decide) (fun v hv => by
      rcases mem_insert.mp hv with rfl | hv
      exacts [e11 i11, em3457 e7 v hv]) hp hp5 hc (β := 7) rfl five {8, 12, 13, 16, 17, 19} (fun v hv => by
        simp only [mem_insert, mem_singleton] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption)
      fun J c j₁ j₂ j₃ D le av => hist_case2_11 D le fun j a b => by
        have := av j a b; simp only [mem_insert, mem_singleton, not_or] at this; exact this
  rw [Set.not_infinite] at i11
  by_cases i13 : {i : ℕ | A i = 13}.Infinite
  · have f19 := Set.not_infinite.mp fun h => no_six five e7 (e13 i13) (e19 h) (by decide) (by decide)
    exact no_history (insert 13 {3, 4, 5, 7}) (by decide) (fun v hv => by
      rcases mem_insert.mp hv with rfl | hv
      exacts [e13 i13, em3457 e7 v hv]) hp hp5 hc (β := 7) rfl five {8, 11, 12, 16, 17, 19} (fun v hv => by
        simp only [mem_insert, mem_singleton] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption)
      fun J c j₁ j₂ j₃ D le av => hist_case2_13 D le fun j a b => by
        have := av j a b; simp only [mem_insert, mem_singleton, not_or] at this; exact this
  rw [Set.not_infinite] at i13
  exact no_history {3, 4, 5, 7} (by decide) (em3457 e7) hp hp5 hc (β := 7) rfl five {8, 11, 12, 13, 16, 17}
    (fun v hv => by
      simp only [mem_insert, mem_singleton] at hv
      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption)
    fun J c j₁ j₂ j₃ D le av => hist_case1 D le fun j a b => by
      have := av j a b; simp only [mem_insert, mem_singleton, not_or] at this; exact this

end FactorCounting.Slow

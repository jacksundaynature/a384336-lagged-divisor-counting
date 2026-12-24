import Landing.LSlowFourth
import Landing.LSlowHist

/-!
# Deliveries and histories of a source `qk` (A384336, 0-based)

* `last_of`, `deliveries`: among `n` emitters, three deliveries of `qk` at times when `q` has at least `n`, `n - 1`,
  `n - 2` visits.
* `setup_k`: for a source `qk` with output `β + C(q) + C(qk)`, the visits up to a time form a history (`Dl`) that avoids
  the finite values.
* `slow_of_hist`: a combinatorial lemma about `2q` gives `SlowFourth e`.
* `no_three`: a combinatorial lemma about `p₀q` gives a contradiction from the emitters 3, 4, 5.
-/

namespace FactorCounting.Slow

open Finset FactorCounting.Adjoin FactorCounting.Lag FactorCounting.Seven FactorCounting.Six

local notation3 "A" => OMA.S_oeis_a384336.a

theorem last_of {x y : ℕ} (E : Finset ℕ) (hE : E.Nonempty) (r s : ℕ → ℕ)
    (hr : ∀ v ∈ E, A (r v) = v ∧ A (r v + 1) = x) (hs : ∀ v ∈ E, A (s v) = v ∧ A (s v + 1) = y)
    (hrs : ∀ v ∈ E, r v < s v) : ∃ e ∈ E, E.card ≤ C (s e + 1) x ∧ E.card ≤ C (s e + 1) y := by
  classical
  obtain ⟨e, he, hmax⟩ := E.exists_max_image s hE
  refine ⟨e, he, ?_, ?_⟩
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

/-- Three deliveries of `qk` by different emitters. -/
theorem deliveries (E : Finset ℕ) (hn : 3 ≤ E.card) (em : ∀ v ∈ E, Emits v) {k : ℕ} (hk : 2 ≤ k) :
    ∃ Q, ∀ q, Q ≤ q → ∃ e₁ ∈ E, ∃ e₂ ∈ E, ∃ e₃ ∈ E, e₁ ≠ e₂ ∧ e₁ ≠ e₃ ∧ e₂ ≠ e₃ ∧ ∃ t₁ t₂ t₃,
      (A t₁ = e₁ ∧ A (t₁ + 1) = q * k ∧ E.card ≤ C (t₁ + 1) q ∧ E.card ≤ C (t₁ + 1) (q * k)) ∧
      (A t₂ = e₂ ∧ A (t₂ + 1) = q * k ∧ E.card ≤ C (t₂ + 1) q + 1 ∧ E.card ≤ C (t₂ + 1) (q * k) + 1) ∧
      (A t₃ = e₃ ∧ A (t₃ + 1) = q * k ∧ E.card ≤ C (t₃ + 1) q + 2) := by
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
  refine ⟨e₁, he₁, e₂, sub₁ _ he₂, e₃, sub₂ _ he₃, (ne_of_mem_erase he₂).symm,
    (ne_of_mem_erase (mem_of_mem_erase he₃)).symm, (ne_of_mem_erase he₃).symm, s e₁, s e₂, s e₃,
    ⟨(hs _ he₁).1, (hs _ he₁).2, a₁, b₁⟩, ⟨(hs _ (sub₁ _ he₂)).1, (hs _ (sub₁ _ he₂)).2, by omega, by omega⟩,
    (hs _ (sub₂ _ he₃)).1, (hs _ (sub₂ _ he₃)).2, by omega⟩

/-- Large primes have at most `n` visits, so there are at most `n` emitters. -/
theorem card_le_of {n : ℕ} (hP : ∃ P, ∀ p, p.Prime → P ≤ p → ∀ m, C m p ≤ n) (E : Finset ℕ)
    (h : ∀ v ∈ E, Emits v) : E.card ≤ n := by
  rcases E.eq_empty_or_nonempty with rfl | hE
  · simp
  obtain ⟨Q, hQ⟩ := last_delivery E hE h
  obtain ⟨P, hP⟩ := hP
  obtain ⟨q, hqb, hq⟩ := Nat.exists_infinite_primes (P + Q)
  obtain ⟨-, -, t, -, -, h1, -⟩ := hQ q (by omega)
  exact h1.trans (hP q hq (by omega) _)

/-- The visits of `qk` up to the time `N`, as a history. -/
theorem hist_k {q k β N : ℕ} {B : Finset ℕ}
    (hout : ∀ s, A s = q * k → A (s + 1) = β + C s q + C s (q * k) ∧ A (s + 1) ∉ B) :
    ∃ c : ℕ → ℕ, (∀ i j, 1 ≤ i → i ≤ j → j ≤ C N (q * k) → c i ≤ c j) ∧
      (∀ j, 1 ≤ j → j ≤ C N (q * k) → β + c j + j ∉ B) ∧
      (∀ j, ∃ t, c j = C t q) ∧
      ∀ t ≤ N, A t = q * k → c (C t (q * k)) = C t q := by
  classical
  have ex : ∀ j, 1 ≤ j ∧ j ≤ C N (q * k) → ∃ s, s ≤ N ∧ A s = q * k ∧ C s (q * k) = j :=
    fun j hj => rank_occ hj.1 hj.2
  choose! s hs using ex
  refine ⟨fun j => C (s j) q, fun i j h1 hij hj => ?_, fun j h1 hj => ?_, fun j => ⟨s j, rfl⟩,
    fun t htN ht => ?_⟩
  · have a := hs i ⟨h1, by omega⟩
    have b := hs j ⟨by omega, hj⟩
    refine C_mono q ?_
    by_contra hlt
    have := C_lt (not_le.mp hlt) a.2.1
    omega
  · have a := hs j ⟨h1, hj⟩
    have b := hout (s j) a.2.1
    rw [a.2.2] at b
    rw [← b.1]
    exact b.2
  · have a := hs (C t (q * k)) ⟨C_pos ht, C_mono _ htN⟩
    have e : s (C t (q * k)) = t := by
      rcases lt_trichotomy (s (C t (q * k))) t with h | h | h
      · have := C_lt h ht; omega
      · exact h
      · have := C_lt h a.2.1; omega
    change C (s (C t (q * k))) q = C t q
    rw [e]

/-- All that is used about a large prime `q` and the source `qk`. -/
theorem setup_k (E B : Finset ℕ) (hn : 3 ≤ E.card) (em : ∀ v ∈ E, Emits v) {k β n : ℕ} (hk : 2 ≤ k)
    (hout : ∃ T, ∀ q, q.Prime → T ≤ q → ∀ s, A s = q * k → A (s + 1) = β + C s q + C s (q * k))
    (hB : ∀ v ∈ B, {i : ℕ | A i = v}.Finite) (hP : ∃ P, ∀ p, p.Prime → P ≤ p → ∀ m, C m p ≤ n) :
    ∃ Q, ∀ q, q.Prime → Q ≤ q → ∀ t₀, ∃ J c j₁ j₂ j₃, Dl E.card J c j₁ j₂ j₃ ∧
      (∀ j, 1 ≤ j → j ≤ J → c j ≤ n) ∧ (∀ j, 1 ≤ j → j ≤ J → β + c j + j ∉ B) ∧
      (A t₀ = q * k → C t₀ (q * k) = 1 → C t₀ q = c 1) ∧
      ∃ e₁ ∈ E, ∃ e₂ ∈ E, ∃ e₃ ∈ E, e₁ ≠ e₂ ∧ e₁ ≠ e₃ ∧ ∃ t₁ t₂ t₃,
        (A t₁ = e₁ ∧ A (t₁ + 1) = q * k ∧ C (t₁ + 1) q = c j₁) ∧
        (A t₂ = e₂ ∧ A (t₂ + 1) = q * k ∧ C (t₂ + 1) q = c j₂) ∧
        (A t₃ = e₃ ∧ A (t₃ + 1) = q * k ∧ C (t₃ + 1) q = c j₃) := by
  classical
  obtain ⟨Q, hQ⟩ := deliveries E hn em hk
  obtain ⟨T, hT⟩ := hout
  obtain ⟨T', hT'⟩ := cutoff_of hB
  obtain ⟨P, hP⟩ := hP
  refine ⟨Q + T + T' + P + 5, fun q hq hqb t₀ => ?_⟩
  obtain ⟨e₁, he₁, e₂, he₂, e₃, he₃, n12, n13, n23, t₁, t₂, t₃, d₁, d₂, d₃⟩ := hQ q (by omega)
  have hqk : 2 * q ≤ q * k := by nlinarith
  obtain ⟨c, mono, av, ct, link⟩ := hist_k (q := q) (k := k) (β := β) (N := t₀ + t₁ + t₂ + t₃ + 1) (B := B)
    (fun s hs => ⟨hT q hq (by omega) s hs, fun h =>
      hT' (s + 1) (by have := pos_ge hs; omega) (mem_coe.mpr h)⟩)
  have l₁ := link (t₁ + 1) (by omega) d₁.2.1
  have l₂ := link (t₂ + 1) (by omega) d₂.2.1
  have l₃ := link (t₃ + 1) (by omega) d₃.2.1
  have ne : ∀ {s s' e e' : ℕ}, A s = e → A s' = e' → e ≠ e' → A (s + 1) = q * k → A (s' + 1) = q * k →
      C (s + 1) (q * k) ≠ C (s' + 1) (q * k) := by
    intro s s' e e' h h' hne a a' heq
    have : s ≠ s' := by rintro rfl; exact hne (h.symm.trans h')
    rcases Nat.lt_or_gt_of_ne this with hlt | hlt
    · have := C_lt (show s + 1 < s' + 1 by omega) a'; omega
    · have := C_lt (show s' + 1 < s + 1 by omega) a; omega
  refine ⟨C (t₀ + t₁ + t₂ + t₃ + 1) (q * k), c, C (t₁ + 1) (q * k), C (t₂ + 1) (q * k), C (t₃ + 1) (q * k),
    ⟨mono, C_pos d₁.2.1, C_pos d₂.2.1, C_pos d₃.2.1, C_mono _ (by omega), C_mono _ (by omega), C_mono _ (by omega),
      ne d₁.1 d₂.1 n12 d₁.2.1 d₂.2.1, ne d₁.1 d₃.1 n13 d₁.2.1 d₃.2.1, ne d₂.1 d₃.1 n23 d₂.2.1 d₃.2.1,
      d₁.2.2.2, d₂.2.2.2, by rw [l₁]; exact d₁.2.2.1, by rw [l₂]; exact d₂.2.2.1, by rw [l₃]; exact d₃.2.2⟩,
    fun j _ _ => ?_, av, fun h h1 => ?_, e₁, he₁, e₂, he₂, e₃, he₃, n12, n13, t₁, t₂, t₃,
    ⟨d₁.1, d₁.2.1, l₁.symm⟩, ⟨d₂.1, d₂.2.1, l₂.symm⟩, d₃.1, d₃.2.1, l₃.symm⟩
  · obtain ⟨u, hu⟩ := ct j
    rw [hu]; exact hP q hq (by omega) u
  · have := link t₀ (by omega) h
    rw [h1] at this
    exact this.symm

theorem out_two : ∃ T, ∀ q, q.Prime → T ≤ q → ∀ s, A s = q * 2 → A (s + 1) = 4 + C s q + C s (q * 2) :=
  ⟨5, fun _ hq h5 _ hs => succ_q2 hq (by omega) (by have := pos_ge hs; omega) hs⟩

theorem out_prime {p₀ c₀ β : ℕ} (hp : p₀.Prime) (h5 : 5 ≤ p₀) (hc : ∃ T, ∀ t, T ≤ t → C t p₀ = c₀)
    (hβ : β = 2 + c₀) :
    ∃ T, ∀ q, q.Prime → T ≤ q → ∀ s, A s = q * p₀ → A (s + 1) = β + C s q + C s (q * p₀) := by
  obtain ⟨T, hT⟩ := hc
  refine ⟨T + p₀ + 5, fun q hq hqT s hs => ?_⟩
  have h1 : q * 2 ≤ q * p₀ := Nat.mul_le_mul_left q (by omega)
  have h2 := pos_ge hs
  have h3 := succ_qp hp hq (by omega) (by omega) (by omega) (by omega) hs
  rw [hT s (by omega)] at h3
  omega

theorem em345 : ∀ v ∈ ({3, 4, 5} : Finset ℕ), Emits v := fun v hv => by
  simp only [mem_insert, mem_singleton] at hv
  rcases hv with rfl | rfl | rfl
  exacts [emits_three, emits_four, emits_prime (by norm_num) (by norm_num) five_infinite]

/-- A combinatorial lemma about `2q` gives `SlowFourth e`. -/
theorem slow_of_hist {e : ℕ} (he : 6 ≤ e) (em : Emits e) (clk : Clocked e)
    (four : ∃ P, ∀ p, p.Prime → P ≤ p → ∀ n, C n p ≤ 4) (h11 : {i : ℕ | A i = 11}.Finite)
    (B : Finset ℕ) (hB : ∀ v ∈ B, {i : ℕ | A i = v}.Finite)
    (pure : ∀ J c j₁ j₂ j₃, Dl 4 J c j₁ j₂ j₃ → (∀ j, 1 ≤ j → j ≤ J → c j ≤ 4) →
      (∀ j, 1 ≤ j → j ≤ J → 4 + c j + j ∉ B) → c 1 = 0 ∧ (c j₂ = 4 ∨ c j₃ = 4)) : SlowFourth e := by
  classical
  have hne : e ∉ ({3, 4, 5} : Finset ℕ) := by simp only [mem_insert, mem_singleton]; omega
  have hcard : (insert e ({3, 4, 5} : Finset ℕ)).card = 4 := by rw [card_insert_of_notMem hne]; rfl
  have em' : ∀ v ∈ insert e ({3, 4, 5} : Finset ℕ), Emits v := fun v hv => by
    rcases mem_insert.mp hv with rfl | hv
    exacts [em, em345 v hv]
  obtain ⟨Q, hQ⟩ := setup_k (insert e {3, 4, 5}) B (by omega) em' le_rfl out_two hB four
  rw [hcard] at hQ
  refine ⟨he, em, clk, four, h11, ⟨Q, fun q hq hqQ t ht ht1 => ?_⟩, ⟨Q, fun q hq hqQ => ?_⟩⟩
  · obtain ⟨J, c, j₁, j₂, j₃, D, le, av, h0, -⟩ := hQ q hq hqQ t
    rw [h0 ht ht1]
    exact (pure J c j₁ j₂ j₃ D le av).1
  · obtain ⟨J, c, j₁, j₂, j₃, D, le, av, -, e₁, he₁, e₂, he₂, e₃, he₃, n12, n13, t₁, t₂, t₃, d₁, d₂, d₃⟩ :=
      hQ q hq hqQ 0
    have h4 := (pure J c j₁ j₂ j₃ D le av).2
    have c1 := D.c1
    by_cases h : e₁ = e
    · rcases h4 with h4 | h4
      · exact ⟨e₂, (mem_insert.mp he₂).resolve_left (by omega), t₂, d₂.1, d₂.2.1, by omega⟩
      · exact ⟨e₃, (mem_insert.mp he₃).resolve_left (by omega), t₃, d₃.1, d₃.2.1, by omega⟩
    · exact ⟨e₁, (mem_insert.mp he₁).resolve_left h, t₁, d₁.1, d₁.2.1, by omega⟩

/-- A combinatorial lemma about `p₀q` contradicts the emitters 3, 4, 5. -/
theorem no_three {p₀ c₀ β n : ℕ} (hp : p₀.Prime) (h5 : 5 ≤ p₀) (hc : ∃ T, ∀ t, T ≤ t → C t p₀ = c₀)
    (hβ : β = 2 + c₀) (hP : ∃ P, ∀ p, p.Prime → P ≤ p → ∀ m, C m p ≤ n)
    (B : Finset ℕ) (hB : ∀ v ∈ B, {i : ℕ | A i = v}.Finite)
    (pure : ∀ J c j₁ j₂ j₃, Dl 3 J c j₁ j₂ j₃ → (∀ j, 1 ≤ j → j ≤ J → c j ≤ n) →
      (∀ j, 1 ≤ j → j ≤ J → β + c j + j ∉ B) → False) : False := by
  obtain ⟨Q, hQ⟩ := setup_k {3, 4, 5} B (by decide) em345 (by omega) (out_prime hp h5 hc hβ) hB hP
  rw [show ({3, 4, 5} : Finset ℕ).card = 3 by decide] at hQ
  obtain ⟨q, hqb, hq⟩ := Nat.exists_infinite_primes Q
  obtain ⟨J, c, j₁, j₂, j₃, D, le, av, -⟩ := hQ q hq hqb 0
  exact pure J c j₁ j₂ j₃ D le av

/-- The total number of visits of a prime `p ≥ 5` with at most `n` visits, one of them the `n`-th. -/
theorem life {p n : ℕ} (hle : ∀ m, C m p ≤ n) (hex : ∃ m, n ≤ C m p) : ∃ T, ∀ t, T ≤ t → C t p = n := by
  obtain ⟨m, hm⟩ := hex
  exact ⟨m, fun t ht => le_antisymm (hle t) (hm.trans (C_mono p ht))⟩

end FactorCounting.Slow

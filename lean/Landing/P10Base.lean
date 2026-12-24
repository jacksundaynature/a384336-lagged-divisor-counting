import Landing.P10Fast
import Landing.P9Deter

/-!
# Facts that need "10 is finite" (notes/12_ten.md, before §1 and §2)

Part of the Lean proof that 10 occurs infinitely often in A124056 (modules P10Fast to P10Final): notes/12_ten.md
of the repository factor-counting-sequence. It uses the lemmas of `Landing.P7Port`, which are adapted from pull
request lefttosolve2/open-math-agents#281431 by @Valdemar1703 (credits there), and those of `Landing.P8Fast` to
`Landing.P9Final`. The comparison of time intervals with sizes of primes and the forced consecutive outputs of a
product of primes come from the argument of @Valdemar1703 for 7.

* `Phi_five10`: `φ_5(x) = x` (Lemma Z in the limit), so 3, 4, 5 are in `D(s)` at every point.
* `prime_le7`: large primes have at most seven visits.
* `pair99'`: products of two large primes have at most 99 visits (the note proves 58; 99 is what
  the picture needs).
-/
open Finset Filter

namespace A124056Seven

/-- Lemma Z in linear form. -/
lemma lower_lin5' (h35 : ∀ d, 3 ≤ d → d ≤ 5 → {i : ℕ | a i = d}.Infinite)
    (h7 : {i : ℕ | a i = 7}.Infinite) (h10 : {i : ℕ | a i = 10}.Finite) (d : ℕ) :
    ∃ K, ∀ n, d * Nat.log 2 (C n 3) ≤ (d+1) * Nat.log 2 (C n 5) + K := by
  obtain ⟨t0, ht0⟩ := eventually_atTop.1 (ten_fast hC h35 h7 h10)
  obtain ⟨K, hK⟩ := sqrt_small 31 (t0+84) (d+1)
  refine ⟨K, fun n => ?_⟩
  have hl := sqrt_lower (X := C n 3) (Y := C n 5) (t0 := t0) (a := 80) (b := 30)
    (fun t ht u hu h3 => ht0 t ht u n hu h3)
  have := hK (Nat.log 2 (C n 3))
  have := Nat.mul_le_mul_left (d+1) hl
  nlinarith

lemma Phi_five10 (h35 : ∀ d, 3 ≤ d → d ≤ 5 → {i : ℕ | a i = d}.Infinite)
    (h7 : {i : ℕ | a i = 7}.Infinite) (h10 : {i : ℕ | a i = 10}.Finite)
    {x : ℝ} (hx : 0 ≤ x) (hx4 : x ≤ 4) : Phi 5 x = x :=
  le_antisymm (Phi_le (by decide) (by decide) hx hx4) (Phi_ge_of (lower_lin5' h35 h7 h10) hx4)

lemma small_mem10 (h35 : ∀ d, 3 ≤ d → d ≤ 5 → {i : ℕ | a i = d}.Infinite)
    (h7 : {i : ℕ | a i = 7}.Infinite) (h10 : {i : ℕ | a i = 10}.Finite) {s : ℝ} (hs : 0 ≤ s)
    (hs4 : s ≤ 4) : 3 ∈ Dset s ∧ 4 ∈ Dset s ∧ 5 ∈ Dset s := by
  refine ⟨mem_Dset (by simp) (Phi_three hs hs4) ?_, mem_Dset (by simp) (Phi_four hs hs4) ?_,
    mem_Dset (by simp) (Phi_five10 h35 h7 h10 hs hs4) ?_⟩ <;>
  · intro d hd h3 hlt
    have := Nat.dvd_of_mem_divisors hd
    interval_cases d <;> omega

lemma prime_le7 (h10 : {i : ℕ | a i = 10}.Finite) :
    ∃ B, ∀ p, B ≤ p → p.Prime → ∀ N, C N p ≤ 7 := by
  obtain ⟨B, hB⟩ := eventually_atTop.1 (prime_cap hC (r := 7) h10)
  exact ⟨B, fun p hp hpr N => hB p hp hpr N⟩

/-- Products of two large primes have at most 99 visits. -/
lemma pair99' (h35 : ∀ d, 3 ≤ d → d ≤ 5 → {i : ℕ | a i = d}.Infinite)
    (h10 : {i : ℕ | a i = 10}.Finite) :
    ∃ B, ∀ p q, p.Prime → q.Prime → p ≠ q → B ≤ p → B ≤ q → ∀ N, C N (p*q) ≤ 99 := by
  classical
  let Pr : Finset ℕ := {3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,
    101,103,107,109,113}
  have hPr : ∀ p ∈ Pr, p.Prime := by
    intro p hp
    simp only [Pr, mem_insert, mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|
      rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
  have hPrc : #Pr = 29 := by rfl
  have hPrI : Pr ⊆ Icc 3 116 := by intro p hp; simp only [Pr, mem_insert, mem_singleton] at hp; simp; omega
  let InfP := Pr.filter Inf
  let FinP := Pr.filter (fun p => ¬ Inf p)
  have hE : ∀ e ∈ insert 4 InfP, Emitter e := by
    intro e he
    rcases mem_insert.mp he with rfl|he
    · exact emit4 h35
    · obtain ⟨h1, h2⟩ := mem_filter.mp he
      exact prime_emitter (hPr e h1) (by have := hPrI h1; simp at this; omega) h2
  have h4 : (4:ℕ) ∉ InfP := by intro h; have := (mem_filter.mp h).1; simp [Pr] at this
  have hc7 := emitters_le hC hE (r := 7) h10
  rw [card_insert_of_notMem h4] at hc7
  have hsplit := card_filter_add_card_filter_not (s := Pr) Inf
  have hFin : 23 ≤ #FinP := by
    change 23 ≤ #(Pr.filter (fun p => ¬ Inf p)); change #(Pr.filter Inf) + 1 ≤ 7 at hc7; omega
  obtain ⟨B1, hB1⟩ := notfin_out FinP (fun w hw => fin_of_not_inf (mem_filter.mp hw).2)
  obtain ⟨B2, hB2⟩ := prime_le7 h10
  refine ⟨B1 + B2, fun p q hp hq hne hpB hqB N => ?_⟩
  by_contra! hN
  obtain ⟨o, hinj, ho⟩ := pair_visits hp hq hne (show 100 ≤ C N (p*q) by omega)
  have hsub : (range 100).image o ⊆ Icc 3 116 \ FinP := by
    intro y hy
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hy
    obtain ⟨i, -, ei, -, eo, eout⟩ := ho j (mem_range.mp hj)
    have hcp := hB2 p (by omega) hp i
    have hcq := hB2 q (by omega) hq i
    have hbig : B1 ≤ a i := by rw [ei]; nlinarith [hq.two_le]
    have hnot := hB1 i hbig
    rw [eo]
    exact mem_sdiff.mpr ⟨mem_Icc.mpr ⟨by omega, by have := mem_range.mp hj; omega⟩, hnot⟩
  have hU : (range 100).image o ∪ FinP ⊆ Icc 3 116 := union_subset
    (fun x hx => (mem_sdiff.mp (hsub hx)).1) (fun x hx => hPrI (mem_filter.mp hx).1)
  have hD : Disjoint ((range 100).image o) FinP :=
    disjoint_left.mpr fun x hx => (mem_sdiff.mp (hsub hx)).2
  have hc1 := card_le_card hU
  rw [card_union_of_disjoint hD, card_image_of_injOn hinj, card_range, Nat.card_Icc] at hc1
  omega

end A124056Seven

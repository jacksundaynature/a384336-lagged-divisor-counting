import Landing.LFinal
import Landing.LSevenBase

/-!
# 7, 10 or 12 occurs infinitely often in A384336

**`seven_ten_or_twelve`** for the official sequence `OMA.S_oeis_a384336.a` (0-based). It uses that 5 occurs
infinitely often (`five_infinite`).
-/

namespace FactorCounting.Seven

open Finset FactorCounting.Adjoin FactorCounting.Lag

local notation3 "A" => OMA.S_oeis_a384336.a

theorem emits_five : Emits 5 := emits_prime (by norm_num) (by norm_num) five_infinite

/-- **7, 10 or 12 occurs infinitely often in A384336** (the official sequence `OMA.S_oeis_a384336.a`, 0-based). -/
theorem seven_ten_or_twelve : {i : ℕ | A i = 7}.Infinite ∨ {i : ℕ | A i = 10}.Infinite ∨
    {i : ℕ | A i = 12}.Infinite := by
  classical
  by_contra hno
  simp only [not_or, Set.not_infinite] at hno
  obtain ⟨h7, h10, h12⟩ := hno
  have e14 : {i : ℕ | A i = 14}.Infinite → Emits 14 := fun h =>
    emits_of (by norm_num) h fun d hd h3 hne => by
      have hd : d ∈ (14 : ℕ).divisors := Nat.mem_divisors.mpr ⟨hd, by norm_num⟩
      rw [show (14 : ℕ).divisors = {1, 2, 7, 14} by decide] at hd
      simp only [mem_insert, mem_singleton] at hd
      rcases hd with rfl | rfl | rfl | rfl
      · omega
      · omega
      · exact h7
      · exact absurd rfl hne
  have e11 : {i : ℕ | A i = 11}.Infinite → Emits 11 := emits_prime (by norm_num) (by norm_num)
  have e13 : {i : ℕ | A i = 13}.Infinite → Emits 13 := emits_prime (by norm_num) (by norm_num)
  have em : ∀ v ∈ ({3, 4, 5} : Finset ℕ), Emits v := fun v hv => by
    simp only [mem_insert, mem_singleton] at hv
    rcases hv with rfl | rfl | rfl
    exacts [emits_three, emits_four, emits_five]
  -- a fourth emitter excludes a fifth one
  have four : ∀ e, Emits e → ∀ v ∈ insert e ({3, 4, 5} : Finset ℕ), Emits v := fun e he v hv => by
    rcases mem_insert.mp hv with rfl | hv
    exacts [he, em v hv]
  have five : ∀ e e', Emits e → Emits e' → e' ∉ insert e ({3, 4, 5} : Finset ℕ) →
      e ∉ ({3, 4, 5} : Finset ℕ) → False := fun e e' he he' h1 h2 => by
    have := card_le_four h7 (insert e' (insert e ({3, 4, 5} : Finset ℕ))) fun v hv => by
      rcases mem_insert.mp hv with rfl | hv
      exacts [he', four e he v hv]
    rw [card_insert_of_notMem h1, card_insert_of_notMem h2] at this
    simp at this
  have two : ∀ (a b : ℕ), {i : ℕ | A i = a}.Finite → {i : ℕ | A i = b}.Finite →
      ∀ v ∈ ({a, b} : Finset ℕ), {i : ℕ | A i = v}.Finite := fun a b ha hb v hv => by
    simp only [mem_insert, mem_singleton] at hv
    rcases hv with rfl | rfl
    exacts [ha, hb]
  by_cases i11 : {i : ℕ | A i = 11}.Infinite
  · have f13 := Set.not_infinite.mp fun h => five 11 13 (e11 i11) (e13 h) (by decide) (by decide)
    have f14 := Set.not_infinite.mp fun h => five 11 14 (e11 i11) (e14 h) (by decide) (by decide)
    obtain ⟨J, c, H, hB, j, -, -, hj, -, h1, h2, -⟩ := setup h7 h10 h12 (insert 11 {3, 4, 5}) {13, 14}
      (by decide) (four 11 (e11 i11)) (two _ _ f13 f14)
    rw [show (insert 11 {3, 4, 5} : Finset ℕ).card = 4 by decide] at h1 h2
    have := H.le_eleven (fun j a b e => hB j a b (by rw [e]; decide))
      (fun j a b e => hB j a b (by rw [e]; decide)) j (by omega) hj
    omega
  rw [Set.not_infinite] at i11
  by_cases i13 : {i : ℕ | A i = 13}.Infinite
  · have f14 := Set.not_infinite.mp fun h => five 13 14 (e13 i13) (e14 h) (by decide) (by decide)
    obtain ⟨J, c, H, hB, j, j', hne, hj, hj', h1, h2, h1', h2'⟩ := setup h7 h10 h12 (insert 13 {3, 4, 5})
      {11, 14} (by decide) (four 13 (e13 i13)) (two _ _ i11 f14)
    rw [show (insert 13 {3, 4, 5} : Finset ℕ).card = 4 by decide] at h1 h2 h1' h2'
    have F := H.five (fun j a b e => hB j a b (by rw [e]; decide))
      (fun j a b e => hB j a b (by rw [e]; decide))
    have := F j (by omega) hj
    have := F j' (by omega) hj'
    omega
  rw [Set.not_infinite] at i13
  obtain ⟨J, c, H, hB, j, -, -, hj, -, h1, h2, -⟩ := setup h7 h10 h12 {3, 4, 5} {11, 13} (by decide) em
    (two _ _ i11 i13)
  rw [show ({3, 4, 5} : Finset ℕ).card = 3 by decide] at h1 h2
  have := H.le_nine (fun j a b e => hB j a b (by rw [e]; decide))
    (fun j a b e => hB j a b (by rw [e]; decide)) j (by omega) hj
  omega

end FactorCounting.Seven

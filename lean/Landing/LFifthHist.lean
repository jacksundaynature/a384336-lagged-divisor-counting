import Landing.LSlowHist

/-!
# Histories with at most five visits of `q`

`Dl` (in `LSlowHist`) records three deliveries, `DlFour` four. The outputs are `7 + c j + j` for the source `p₀q` with
`p₀` visited five times in total, and `4 + c j + j` for the source `2q`.
-/

namespace FactorCounting.Slow

/-- `Dl` with a fourth delivery. -/
structure DlFour (n J : ℕ) (c : ℕ → ℕ) (j₁ j₂ j₃ j₄ : ℕ) : Prop where
  three : Dl n J c j₁ j₂ j₃
  p4 : 1 ≤ j₄
  l4 : j₄ ≤ J
  n14 : j₁ ≠ j₄
  n24 : j₂ ≠ j₄
  n34 : j₃ ≠ j₄
  c4 : n ≤ c j₄ + 3

variable {J : ℕ} {c : ℕ → ℕ} {j₁ j₂ j₃ j₄ : ℕ}

/-- `p₀q`, four emitters, with 8, 11, 12, 13, 16, 17 forbidden: impossible. -/
theorem hist_case1 (D : Dl 4 J c j₁ j₂ j₃) (hle : ∀ j, 1 ≤ j → j ≤ J → c j ≤ 5)
    (hB : ∀ j, 1 ≤ j → j ≤ J → 7 + c j + j ≠ 8 ∧ 7 + c j + j ≠ 11 ∧ 7 + c j + j ≠ 12 ∧ 7 + c j + j ≠ 13 ∧
      7 + c j + j ≠ 16 ∧ 7 + c j + j ≠ 17) : False := by
  obtain ⟨mono, p1, p2, p3, l1, l2, l3, n12, n13, n23, r1, r2, c1, c2, c3⟩ := D
  have m12 := mono 1 2 (by omega) (by omega) (by omega)
  have m23 := mono 2 3 (by omega) (by omega) (by omega)
  have m34 := mono 3 4 (by omega) (by omega) (by omega)
  have s1 : 1 ≤ c 1 := by have := hB 1 (by omega) (by omega); omega
  have s4 : 3 ≤ c 4 ∧ c 4 ≤ 4 := by
    have := hB 4 (by omega) (by omega); have := hle 4 (by omega) (by omega); omega
  have s2 : c 2 = 1 := by have := hB 2 (by omega) (by omega); omega
  have s3 : c 3 = 4 := by have := hB 3 (by omega) (by omega); omega
  have J4 : J ≤ 4 := by
    by_contra h
    have := hB 5 (by omega) (by omega); have := hle 5 (by omega) (by omega)
    have := mono 4 5 (by omega) (by omega) (by omega)
    omega
  have u1 := fun h : j₁ ≤ 2 => mono j₁ 2 p1 h (by omega)
  have u2 := fun h : j₂ ≤ 2 => mono j₂ 2 p2 h (by omega)
  have u3 := fun h : j₃ ≤ 2 => mono j₃ 2 p3 h (by omega)
  omega

/-- The common end of the two cases below: if `c 5 = 3`, at most one visit (the sixth) has `c ≥ 4`. -/
theorem hist_case2_end (D : Dl 5 J c j₁ j₂ j₃) (hle : ∀ j, 1 ≤ j → j ≤ J → c j ≤ 5) (s5 : c 5 = 3)
    (hB : ∀ j, 1 ≤ j → j ≤ J → 7 + c j + j ≠ 12 ∧ 7 + c j + j ≠ 16 ∧ 7 + c j + j ≠ 17 ∧ 7 + c j + j ≠ 19) :
    False := by
  obtain ⟨mono, p1, p2, p3, l1, l2, l3, n12, n13, n23, r1, r2, c1, c2, c3⟩ := D
  have J6 : J ≤ 6 := by
    by_contra h
    have := hB 6 (by omega) (by omega); have := hle 6 (by omega) (by omega)
    have := hB 7 (by omega) (by omega); have := hle 7 (by omega) (by omega)
    have := mono 5 6 (by omega) (by omega) (by omega)
    have := mono 6 7 (by omega) (by omega) (by omega)
    omega
  have u1 := fun h : j₁ ≤ 5 => mono j₁ 5 p1 h (by omega)
  have u2 := fun h : j₂ ≤ 5 => mono j₂ 5 p2 h (by omega)
  omega

/-- `p₀q`, five emitters, with 8, 12, 13, 16, 17, 19 forbidden: impossible. -/
theorem hist_case2_11 (D : Dl 5 J c j₁ j₂ j₃) (hle : ∀ j, 1 ≤ j → j ≤ J → c j ≤ 5)
    (hB : ∀ j, 1 ≤ j → j ≤ J → 7 + c j + j ≠ 8 ∧ 7 + c j + j ≠ 12 ∧ 7 + c j + j ≠ 13 ∧ 7 + c j + j ≠ 16 ∧
      7 + c j + j ≠ 17 ∧ 7 + c j + j ≠ 19) : False := by
  have hJ : 5 ≤ J := D.r1.trans D.l1
  have m14 := D.mono 1 4 (by omega) (by omega) (by omega)
  have m45 := D.mono 4 5 (by omega) (by omega) (by omega)
  have b1 := hB 1 (by omega) (by omega)
  have b4 := hB 4 (by omega) (by omega)
  have b5 := hB 5 (by omega) (by omega)
  have h5 := hle 5 (by omega) (by omega)
  exact hist_case2_end D hle (by omega) fun j a b => by have := hB j a b; omega

/-- `p₀q`, five emitters, with 8, 11, 12, 16, 17, 19 forbidden: impossible. -/
theorem hist_case2_13 (D : Dl 5 J c j₁ j₂ j₃) (hle : ∀ j, 1 ≤ j → j ≤ J → c j ≤ 5)
    (hB : ∀ j, 1 ≤ j → j ≤ J → 7 + c j + j ≠ 8 ∧ 7 + c j + j ≠ 11 ∧ 7 + c j + j ≠ 12 ∧ 7 + c j + j ≠ 16 ∧
      7 + c j + j ≠ 17 ∧ 7 + c j + j ≠ 19) : False := by
  have hJ : 5 ≤ J := D.r1.trans D.l1
  have m13 := D.mono 1 3 (by omega) (by omega) (by omega)
  have m35 := D.mono 3 5 (by omega) (by omega) (by omega)
  have b1 := hB 1 (by omega) (by omega)
  have b3 := hB 3 (by omega) (by omega)
  have b5 := hB 5 (by omega) (by omega)
  have h5 := hle 5 (by omega) (by omega)
  exact hist_case2_end D hle (by omega) fun j a b => by have := hB j a b; omega

/-- `2q`, five emitters, with 8, 11, 12, 13, 16, 19 forbidden. -/
theorem hist_case3 (D : DlFour 5 J c j₁ j₂ j₃ j₄) (hle : ∀ j, 1 ≤ j → j ≤ J → c j ≤ 5)
    (hB : ∀ j, 1 ≤ j → j ≤ J → 4 + c j + j ≠ 8 ∧ 4 + c j + j ≠ 11 ∧ 4 + c j + j ≠ 12 ∧ 4 + c j + j ≠ 13 ∧
      4 + c j + j ≠ 16 ∧ 4 + c j + j ≠ 19) :
    3 ≤ J ∧ c 3 = 0 ∧ (c j₂ = 5 ∨ c j₃ = 5 ∨ c j₄ = 5) := by
  obtain ⟨⟨mono, p1, p2, p3, l1, l2, l3, n12, n13, n23, r1, r2, c1, c2, c3⟩, p4, l4, n14, n24, n34, c4⟩ := D
  have m35 := mono 3 5 (by omega) (by omega) (by omega)
  have m45 := mono 4 5 (by omega) (by omega) (by omega)
  have s4 : 1 ≤ c 4 ∧ c 4 ≤ 2 := by
    have := hB 4 (by omega) (by omega); have := hle 4 (by omega) (by omega); omega
  have b5 := hB 5 (by omega) (by omega)
  have h5 := hle 5 (by omega) (by omega)
  have s5 : c 5 = 1 := by
    by_contra h
    have s5 : c 5 = 5 := by omega
    have J6 : J ≤ 6 := by
      by_contra h
      have := hB 7 (by omega) (by omega)
      have := hle 7 (by omega) (by omega)
      have := mono 5 7 (by omega) (by omega) (by omega)
      omega
    have u1 := fun h : j₁ ≤ 4 => mono j₁ 4 p1 h (by omega)
    have u2 := fun h : j₂ ≤ 4 => mono j₂ 4 p2 h (by omega)
    have u3 := fun h : j₃ ≤ 4 => mono j₃ 4 p3 h (by omega)
    omega
  have s3 : c 3 = 0 := by have := hB 3 (by omega) (by omega); omega
  have v1 : 6 ≤ j₁ := by by_contra h; have := mono j₁ 5 p1 (by omega) (by omega); omega
  have v2 : 6 ≤ j₂ := by by_contra h; have := mono j₂ 5 p2 (by omega) (by omega); omega
  have v3 : 6 ≤ j₃ := by by_contra h; have := mono j₃ 5 p3 (by omega) (by omega); omega
  have v4 : 6 ≤ j₄ := by by_contra h; have := mono j₄ 5 p4 (by omega) (by omega); omega
  have J9 : 9 ≤ J := by omega
  have m56 := mono 5 6 (by omega) (by omega) (by omega)
  have m67 := mono 6 7 (by omega) (by omega) (by omega)
  have m78 := mono 7 8 (by omega) (by omega) (by omega)
  have s6 : 4 ≤ c 6 := by have := hB 6 (by omega) (by omega); omega
  have s8 : c 8 = 5 := by
    have := hB 8 (by omega) (by omega); have := hle 8 (by omega) (by omega); omega
  have w2 := fun h : 8 ≤ j₂ => mono 8 j₂ (by omega) h l2
  have w3 := fun h : 8 ≤ j₃ => mono 8 j₃ (by omega) h l3
  have w4 := fun h : 8 ≤ j₄ => mono 8 j₄ (by omega) h l4
  have := hle j₂ p2 l2
  have := hle j₃ p3 l3
  have := hle j₄ p4 l4
  refine ⟨by omega, s3, ?_⟩
  by_cases a2 : 8 ≤ j₂
  · left; have := w2 a2; omega
  by_cases a3 : 8 ≤ j₃
  · right; left; have := w3 a3; omega
  · right; right; have := w4 (by omega); omega

end FactorCounting.Slow

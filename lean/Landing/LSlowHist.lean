import Mathlib.Tactic

/-!
# Histories of a source `qk`: the combinatorial part

`c j` is the number of visits of `q` up to the `j`-th visit of `qk` (`1 ≤ j ≤ J`), and `β + c j + j` is the output there
(`β = 4` for `k = 2`; `β = 2 + c₀` for a prime `k` with `c₀` visits in total). `Dl` records three deliveries, at the
visits `j₁, j₂, j₃`, by emitters from a set of size `n`.
-/

namespace FactorCounting.Slow

structure Dl (n J : ℕ) (c : ℕ → ℕ) (j₁ j₂ j₃ : ℕ) : Prop where
  mono : ∀ i j, 1 ≤ i → i ≤ j → j ≤ J → c i ≤ c j
  p1 : 1 ≤ j₁
  p2 : 1 ≤ j₂
  p3 : 1 ≤ j₃
  l1 : j₁ ≤ J
  l2 : j₂ ≤ J
  l3 : j₃ ≤ J
  n12 : j₁ ≠ j₂
  n13 : j₁ ≠ j₃
  n23 : j₂ ≠ j₃
  r1 : n ≤ j₁
  r2 : n ≤ j₂ + 1
  c1 : n ≤ c j₁
  c2 : n ≤ c j₂ + 1
  c3 : n ≤ c j₃ + 2

variable {J : ℕ} {c : ℕ → ℕ} {j₁ j₂ j₃ : ℕ}

/-- `2q`, with 7, 11, 12, 14 forbidden. -/
theorem hist13 (D : Dl 4 J c j₁ j₂ j₃) (hle : ∀ j, 1 ≤ j → j ≤ J → c j ≤ 4)
    (hB : ∀ j, 1 ≤ j → j ≤ J → 4 + c j + j ≠ 7 ∧ 4 + c j + j ≠ 11 ∧ 4 + c j + j ≠ 12 ∧ 4 + c j + j ≠ 14) :
    c 1 = 0 ∧ (c j₂ = 4 ∨ c j₃ = 4) := by
  obtain ⟨mono, p1, p2, p3, l1, l2, l3, n12, n13, n23, r1, r2, c1, c2, c3⟩ := D
  have s4 : c 4 ≤ 2 := by
    have := hB 4 (by omega) (by omega); have := hle 4 (by omega) (by omega); omega
  have u2 := fun h : j₂ ≤ 4 => mono j₂ 4 p2 h (by omega)
  have u1 := fun h : j₁ ≤ 4 => mono j₁ 4 p1 h (by omega)
  have J6 : 6 ≤ J := by omega
  have s3 : 1 ≤ c 3 := by have := hB 3 (by omega) (by omega); omega
  have m36 := mono 3 6 (by omega) (by omega) (by omega)
  have s6 : c 6 = 3 := by
    have := hB 6 (by omega) (by omega); have := hle 6 (by omega) (by omega); omega
  have m56 := mono 5 6 (by omega) (by omega) (by omega)
  have s5 : c 5 ≤ 1 := by have := hB 5 (by omega) (by omega); omega
  have m25 := mono 2 5 (by omega) (by omega) (by omega)
  have s2 : c 2 = 0 := by have := hB 2 (by omega) (by omega); omega
  have m12 := mono 1 2 (by omega) (by omega) (by omega)
  have v2 := fun h : j₂ ≤ 5 => mono j₂ 5 p2 h (by omega)
  have v3 := fun h : j₃ ≤ 5 => mono j₃ 5 p3 h (by omega)
  have J7 : 7 ≤ J := by omega
  have m67 := mono 6 7 (by omega) (by omega) (by omega)
  have s7 : c 7 = 4 := by
    have := hB 7 (by omega) (by omega); have := hle 7 (by omega) (by omega); omega
  have w2 := fun h : 7 ≤ j₂ => mono 7 j₂ (by omega) h l2
  have w3 := fun h : 7 ≤ j₃ => mono 7 j₃ (by omega) h l3
  have := hle j₂ p2 l2
  have := hle j₃ p3 l3
  omega

/-- `2q`, with 7, 11, 12, 13 forbidden. -/
theorem hist14 (D : Dl 4 J c j₁ j₂ j₃) (hle : ∀ j, 1 ≤ j → j ≤ J → c j ≤ 4)
    (hB : ∀ j, 1 ≤ j → j ≤ J → 4 + c j + j ≠ 7 ∧ 4 + c j + j ≠ 11 ∧ 4 + c j + j ≠ 12 ∧ 4 + c j + j ≠ 13) :
    c 1 = 0 ∧ (c j₂ = 4 ∨ c j₃ = 4) := by
  obtain ⟨mono, p1, p2, p3, l1, l2, l3, n12, n13, n23, r1, r2, c1, c2, c3⟩ := D
  have s4 : c 4 ≤ 2 := by
    have := hB 4 (by omega) (by omega); have := hle 4 (by omega) (by omega); omega
  have u1 := fun h : j₁ ≤ 4 => mono j₁ 4 p1 h (by omega)
  have J5 : 5 ≤ J := by omega
  have s5 : c 5 ≤ 1 := by
    have := hB 5 (by omega) (by omega); have := hle 5 (by omega) (by omega); omega
  have u1' := fun h : j₁ ≤ 5 => mono j₁ 5 p1 h (by omega)
  have J6 : 6 ≤ J := by omega
  have s3 : 1 ≤ c 3 := by have := hB 3 (by omega) (by omega); omega
  have m36 := mono 3 6 (by omega) (by omega) (by omega)
  have s6 : c 6 = 4 := by
    have := hB 6 (by omega) (by omega); have := hle 6 (by omega) (by omega); omega
  have m25 := mono 2 5 (by omega) (by omega) (by omega)
  have s2 : c 2 = 0 := by have := hB 2 (by omega) (by omega); omega
  have m12 := mono 1 2 (by omega) (by omega) (by omega)
  have v2 := fun h : j₂ ≤ 5 => mono j₂ 5 p2 h (by omega)
  have w2 := fun h : 6 ≤ j₂ => mono 6 j₂ (by omega) h l2
  have := hle j₂ p2 l2
  omega

/-- `2q`, with 8, 11, 12, 13 forbidden. -/
theorem hist7 (D : Dl 4 J c j₁ j₂ j₃) (hle : ∀ j, 1 ≤ j → j ≤ J → c j ≤ 4)
    (hB : ∀ j, 1 ≤ j → j ≤ J → 4 + c j + j ≠ 8 ∧ 4 + c j + j ≠ 11 ∧ 4 + c j + j ≠ 12 ∧ 4 + c j + j ≠ 13) :
    c 1 = 0 ∧ (c j₂ = 4 ∨ c j₃ = 4) := by
  obtain ⟨mono, p1, p2, p3, l1, l2, l3, n12, n13, n23, r1, r2, c1, c2, c3⟩ := D
  have s4 : 1 ≤ c 4 ∧ c 4 ≤ 2 := by
    have := hB 4 (by omega) (by omega); have := hle 4 (by omega) (by omega); omega
  have u1 := fun h : j₁ ≤ 4 => mono j₁ 4 p1 h (by omega)
  have J5 : 5 ≤ J := by omega
  have s5 : c 5 ≤ 1 := by
    have := hB 5 (by omega) (by omega); have := hle 5 (by omega) (by omega); omega
  have u1' := fun h : j₁ ≤ 5 => mono j₁ 5 p1 h (by omega)
  have J6 : 6 ≤ J := by omega
  have m46 := mono 4 6 (by omega) (by omega) (by omega)
  have s6 : c 6 = 4 := by
    have := hB 6 (by omega) (by omega); have := hle 6 (by omega) (by omega); omega
  have m35 := mono 3 5 (by omega) (by omega) (by omega)
  have s3 : c 3 = 0 := by have := hB 3 (by omega) (by omega); omega
  have m13 := mono 1 3 (by omega) (by omega) (by omega)
  have v2 := fun h : j₂ ≤ 5 => mono j₂ 5 p2 h (by omega)
  have w2 := fun h : 6 ≤ j₂ => mono 6 j₂ (by omega) h l2
  have := hle j₂ p2 l2
  omega

/-- `2q`, with 7, 10, 11, 13 forbidden. -/
theorem hist14' (D : Dl 4 J c j₁ j₂ j₃) (hle : ∀ j, 1 ≤ j → j ≤ J → c j ≤ 4)
    (hB : ∀ j, 1 ≤ j → j ≤ J → 4 + c j + j ≠ 7 ∧ 4 + c j + j ≠ 10 ∧ 4 + c j + j ≠ 11 ∧ 4 + c j + j ≠ 13) :
    c 1 = 0 ∧ (c j₂ = 4 ∨ c j₃ = 4) := by
  obtain ⟨mono, p1, p2, p3, l1, l2, l3, n12, n13, n23, r1, r2, c1, c2, c3⟩ := D
  have s3 : 1 ≤ c 3 ∧ c 3 ≤ 2 := by
    have := hB 3 (by omega) (by omega); have := hle 3 (by omega) (by omega); omega
  have u2 := fun h : j₂ ≤ 3 => mono j₂ 3 p2 h (by omega)
  have J5 : 5 ≤ J := by omega
  have m35 := mono 3 5 (by omega) (by omega) (by omega)
  have s5 : c 5 = 3 := by
    have := hB 5 (by omega) (by omega); have := hle 5 (by omega) (by omega); omega
  have m45 := mono 4 5 (by omega) (by omega) (by omega)
  have s4 : c 4 ≤ 1 := by have := hB 4 (by omega) (by omega); omega
  have m24 := mono 2 4 (by omega) (by omega) (by omega)
  have s2 : c 2 = 0 := by have := hB 2 (by omega) (by omega); omega
  have m12 := mono 1 2 (by omega) (by omega) (by omega)
  have u1 := fun h : j₁ ≤ 5 => mono j₁ 5 p1 h (by omega)
  have J6 : 6 ≤ J := by omega
  have m56 := mono 5 6 (by omega) (by omega) (by omega)
  have s6 : c 6 = 4 := by
    have := hB 6 (by omega) (by omega); have := hle 6 (by omega) (by omega); omega
  have v2 := fun h : j₂ ≤ 4 => mono j₂ 4 p2 h (by omega)
  have v3 := fun h : j₃ ≤ 4 => mono j₃ 4 p3 h (by omega)
  have w2 := fun h : 6 ≤ j₂ => mono 6 j₂ (by omega) h l2
  have w3 := fun h : 6 ≤ j₃ => mono 6 j₃ (by omega) h l3
  have := hle j₂ p2 l2
  have := hle j₃ p3 l3
  omega

/-- `2q`, with 7, 12, 13, 14, 17 forbidden: impossible. -/
theorem hist11 (D : Dl 4 J c j₁ j₂ j₃) (hle : ∀ j, 1 ≤ j → j ≤ J → c j ≤ 4)
    (hB : ∀ j, 1 ≤ j → j ≤ J → 4 + c j + j ≠ 7 ∧ 4 + c j + j ≠ 12 ∧ 4 + c j + j ≠ 13 ∧ 4 + c j + j ≠ 14 ∧
      4 + c j + j ≠ 17) : False := by
  obtain ⟨mono, p1, p2, p3, l1, l2, l3, n12, n13, n23, r1, r2, c1, c2, c3⟩ := D
  have s4 : c 4 ≤ 3 := by
    have := hB 4 (by omega) (by omega); have := hle 4 (by omega) (by omega); omega
  have u4 := fun h : j₁ ≤ 4 => mono j₁ 4 p1 h (by omega)
  have J5 : 5 ≤ J := by omega
  have s5 : c 5 ≤ 2 := by
    have := hB 5 (by omega) (by omega); have := hle 5 (by omega) (by omega); omega
  have u5 := fun h : j₁ ≤ 5 => mono j₁ 5 p1 h (by omega)
  have J6 : 6 ≤ J := by omega
  have s6 : c 6 ≤ 1 := by
    have := hB 6 (by omega) (by omega); have := hle 6 (by omega) (by omega); omega
  have u6 := fun h : j₁ ≤ 6 => mono j₁ 6 p1 h (by omega)
  have v6 := fun h : j₂ ≤ 6 => mono j₂ 6 p2 h (by omega)
  have w6 := fun h : j₃ ≤ 6 => mono j₃ 6 p3 h (by omega)
  have J9 : 9 ≤ J := by omega
  have s3 : 1 ≤ c 3 := by have := hB 3 (by omega) (by omega); omega
  have m37 := mono 3 7 (by omega) (by omega) (by omega)
  have s7 : c 7 = 4 := by
    have := hB 7 (by omega) (by omega); have := hle 7 (by omega) (by omega); omega
  have m79 := mono 7 9 (by omega) (by omega) (by omega)
  have := hB 9 (by omega) (by omega)
  have := hle 9 (by omega) (by omega)
  omega

/-- `p₀q` with `c₀ = 4`, and 7, 11, 12, 13, 14 forbidden: impossible for three emitters. -/
theorem hist3_four (D : Dl 3 J c j₁ j₂ j₃) (hle : ∀ j, 1 ≤ j → j ≤ J → c j ≤ 4)
    (hB : ∀ j, 1 ≤ j → j ≤ J → 6 + c j + j ≠ 7 ∧ 6 + c j + j ≠ 11 ∧ 6 + c j + j ≠ 12 ∧ 6 + c j + j ≠ 13 ∧
      6 + c j + j ≠ 14) : False := by
  obtain ⟨mono, p1, p2, p3, l1, l2, l3, n12, n13, n23, r1, r2, c1, c2, c3⟩ := D
  have s1 : 1 ≤ c 1 := by have := hB 1 (by omega) (by omega); omega
  have s3 : c 3 ≤ 1 := by
    have := hB 3 (by omega) (by omega); have := hle 3 (by omega) (by omega); omega
  have u1 := fun h : j₁ ≤ 3 => mono j₁ 3 p1 h (by omega)
  have J4 : 4 ≤ J := by omega
  have m14 := mono 1 4 (by omega) (by omega) (by omega)
  have := hB 4 (by omega) (by omega)
  have := hle 4 (by omega) (by omega)
  omega

/-- `p₀q` with `c₀ = 3`, and 7, 11, 12, 13, 14 forbidden: impossible for three emitters. -/
theorem hist3_three (D : Dl 3 J c j₁ j₂ j₃) (hle : ∀ j, 1 ≤ j → j ≤ J → c j ≤ 4)
    (hB : ∀ j, 1 ≤ j → j ≤ J → 5 + c j + j ≠ 7 ∧ 5 + c j + j ≠ 11 ∧ 5 + c j + j ≠ 12 ∧ 5 + c j + j ≠ 13 ∧
      5 + c j + j ≠ 14) : False := by
  obtain ⟨mono, p1, p2, p3, l1, l2, l3, n12, n13, n23, r1, r2, c1, c2, c3⟩ := D
  have s2 : 1 ≤ c 2 := by have := hB 2 (by omega) (by omega); omega
  have s3 : c 3 ≤ 2 := by
    have := hB 3 (by omega) (by omega); have := hle 3 (by omega) (by omega); omega
  have u1 := fun h : j₁ ≤ 3 => mono j₁ 3 p1 h (by omega)
  have J4 : 4 ≤ J := by omega
  have s4 : c 4 ≤ 1 := by
    have := hB 4 (by omega) (by omega); have := hle 4 (by omega) (by omega); omega
  have u4 := fun h : j₁ ≤ 4 => mono j₁ 4 p1 h (by omega)
  have J5 : 5 ≤ J := by omega
  have m25 := mono 2 5 (by omega) (by omega) (by omega)
  have := hB 5 (by omega) (by omega)
  have := hle 5 (by omega) (by omega)
  omega

/-- `p₀q` with `c₀ = 4`, and 7, 10, 11, 13, 14 forbidden: impossible for three emitters. -/
theorem hist3_four' (D : Dl 3 J c j₁ j₂ j₃) (hle : ∀ j, 1 ≤ j → j ≤ J → c j ≤ 4)
    (hB : ∀ j, 1 ≤ j → j ≤ J → 6 + c j + j ≠ 7 ∧ 6 + c j + j ≠ 10 ∧ 6 + c j + j ≠ 11 ∧ 6 + c j + j ≠ 13 ∧
      6 + c j + j ≠ 14) : False := by
  obtain ⟨mono, p1, p2, p3, l1, l2, l3, n12, n13, n23, r1, r2, c1, c2, c3⟩ := D
  have s1 : 1 ≤ c 1 := by have := hB 1 (by omega) (by omega); omega
  have m13 := mono 1 3 (by omega) (by omega) (by omega)
  have s3 : c 3 = 3 := by
    have := hB 3 (by omega) (by omega); have := hle 3 (by omega) (by omega); omega
  have J3 : J = 3 := by
    by_contra hne
    have m34 := mono 3 4 (by omega) (by omega) (by omega)
    have := hB 4 (by omega) (by omega)
    have := hle 4 (by omega) (by omega)
    omega
  have m23 := mono 2 3 (by omega) (by omega) (by omega)
  have s2 : c 2 ≤ 1 := by have := hB 2 (by omega) (by omega); omega
  have u2 := fun h : j₂ ≤ 2 => mono j₂ 2 p2 h (by omega)
  omega

/-- `p₀q` with `c₀ = 3` and at most three visits of `q`, and 7, 10, 11, 13 forbidden: impossible for three
emitters. -/
theorem hist3_three' (D : Dl 3 J c j₁ j₂ j₃) (hle : ∀ j, 1 ≤ j → j ≤ J → c j ≤ 3)
    (hB : ∀ j, 1 ≤ j → j ≤ J → 5 + c j + j ≠ 7 ∧ 5 + c j + j ≠ 10 ∧ 5 + c j + j ≠ 11 ∧ 5 + c j + j ≠ 13) :
    False := by
  obtain ⟨mono, p1, p2, p3, l1, l2, l3, n12, n13, n23, r1, r2, c1, c2, c3⟩ := D
  have s2 : 1 ≤ c 2 := by have := hB 2 (by omega) (by omega); omega
  have s3 : c 3 ≤ 1 := by
    have := hB 3 (by omega) (by omega); have := hle 3 (by omega) (by omega); omega
  have u1 := fun h : j₁ ≤ 3 => mono j₁ 3 p1 h (by omega)
  have u2 := fun h : j₂ ≤ 3 => mono j₂ 3 p2 h (by omega)
  have J5 : 5 ≤ J := by omega
  have m24 := mono 2 4 (by omega) (by omega) (by omega)
  have s4 : c 4 = 3 := by
    have := hB 4 (by omega) (by omega); have := hle 4 (by omega) (by omega); omega
  have m45 := mono 4 5 (by omega) (by omega) (by omega)
  have := hB 5 (by omega) (by omega)
  have := hle 5 (by omega) (by omega)
  omega

end FactorCounting.Slow

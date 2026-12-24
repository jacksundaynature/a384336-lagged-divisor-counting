import Landing.P9Grid
import Landing.P9Sample

/-!
# Choice of the real parameters

Part of the Lean proof that 9 occurs infinitely often in A124056 (modules P9Fast to P9Final): notes/11_nine.md
of the repository factor-counting-sequence. It uses the lemmas of `Landing.P7Port`, which are adapted from pull
request lefttosolve2/open-math-agents#281431 by @Valdemar1703 (credits there), and those of `Landing.P8Fast` to
`Landing.P8Final`. The comparison of time intervals with sizes of primes and the forced consecutive outputs of a
product of primes come from the argument of @Valdemar1703 for 7.

Given `k ≥ 2` different positive numbers `b i` such that all partial sums `sI b I` are good, we
choose `κ`, `ε₁` and `η`:
* `ε₁` is at most a quarter of every gap `s − φ_v(s)` (slow `v`) and `b i − φ_v(s)`;
* within `(D+1) η` of every `sI b I`, the bounds of `near_all` hold;
* `η` is small compared with the `b i`, their differences, and `4 − sI b univ`.
-/
open Finset

namespace A124056Seven

lemma min'_pos {S : Finset ℝ} (hS : S.Nonempty) (h : ∀ x ∈ S, 0 < x) : 0 < S.min' hS :=
  h _ (S.min'_mem hS)

theorem exists_params {k : ℕ} (hk : 2 ≤ k) (b : Fin k → ℝ) (hb0 : ∀ i, 0 < b i)
    (hbinj : Function.Injective b)
    (hgood : ∀ I : Finset (Fin k), I.Nonempty → Good (sI b I)) (L D : ℕ) :
    ∃ κ ε₁ η : ℝ, 0 < κ ∧ 0 < ε₁ ∧ 0 < η ∧ κ * (D+1) ≤ 1/4 ∧ ε₁ ≤ 1 ∧
      (∀ I : Finset (Fin k), I.Nonempty → ∀ v ∈ Slow (sI b I),
        Phi v (sI b I) + 4*ε₁ ≤ sI b I) ∧
      (∀ i, ∀ v ∈ Icc 3 400, Phi v (sI b univ) < b i → Phi v (sI b univ) + 4*ε₁ ≤ b i) ∧
      (∀ I : Finset (Fin k), I.Nonempty → ∀ u, |u - sI b I| ≤ (D+1)*η → ∀ v ∈ Icc 3 400,
        Phi v u ≤ Phi v (sI b I) + ε₁ ∧ (Fast v (sI b I) → u - κ*|u - sI b I| ≤ Phi v u)) ∧
      (∀ i, (D+3)*η ≤ b i) ∧ (sI b univ + (D+1)*η ≤ 4) ∧
      (∀ i j, i ≠ j → (L+1)*η ≤ |b i - b j|) ∧ (∀ i, 4*ε₁ ≤ b i) := by
  classical
  set κ : ℝ := 1 / (4*(D+1)) with hκdef
  have hκ : 0 < κ := by positivity
  have hκD : κ * (D+1) ≤ 1/4 := by
    rw [hκdef]; field_simp; linarith
  -- ε₁
  set S1 : Finset ℝ := (univ.filter (fun I : Finset (Fin k) => I.Nonempty)).biUnion
    (fun I => (Slow (sI b I)).image (fun v => (sI b I - Phi v (sI b I))/4))
  set S2 : Finset ℝ := (univ : Finset (Fin k)).biUnion (fun i =>
    ((Icc 3 400).filter (fun v => Phi v (sI b univ) < b i)).image
      (fun v => (b i - Phi v (sI b univ))/4))
  set S3 : Finset ℝ := (univ : Finset (Fin k)).image (fun i => b i / 4)
  set Sε : Finset ℝ := insert 1 (S1 ∪ S2 ∪ S3)
  have hSε : Sε.Nonempty := ⟨1, mem_insert_self _ _⟩
  have hSpos : ∀ x ∈ Sε, 0 < x := by
    intro x hx
    rcases mem_insert.mp hx with h|h
    · rw [h]; norm_num
    rcases mem_union.mp h with h|h
    swap
    · obtain ⟨i, -, rfl⟩ := mem_image.mp h
      linarith [hb0 i]
    rcases mem_union.mp h with h|h
    · obtain ⟨I, hI, hx⟩ := mem_biUnion.mp h
      obtain ⟨v, hv, rfl⟩ := mem_image.mp hx
      have := (mem_filter.mp hv).2
      linarith
    · obtain ⟨i, -, hx⟩ := mem_biUnion.mp h
      obtain ⟨v, hv, rfl⟩ := mem_image.mp hx
      have := (mem_filter.mp hv).2
      linarith
  set ε₁ := Sε.min' hSε
  have hε₁ : 0 < ε₁ := min'_pos hSε hSpos
  have hε₁1 : ε₁ ≤ 1 := Sε.min'_le 1 (mem_insert_self _ _)
  have hslow : ∀ I : Finset (Fin k), I.Nonempty → ∀ v ∈ Slow (sI b I),
      Phi v (sI b I) + 4*ε₁ ≤ sI b I := by
    intro I hI v hv
    have : ε₁ ≤ (sI b I - Phi v (sI b I))/4 := Sε.min'_le _ (mem_insert_of_mem (mem_union_left _ (mem_union_left _
      (mem_biUnion.mpr ⟨I, mem_filter.mpr ⟨mem_univ _, hI⟩, mem_image.mpr ⟨v, hv, rfl⟩⟩))))
    linarith
  have hgap : ∀ i, ∀ v ∈ Icc 3 400, Phi v (sI b univ) < b i →
      Phi v (sI b univ) + 4*ε₁ ≤ b i := by
    intro i v hv hlt
    have : ε₁ ≤ (b i - Phi v (sI b univ))/4 := Sε.min'_le _ (mem_insert_of_mem (mem_union_left _ (mem_union_right _
      (mem_biUnion.mpr ⟨i, mem_univ _, mem_image.mpr ⟨v, mem_filter.mpr ⟨hv, hlt⟩, rfl⟩⟩))))
    linarith
  -- δ
  have hnear : ∀ I : Finset (Fin k), ∃ δ > 0, I.Nonempty → ∀ u, |u - sI b I| ≤ δ →
      ∀ v ∈ Icc 3 400, Phi v u ≤ Phi v (sI b I) + ε₁ ∧
        (Fast v (sI b I) → u - κ*|u - sI b I| ≤ Phi v u) := by
    intro I
    by_cases hI : I.Nonempty
    · obtain ⟨δ, hδ, h⟩ := near_all (hgood I hI) hκ hε₁
      exact ⟨δ, hδ, fun _ => h⟩
    · exact ⟨1, one_pos, fun h => absurd h hI⟩
  choose δf hδf hδ using hnear
  set Sδ : Finset ℝ := (univ : Finset (Finset (Fin k))).image δf
  have hSδ : Sδ.Nonempty := ⟨δf ∅, mem_image.mpr ⟨∅, mem_univ _, rfl⟩⟩
  set δ := Sδ.min' hSδ
  have hδpos : 0 < δ := min'_pos hSδ (fun x hx => by
    obtain ⟨I, -, rfl⟩ := mem_image.mp hx; exact hδf I)
  have hδle : ∀ I, δ ≤ δf I := fun I => Sδ.min'_le _ (mem_image.mpr ⟨I, mem_univ _, rfl⟩)
  -- the smallest b and the smallest difference
  have hk0 : 0 < k := by omega
  set Sb : Finset ℝ := (univ : Finset (Fin k)).image b
  have hSb : Sb.Nonempty := ⟨b ⟨0, hk0⟩, mem_image.mpr ⟨_, mem_univ _, rfl⟩⟩
  set bmin := Sb.min' hSb
  have hbmin : 0 < bmin := min'_pos hSb (fun x hx => by
    obtain ⟨i, -, rfl⟩ := mem_image.mp hx; exact hb0 i)
  have hbmin_le : ∀ i, bmin ≤ b i := fun i => Sb.min'_le _ (mem_image.mpr ⟨i, mem_univ _, rfl⟩)
  set Sd : Finset ℝ := (univ : Finset (Fin k)).offDiag.image (fun p => |b p.1 - b p.2|)
  have hk1 : 1 < k := by omega
  have hSd : Sd.Nonempty := ⟨|b (⟨0, hk0⟩ : Fin k) - b (⟨1, hk1⟩ : Fin k)|, mem_image.mpr
    ⟨((⟨0, hk0⟩ : Fin k), (⟨1, hk1⟩ : Fin k)), mem_offDiag.mpr ⟨mem_univ _, mem_univ _,
      fun h => by simp [Fin.ext_iff] at h⟩, rfl⟩⟩
  set dmin := Sd.min' hSd
  have hdmin : 0 < dmin := min'_pos hSd (fun x hx => by
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hx
    obtain ⟨-, -, hne⟩ := mem_offDiag.mp hp
    exact abs_pos.mpr (sub_ne_zero.mpr (fun h => hne (hbinj h))))
  have hdmin_le : ∀ i j, i ≠ j → dmin ≤ |b i - b j| := fun i j hij =>
    Sd.min'_le _ (mem_image.mpr ⟨(i, j), mem_offDiag.mpr ⟨mem_univ _, mem_univ _, hij⟩, rfl⟩)
  have h4 : 0 < 4 - sI b univ := by linarith [(hgood univ ⟨⟨0, hk0⟩, mem_univ _⟩).2.1]
  set η := min (min (δ / (D+1)) (bmin / (D+3))) (min ((4 - sI b univ) / (D+1)) (dmin / (L+1)))
  have hD1 : (0:ℝ) < D + 1 := by positivity
  have hD3 : (0:ℝ) < D + 3 := by positivity
  have hL1 : (0:ℝ) < L + 1 := by positivity
  have hη : 0 < η := by
    apply lt_min (lt_min (by positivity) (by positivity)) (lt_min (by positivity) (by positivity))
  have hη1 : η ≤ δ / (D+1) := (min_le_left _ _).trans (min_le_left _ _)
  have hη2 : η ≤ bmin / (D+3) := (min_le_left _ _).trans (min_le_right _ _)
  have hη3 : η ≤ (4 - sI b univ) / (D+1) := (min_le_right _ _).trans (min_le_left _ _)
  have hη4 : η ≤ dmin / (L+1) := (min_le_right _ _).trans (min_le_right _ _)
  have hb4 : ∀ i, 4*ε₁ ≤ b i := by
    intro i
    have : ε₁ ≤ b i / 4 := Sε.min'_le _ (mem_insert_of_mem (mem_union_right _
      (mem_image.mpr ⟨i, mem_univ _, rfl⟩)))
    linarith
  refine ⟨κ, ε₁, η, hκ, hε₁, hη, hκD, hε₁1, hslow, hgap, ?_, ?_, ?_, ?_, hb4⟩
  · intro I hI u hu v hv
    apply hδ I hI u _ v hv
    have : (D+1)*η ≤ δ := by rw [le_div_iff₀ hD1] at hη1; linarith
    linarith [hδle I]
  · intro i
    have := hbmin_le i
    rw [le_div_iff₀ hD3] at hη2; linarith
  · rw [le_div_iff₀ hD1] at hη3; linarith
  · intro i j hij
    have := hdmin_le i j hij
    rw [le_div_iff₀ hL1] at hη4; linarith

end A124056Seven

import Landing.P10Base
import Landing.P9Params

/-!
# Choice of the real parameters, for a family of sub-products

Part of the Lean proof that 10 occurs infinitely often in A124056 (modules P10Fast to P10Final): notes/12_ten.md
of the repository factor-counting-sequence. It uses the lemmas of `Landing.P7Port`, which are adapted from pull
request lefttosolve2/open-math-agents#281431 by @Valdemar1703 (credits there), and those of `Landing.P8Fast` to
`Landing.P9Final`. The comparison of time intervals with sizes of primes and the forced consecutive outputs of a
product of primes come from the argument of @Valdemar1703 for 7.

As `exists_params` (P9Params), but the points where the limit functions are used are the
partial sums `sI b I` for `I` in a family `F`, and the gaps are taken against all partial sums and
all `b i`:
* `ε₁` is at most a quarter of every gap `s_I − φ_v(s_I)` (`v` slow at `s_I`, `I ∈ F`) and of
  every gap `x − φ_v(s_I)` where `x` is some `b i` or some partial sum and the gap is positive;
* `η` is small compared with the `b i`, their differences, the nonzero differences of partial
  sums, `4 − s_I`, and the radius where the bounds of `near_all` hold.
-/
open Finset

namespace A124056Seven

theorem exists_params' {k : ℕ} (hk : 2 ≤ k) (b : Fin k → ℝ) (hb0 : ∀ i, 0 < b i)
    (hbinj : Function.Injective b) (F : Finset (Finset (Fin k)))
    (hgood : ∀ I ∈ F, Good (sI b I)) (L D : ℕ) :
    ∃ κ ε₁ η : ℝ, 0 < κ ∧ 0 < ε₁ ∧ 0 < η ∧ κ * (D+1) ≤ 1/4 ∧ ε₁ ≤ 1 ∧
      (∀ I ∈ F, ∀ v ∈ Slow (sI b I), Phi v (sI b I) + 4*ε₁ ≤ sI b I) ∧
      (∀ I ∈ F, ∀ v ∈ Icc 3 400, ∀ i, Phi v (sI b I) < b i → Phi v (sI b I) + 4*ε₁ ≤ b i) ∧
      (∀ I ∈ F, ∀ v ∈ Icc 3 400, ∀ J : Finset (Fin k), Phi v (sI b I) < sI b J →
        Phi v (sI b I) + 4*ε₁ ≤ sI b J) ∧
      (∀ I ∈ F, ∀ u, |u - sI b I| ≤ (D+1)*η → ∀ v ∈ Icc 3 400,
        Phi v u ≤ Phi v (sI b I) + ε₁ ∧ (Fast v (sI b I) → u - κ*|u - sI b I| ≤ Phi v u)) ∧
      (∀ i, (D+3)*η ≤ b i) ∧ (∀ I ∈ F, sI b I + (D+1)*η ≤ 4) ∧
      (∀ i j, i ≠ j → (L+1)*η ≤ |b i - b j|) ∧
      (∀ I J : Finset (Fin k), sI b I ≠ sI b J → (D+1)*η ≤ |sI b I - sI b J|) ∧
      (∀ i, 4*ε₁ ≤ b i) := by
  classical
  set κ : ℝ := 1 / (4*(D+1)) with hκdef
  have hκ : 0 < κ := by positivity
  have hκD : κ * (D+1) ≤ 1/4 := by
    rw [hκdef]; field_simp; linarith
  -- the thresholds
  set Th : Finset ℝ := (univ : Finset (Fin k)).image b ∪
    (univ : Finset (Finset (Fin k))).image (sI b) with hThdef
  -- ε₁
  set S1 : Finset ℝ := F.biUnion
    (fun I => (Slow (sI b I)).image (fun v => (sI b I - Phi v (sI b I))/4))
  set S2 : Finset ℝ := F.biUnion (fun I => Th.biUnion (fun x =>
    ((Icc 3 400).filter (fun v => Phi v (sI b I) < x)).image (fun v => (x - Phi v (sI b I))/4)))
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
      have : Phi v (sI b I) < sI b I := by unfold Slow at hv; exact (mem_filter.mp hv).2
      linarith
    · obtain ⟨I, -, hx⟩ := mem_biUnion.mp h
      obtain ⟨y, -, hx⟩ := mem_biUnion.mp hx
      obtain ⟨v, hv, rfl⟩ := mem_image.mp hx
      have := (mem_filter.mp hv).2
      linarith
  set ε₁ := Sε.min' hSε
  have hε₁ : 0 < ε₁ := min'_pos hSε hSpos
  have hε₁1 : ε₁ ≤ 1 := Sε.min'_le 1 (mem_insert_self _ _)
  have hslow : ∀ I ∈ F, ∀ v ∈ Slow (sI b I), Phi v (sI b I) + 4*ε₁ ≤ sI b I := by
    intro I hI v hv
    have : ε₁ ≤ (sI b I - Phi v (sI b I))/4 := Sε.min'_le _ (mem_insert_of_mem
      (mem_union_left _ (mem_union_left _ (mem_biUnion.mpr ⟨I, hI, mem_image.mpr ⟨v, hv, rfl⟩⟩))))
    linarith
  have hgapx : ∀ I ∈ F, ∀ v ∈ Icc 3 400, ∀ x ∈ Th, Phi v (sI b I) < x →
      Phi v (sI b I) + 4*ε₁ ≤ x := by
    intro I hI v hv x hx hlt
    have : ε₁ ≤ (x - Phi v (sI b I))/4 := Sε.min'_le _ (mem_insert_of_mem (mem_union_left _
      (mem_union_right _ (mem_biUnion.mpr ⟨I, hI, mem_biUnion.mpr ⟨x, hx,
        mem_image.mpr ⟨v, mem_filter.mpr ⟨hv, hlt⟩, rfl⟩⟩⟩))))
    linarith
  have hgapb : ∀ I ∈ F, ∀ v ∈ Icc 3 400, ∀ i, Phi v (sI b I) < b i →
      Phi v (sI b I) + 4*ε₁ ≤ b i := fun I hI v hv i =>
    hgapx I hI v hv _ (mem_union_left _ (mem_image.mpr ⟨i, mem_univ _, rfl⟩))
  have hgaps : ∀ I ∈ F, ∀ v ∈ Icc 3 400, ∀ J : Finset (Fin k), Phi v (sI b I) < sI b J →
      Phi v (sI b I) + 4*ε₁ ≤ sI b J := fun I hI v hv J =>
    hgapx I hI v hv _ (mem_union_right _ (mem_image.mpr ⟨J, mem_univ _, rfl⟩))
  -- δ
  have hnear : ∀ I : Finset (Fin k), ∃ δ > 0, I ∈ F → ∀ u, |u - sI b I| ≤ δ →
      ∀ v ∈ Icc 3 400, Phi v u ≤ Phi v (sI b I) + ε₁ ∧
        (Fast v (sI b I) → u - κ*|u - sI b I| ≤ Phi v u) := by
    intro I
    by_cases hI : I ∈ F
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
  -- the smallest b and the smallest differences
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
  set Ss : Finset ℝ := insert 1 ((((univ : Finset (Finset (Fin k))) ×ˢ univ).filter
    (fun p => sI b p.1 ≠ sI b p.2)).image (fun p => |sI b p.1 - sI b p.2|))
  have hSs : Ss.Nonempty := ⟨1, mem_insert_self _ _⟩
  set smin := Ss.min' hSs
  have hsmin : 0 < smin := min'_pos hSs (fun x hx => by
    rcases mem_insert.mp hx with h|h
    · rw [h]; norm_num
    · obtain ⟨p, hp, rfl⟩ := mem_image.mp h
      exact abs_pos.mpr (sub_ne_zero.mpr (mem_filter.mp hp).2))
  have hsmin_le : ∀ I J : Finset (Fin k), sI b I ≠ sI b J → smin ≤ |sI b I - sI b J| :=
    fun I J h => Ss.min'_le _ (mem_insert_of_mem (mem_image.mpr ⟨(I, J),
      mem_filter.mpr ⟨mem_product.mpr ⟨mem_univ _, mem_univ _⟩, h⟩, rfl⟩))
  set S4 : Finset ℝ := insert 1 (F.image (fun I => 4 - sI b I))
  have hS4 : S4.Nonempty := ⟨1, mem_insert_self _ _⟩
  set m4 := S4.min' hS4
  have hm4 : 0 < m4 := min'_pos hS4 (fun x hx => by
    rcases mem_insert.mp hx with h|h
    · rw [h]; norm_num
    · obtain ⟨I, hI, rfl⟩ := mem_image.mp h
      linarith [(hgood I hI).2.1])
  have hm4_le : ∀ I ∈ F, m4 ≤ 4 - sI b I := fun I hI =>
    S4.min'_le _ (mem_insert_of_mem (mem_image.mpr ⟨I, hI, rfl⟩))
  set η := min (min (min (δ / (D+1)) (bmin / (D+3))) (min (m4 / (D+1)) (dmin / (L+1))))
    (smin / (D+1))
  have hD1 : (0:ℝ) < D + 1 := by positivity
  have hD3 : (0:ℝ) < D + 3 := by positivity
  have hL1 : (0:ℝ) < L + 1 := by positivity
  have hη : 0 < η := by
    apply lt_min (lt_min (lt_min (by positivity) (by positivity))
      (lt_min (by positivity) (by positivity))) (by positivity)
  have hη1 : η ≤ δ / (D+1) :=
    (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hη2 : η ≤ bmin / (D+3) :=
    (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have hη3 : η ≤ m4 / (D+1) :=
    (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hη4 : η ≤ dmin / (L+1) :=
    (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hη5 : η ≤ smin / (D+1) := min_le_right _ _
  have hb4 : ∀ i, 4*ε₁ ≤ b i := by
    intro i
    have : ε₁ ≤ b i / 4 := Sε.min'_le _ (mem_insert_of_mem (mem_union_right _
      (mem_image.mpr ⟨i, mem_univ _, rfl⟩)))
    linarith
  refine ⟨κ, ε₁, η, hκ, hε₁, hη, hκD, hε₁1, hslow, hgapb, hgaps, ?_, ?_, ?_, ?_, ?_, hb4⟩
  · intro I hI u hu v hv
    apply hδ I hI u _ v hv
    have : (D+1)*η ≤ δ := by rw [le_div_iff₀ hD1] at hη1; linarith
    linarith [hδle I]
  · intro i
    have := hbmin_le i
    rw [le_div_iff₀ hD3] at hη2; linarith
  · intro I hI
    have := hm4_le I hI
    rw [le_div_iff₀ hD1] at hη3; linarith
  · intro i j hij
    have := hdmin_le i j hij
    rw [le_div_iff₀ hL1] at hη4; linarith
  · intro I J h
    have := hsmin_le I J h
    rw [le_div_iff₀ hD1] at hη5; linarith

end A124056Seven

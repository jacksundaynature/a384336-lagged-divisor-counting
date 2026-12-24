import Landing.P9Limit

/-!
# Good points (notes/11_nine.md, §2, estimate (1))

Part of the Lean proof that 9 occurs infinitely often in A124056 (modules P9Fast to P9Final): notes/11_nine.md
of the repository factor-counting-sequence. It uses the lemmas of `Landing.P7Port`, which are adapted from pull
request lefttosolve2/open-math-agents#281431 by @Valdemar1703 (credits there), and those of `Landing.P8Fast` to
`Landing.P8Final`. The comparison of time intervals with sizes of primes and the forced consecutive outputs of a
product of primes come from the argument of @Valdemar1703 for 7.

A point `t ∈ (0, 4)` is *good* if all `φ_v` with `3 ≤ v ≤ 400` are differentiable at `t`. Almost
every point is good (`Monotone.ae_differentiableAt`). This replaces the density points of the note:
at a good point a fast value `v` (`φ_v(t) = t`) has `φ_v′(t) = 1`, because `u − φ_v(u) ≥ 0` has a
minimum at `t`; so `φ_v(u) ≥ u − κ|u − t|` near `t` (`fast_near`), which is the second half of (1).
The first half (`slow_near`) only needs continuity.
-/
open Filter Topology Set MeasureTheory

namespace A124056Seven

/-- `v` is fast at `t`. -/
def Fast (v : ℕ) (t : ℝ) : Prop := Phi v t = t

/-- A good point. -/
def Good (t : ℝ) : Prop :=
  0 < t ∧ t < 4 ∧ ∀ v ∈ Finset.Icc 3 400, DifferentiableAt ℝ (Phi v) t

lemma ae_good : ∀ᵐ t : ℝ, t ∈ Ioo (0:ℝ) 4 → Good t := by
  have h : ∀ᵐ t : ℝ, ∀ v ∈ Finset.Icc 3 400, DifferentiableAt ℝ (Phi v) t :=
    (Filter.eventually_all_finset _).2 fun v _ => (Phi_mono v).ae_differentiableAt
  filter_upwards [h] with t ht hmem
  exact ⟨hmem.1, hmem.2, ht⟩

lemma fast_near {v : ℕ} (hv : v ∈ Finset.Icc 3 400) {t : ℝ} (ht : Good t) (hf : Fast v t)
    {κ : ℝ} (hκ : 0 < κ) : ∃ δ > 0, ∀ u, |u - t| ≤ δ → u - κ * |u - t| ≤ Phi v u := by
  obtain ⟨h0, h4, hd⟩ := ht
  have hv' := Finset.mem_Icc.mp hv
  have hD := (hd v hv).hasDerivAt
  set D := deriv (Phi v) t
  have hmin : IsLocalMin (fun u => u - Phi v u) t := by
    have : Ioo (0:ℝ) 4 ∈ 𝓝 t := Ioo_mem_nhds h0 h4
    filter_upwards [this] with u hu
    have := Phi_le (v := v) (by omega) hv'.2 hu.1.le hu.2.le
    unfold Fast at hf
    show t - Phi v t ≤ u - Phi v u
    linarith
  have hD1 : 1 - D = 0 := hmin.hasDerivAt_eq_zero ((hasDerivAt_id t).sub hD)
  have hD' : HasDerivAt (Phi v) 1 t := by
    rw [show (1:ℝ) = D by linarith]; exact hD
  obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff.mp (hD'.isLittleO.def hκ)
  refine ⟨ε/2, by linarith, fun u hu => ?_⟩
  have := hb (y := u) (by rw [Real.dist_eq]; linarith)
  simp only [smul_eq_mul, mul_one, Real.norm_eq_abs] at this
  unfold Fast at hf
  rw [hf] at this
  have := neg_abs_le (Phi v u - t - (u - t))
  linarith

lemma slow_near {v : ℕ} (hv : v ∈ Finset.Icc 3 400) {t : ℝ} (ht : Good t) (hs : Phi v t < t) :
    ∃ δ > 0, ∀ u, |u - t| ≤ δ → Phi v u ≤ t - (t - Phi v t)/2 := by
  have hc := (ht.2.2 v hv).continuousAt
  obtain ⟨δ, hδ, hb⟩ := Metric.continuousAt_iff.mp hc ((t - Phi v t)/2) (by linarith)
  refine ⟨δ/2, by linarith, fun u hu => ?_⟩
  have := hb (x := u) (by rw [Real.dist_eq]; linarith)
  rw [Real.dist_eq] at this
  have := le_abs_self (Phi v u - Phi v t)
  linarith

end A124056Seven

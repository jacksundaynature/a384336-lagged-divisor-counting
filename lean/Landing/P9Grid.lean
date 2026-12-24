import Landing.P9Good

/-!
# From the limit functions to counts at finitely many times

Part of the Lean proof that 9 occurs infinitely often in A124056 (modules P9Fast to P9Final): notes/11_nine.md
of the repository factor-counting-sequence. It uses the lemmas of `Landing.P7Port`, which are adapted from pull
request lefttosolve2/open-math-agents#281431 by @Valdemar1703 (credits there), and those of `Landing.P8Fast` to
`Landing.P8Final`. The comparison of time intervals with sizes of primes and the forced consecutive outputs of a
product of primes come from the argument of @Valdemar1703 for 7.

`near_all`: near a good point `s`, every `φ_v` (`3 ≤ v ≤ 400`) is at most `φ_v(s) + ε₁`, and the fast
ones are at least `u − κ|u − s|`. `conv_all`: at finitely many points, `ψ_m` is within `ε₂` of `φ`
for `𝒰`-many `m`. `log_upper`, `log_lower` turn this into bounds on `log₂ C`.
-/
open Filter Topology Set Finset

namespace A124056Seven

lemma fast_ev {v : ℕ} (hv : v ∈ Finset.Icc 3 400) {t : ℝ} (ht : Good t) (hf : Fast v t)
    {κ : ℝ} (hκ : 0 < κ) : ∀ᶠ u in 𝓝 t, u - κ * |u - t| ≤ Phi v u := by
  obtain ⟨δ, hδ, h⟩ := fast_near hv ht hf hκ
  filter_upwards [Metric.closedBall_mem_nhds t hδ] with u hu
  exact h u (by rw [Metric.mem_closedBall, Real.dist_eq] at hu; exact hu)

lemma cont_ev {v : ℕ} (hv : v ∈ Finset.Icc 3 400) {t : ℝ} (ht : Good t) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ u in 𝓝 t, Phi v u ≤ Phi v t + ε := by
  have hc := (ht.2.2 v hv).continuousAt
  filter_upwards [hc.eventually (Iio_mem_nhds (show Phi v t < Phi v t + ε by linarith))]
    with u hu
  exact (Set.mem_Iio.mp hu).le

lemma near_all {s : ℝ} (hs : Good s) {κ ε : ℝ} (hκ : 0 < κ) (hε : 0 < ε) :
    ∃ δ > 0, ∀ u, |u - s| ≤ δ → ∀ v ∈ Finset.Icc 3 400,
      Phi v u ≤ Phi v s + ε ∧ (Fast v s → u - κ * |u - s| ≤ Phi v u) := by
  classical
  have h : ∀ᶠ u in 𝓝 s, ∀ v ∈ Finset.Icc 3 400,
      Phi v u ≤ Phi v s + ε ∧ (Fast v s → u - κ * |u - s| ≤ Phi v u) := by
    rw [Filter.eventually_all_finset]
    intro v hv
    by_cases hf : Fast v s
    · filter_upwards [cont_ev hv hs hε, fast_ev hv hs hf hκ] with u h1 h2
      exact ⟨h1, fun _ => h2⟩
    · filter_upwards [cont_ev hv hs hε] with u h1
      exact ⟨h1, fun h => absurd h hf⟩
  obtain ⟨δ, hδ, hb⟩ := Metric.eventually_nhds_iff.mp h
  refine ⟨δ/2, by linarith, fun u hu => hb ?_⟩
  rw [Real.dist_eq]; linarith

lemma conv_all (X : Finset ℝ) (V : Finset ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ m in (UF : Filter ℕ), ∀ x ∈ X, ∀ v ∈ V, |psi m v x - Phi v x| < ε := by
  rw [Filter.eventually_all_finset]
  intro x _
  rw [Filter.eventually_all_finset]
  intro v _
  have := (tendsto_psi v x).eventually (Metric.ball_mem_nhds (Phi v x) hε)
  filter_upwards [this] with m hm
  rw [Real.dist_eq] at hm
  exact hm

lemma log_upper {m v : ℕ} {x ε : ℝ} (hm : 0 < m) (h : |psi m v x - Phi v x| < ε)
    (h6 : Phi v x + ε < 6) : (Nat.log 2 (C (time m x) v) : ℝ) ≤ (Phi v x + ε) * m := by
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have h1 : psi m v x < Phi v x + ε := by
    have := le_abs_self (psi m v x - Phi v x); linarith
  unfold psi at h1
  rcases le_total 6 ((Nat.log 2 (C (time m x) v) : ℝ) / m) with h6'|h6'
  · rw [min_eq_left h6'] at h1; linarith
  · rw [min_eq_right h6'] at h1
    rw [← div_le_iff₀ hm']; exact h1.le

lemma log_lower {m v : ℕ} {x ε : ℝ} (hm : 0 < m) (h : |psi m v x - Phi v x| < ε) :
    (Phi v x - ε) * m ≤ (Nat.log 2 (C (time m x) v) : ℝ) := by
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have h1 : Phi v x - ε < psi m v x := by
    have := neg_abs_le (psi m v x - Phi v x); linarith
  have h2 : psi m v x ≤ (Nat.log 2 (C (time m x) v) : ℝ) / m := min_le_right _ _
  rw [← le_div_iff₀ hm']; linarith

lemma time_strict {m : ℕ} {x y : ℝ} (hx : 0 ≤ x) (h : x * m + 1 ≤ y * m) :
    time m x < time m y := by
  by_contra! hc
  have h1 := time_upper (m := m) hx
  have h2 := time_spec m y
  have h3 : (Nat.log 2 (C (time m y) 3) : ℝ) ≤ Nat.log 2 (C (time m x) 3) := by
    exact_mod_cast Nat.log_mono_right (C_mono hc 3)
  linarith

end A124056Seven

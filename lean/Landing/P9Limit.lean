import Landing.P9Emitter

/-!
# The limit functions φ_v of notes/11_nine.md, §2

Part of the Lean proof that 9 occurs infinitely often in A124056 (modules P9Fast to P9Final): notes/11_nine.md
of the repository factor-counting-sequence. It uses the lemmas of `Landing.P7Port`, which are adapted from pull
request lefttosolve2/open-math-agents#281431 by @Valdemar1703 (credits there), and those of `Landing.P8Fast` to
`Landing.P8Final`. The comparison of time intervals with sizes of primes and the forced consecutive outputs of a
product of primes come from the argument of @Valdemar1703 for 7.

The scale is `T = 2^m`. *Time x* is the first position `n` with `log₂ C_n(3) ≥ x m`, and
`ψ m v x = log₂ C_n(v) / m` at that position (with `Nat.log`, cut at 6). The limit functions
`Φ v x` are limits along the ultrafilter `hyperfilter ℕ`; so they exist at every `x`, and no
selection theorem is needed. `Φ v` is monotone; `Φ v x ≤ x` (Lemma 2′), and `Φ 3 x = Φ 4 x = x`
(Lemma 3), and `Φ 5 x = x` if 9 is finite (Lemma N1).
-/
open Finset Filter Topology

namespace A124056Seven

/-- The counts of A124056. -/
def C (n v : ℕ) : ℕ := ((List.range n).map a).count v

lemma hC : ∀ n v, C n v = ((List.range n).map a).count v := fun _ _ => rfl

lemma C_mono {n n' : ℕ} (h : n ≤ n') (v : ℕ) : C n v ≤ C n' v := count_mono hC h v

/-! ### From two-parameter bounds to bounds on logarithms -/

lemma half_sqrt {ℓ t q : ℕ} (hq : q = Nat.sqrt ℓ) (ht : 2*q+2 ≤ t) : 2*(ℓ/t) ≤ q := by
  have h1 : ℓ < (q+1)*(q+1) := hq ▸ Nat.lt_succ_sqrt ℓ
  have h2 : ℓ/t*t ≤ ℓ := Nat.div_mul_le_self ℓ t
  by_contra! h
  have : (q+1)*(q+1) ≤ ℓ/t*t := by nlinarith
  omega

lemma sqrt_lower {X Y t0 a b : ℕ}
    (h : ∀ t ≥ t0, ∀ u, 2*u+a ≤ t → 2^((u+b)*t) ≤ X → 2^(u*t) ≤ Y) :
    Nat.log 2 X ≤ Nat.log 2 Y + (b+1)*(2*Nat.sqrt (Nat.log 2 X) + t0 + a + 4) := by
  set ℓ := Nat.log 2 X with hℓ
  set q := Nat.sqrt ℓ with hq
  set t := 2*q + t0 + a + 4 with ht
  have hlt : ℓ < (ℓ/t+1)*t := by
    have := Nat.lt_mul_div_succ ℓ (show 0 < t by omega); rwa [mul_comm] at this
  by_cases hb : ℓ / t ≤ b
  · have : (ℓ/t+1)*t ≤ (b+1)*t := Nat.mul_le_mul_right _ (by omega)
    omega
  push Not at hb
  have hX : X ≠ 0 := by
    intro h0
    rw [h0] at hℓ
    simp at hℓ
    rw [hℓ] at hb
    simp at hb
  have h2 := half_sqrt hq (show 2*q+2 ≤ t by omega)
  have hY := h t (by omega) (ℓ/t - b) (by omega) (by
    rw [show ℓ/t - b + b = ℓ/t by omega]
    exact (Nat.pow_le_pow_right (by decide) (Nat.div_mul_le_self ℓ t)).trans
      (Nat.pow_log_le_self 2 hX))
  have hY0 : Y ≠ 0 := Nat.pos_iff_ne_zero.mp (lt_of_lt_of_le (Nat.two_pow_pos _) hY)
  have hl := (Nat.le_log_iff_pow_le (by decide) hY0).mpr hY
  have : (ℓ/t+1)*t = (ℓ/t - b)*t + (b+1)*t := by
    rw [← add_mul]; congr 1; omega
  omega

lemma sqrt_upper {X Y R : ℕ}
    (h : ∀ s t, 10000 ≤ t → R+20 ≤ t → 1 ≤ s → 2*(s+4*R)+20 ≤ t → X ≤ 2^(s*t) →
      Y ≤ 2^((s+4*R)*t)) :
    Nat.log 2 Y ≤ Nat.log 2 X + (4*R+1)*(2*Nat.sqrt (Nat.log 2 X) + 8*R+10100) := by
  set ℓ := Nat.log 2 X with hℓ
  set q := Nat.sqrt ℓ with hq
  set t := 2*q + 8*R + 10100 with ht
  have hlt : ℓ < (ℓ/t+1)*t := by
    have := Nat.lt_mul_div_succ ℓ (show 0 < t by omega); rwa [mul_comm] at this
  have h2 := half_sqrt hq (show 2*q+2 ≤ t by omega)
  have hY := h (ℓ/t+1) t (by omega) (by omega) (by omega) (by omega)
    ((Nat.lt_pow_succ_log_self (by decide) X).le.trans (Nat.pow_le_pow_right (by decide) hlt))
  have hl : Nat.log 2 Y ≤ (ℓ/t+1+4*R)*t := by
    calc Nat.log 2 Y ≤ Nat.log 2 (2^((ℓ/t+1+4*R)*t)) := Nat.log_mono_right hY
      _ = _ := Nat.log_pow (by decide) _
  have e : (ℓ/t+1+4*R)*t = ℓ/t*t + (4*R+1)*t := by ring
  have := Nat.div_mul_le_self ℓ t
  omega

/-- `O(√ℓ)` is at most `ℓ/d + K`. -/
lemma sqrt_small (A K0 d : ℕ) : ∃ K, ∀ ℓ, A*(2*Nat.sqrt ℓ + K0)*d ≤ ℓ + K := by
  refine ⟨(2*A*d)*(2*A*d) + A*K0*d, fun ℓ => ?_⟩
  have hs := Nat.sqrt_le ℓ
  have e : A*(2*Nat.sqrt ℓ + K0)*d = (2*A*d)*Nat.sqrt ℓ + A*K0*d := by ring
  rw [e]
  rcases le_or_gt (2*A*d) (Nat.sqrt ℓ) with h|h
  · have := Nat.mul_le_mul_right (Nat.sqrt ℓ) h
    omega
  · have := Nat.mul_le_mul_left (2*A*d) h.le
    omega

/-- Lemma 2′ in linear form. -/
lemma upper_lin (R d : ℕ) : ∃ K, ∀ n v, 1 ≤ v → v ≤ R →
    d * Nat.log 2 (C n v) ≤ (d+1) * Nat.log 2 (C n 3) + K := by
  obtain ⟨K, hK⟩ := sqrt_small (4*R+1) (8*R+10100) d
  refine ⟨K, fun n v h1 h2 => ?_⟩
  have hu := sqrt_upper (X := C n 3) (Y := C n v) (R := R)
    (fun s t ht hR hs hs' hx => fixed_upper_gen hC ht hR hs hs' hx v h1 h2)
  have := hK (Nat.log 2 (C n 3))
  have := Nat.mul_le_mul_left d hu
  nlinarith

/-- Lemma 3 in linear form. -/
lemma lower_lin4 (d : ℕ) : ∃ K, ∀ n, d * Nat.log 2 (C n 3) ≤ (d+1) * Nat.log 2 (C n 4) + K := by
  obtain ⟨K, hK⟩ := sqrt_small 11 44 (d+1)
  refine ⟨K, fun n => ?_⟩
  have hl := sqrt_lower (X := C n 3) (Y := C n 4) (t0 := 10) (a := 30) (b := 10)
    (fun t ht u hu h3 => four_fast hC (by omega) hu h3)
  have := hK (Nat.log 2 (C n 3))
  have := Nat.mul_le_mul_left (d+1) hl
  nlinarith

/-- Lemma N1 in linear form. -/
lemma lower_lin5 (h35 : ∀ d, 3 ≤ d → d ≤ 5 → {i : ℕ | a i = d}.Infinite)
    (h7 : {i : ℕ | a i = 7}.Infinite) (h9 : {i : ℕ | a i = 9}.Finite) (d : ℕ) :
    ∃ K, ∀ n, d * Nat.log 2 (C n 3) ≤ (d+1) * Nat.log 2 (C n 5) + K := by
  obtain ⟨t0, ht0⟩ := eventually_atTop.1 (nine_fast hC h35 h7 h9)
  obtain ⟨K, hK⟩ := sqrt_small 31 (t0+84) (d+1)
  refine ⟨K, fun n => ?_⟩
  have hl := sqrt_lower (X := C n 3) (Y := C n 5) (t0 := t0) (a := 80) (b := 30)
    (fun t ht u hu h3 => ht0 t ht u n hu h3)
  have := hK (Nat.log 2 (C n 3))
  have := Nat.mul_le_mul_left (d+1) hl
  nlinarith

/-! ### Time and the functions ψ -/

lemma exists_time (m : ℕ) (x : ℝ) : ∃ n, x * m ≤ (Nat.log 2 (C n 3) : ℝ) := by
  obtain ⟨k, hk⟩ := exists_nat_ge (x * m)
  obtain ⟨n, hn⟩ := (high hC (three_to_five 3 le_rfl (by decide)) (2^k)).exists
  refine ⟨n, hk.trans ?_⟩
  exact_mod_cast (Nat.le_log_iff_pow_le (by decide)
    (Nat.pos_iff_ne_zero.mp (lt_of_lt_of_le (Nat.two_pow_pos _) hn))).mpr hn

open Classical in
/-- Time `x` at scale `m`. -/
noncomputable def time (m : ℕ) (x : ℝ) : ℕ := Nat.find (exists_time m x)

lemma time_spec (m : ℕ) (x : ℝ) : x * m ≤ (Nat.log 2 (C (time m x) 3) : ℝ) := by
  classical
  exact Nat.find_spec (exists_time m x)

lemma time_min {m n : ℕ} {x : ℝ} (h : x * m ≤ (Nat.log 2 (C n 3) : ℝ)) : time m x ≤ n := by
  classical
  exact Nat.find_min' (exists_time m x) h

lemma time_mono (m : ℕ) : Monotone (time m) := fun _ y hxy =>
  time_min ((mul_le_mul_of_nonneg_right hxy (Nat.cast_nonneg m)).trans (time_spec m y))

lemma log_succ_le (n : ℕ) : Nat.log 2 (C (n+1) 3) ≤ Nat.log 2 (C n 3) + 1 := by
  have h : C (n+1) 3 ≤ C n 3 + 1 := by
    rw [add_visit hC]; split <;> omega
  rcases Nat.eq_zero_or_pos (C n 3) with h0|h0
  · rw [h0] at h ⊢
    have : Nat.log 2 (C (n+1) 3) = 0 := Nat.log_eq_zero_iff.mpr (Or.inl (by omega))
    omega
  · calc Nat.log 2 (C (n+1) 3) ≤ Nat.log 2 (C n 3 * 2) := Nat.log_mono_right (by omega)
      _ = _ := Nat.log_mul_base (by decide) (by omega)

lemma time_upper {m : ℕ} {x : ℝ} (hx : 0 ≤ x) :
    (Nat.log 2 (C (time m x) 3) : ℝ) < x * m + 1 := by
  rcases Nat.eq_zero_or_pos (time m x) with h0|h0
  · rw [h0]
    simp [hC]
    positivity
  · obtain ⟨n, hn⟩ : ∃ n, time m x = n+1 := ⟨time m x - 1, by omega⟩
    have hlt : ¬ x * m ≤ (Nat.log 2 (C n 3) : ℝ) := fun h => by
      have := time_min h; omega
    push Not at hlt
    have := log_succ_le n
    rw [hn]
    have : (Nat.log 2 (C (n+1) 3) : ℝ) ≤ Nat.log 2 (C n 3) + 1 := by exact_mod_cast this
    linarith

/-- `ψ m v x = log₂ C_n(v) / m` at time `x`, cut at 6. -/
noncomputable def psi (m v : ℕ) (x : ℝ) : ℝ := min 6 ((Nat.log 2 (C (time m x) v) : ℝ) / m)

lemma psi_mono (m v : ℕ) : Monotone (psi m v) := by
  intro x y hxy
  unfold psi
  apply min_le_min_left
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg m)
  exact_mod_cast Nat.log_mono_right (C_mono (time_mono m hxy) v)

lemma psi_mem (m v : ℕ) (x : ℝ) : psi m v x ∈ Set.Icc (0:ℝ) 6 :=
  ⟨le_min (by norm_num) (by positivity), min_le_left _ _⟩

/-! ### The limits -/

/-- The ultrafilter. -/
noncomputable abbrev UF : Ultrafilter ℕ := Filter.hyperfilter ℕ

/-- The limit function `φ_v`. -/
noncomputable def Phi (v : ℕ) (x : ℝ) : ℝ := limUnder (UF : Filter ℕ) (fun m => psi m v x)

lemma tendsto_psi (v : ℕ) (x : ℝ) :
    Tendsto (fun m => psi m v x) (UF : Filter ℕ) (𝓝 (Phi v x)) := by
  obtain ⟨y, -, hy⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 6)).ultrafilter_le_nhds
    (Ultrafilter.map (fun m => psi m v x) UF)
    (by rw [Ultrafilter.coe_map, Filter.le_principal_iff]
        exact Filter.mem_map.mpr (Filter.univ_mem' (fun m => psi_mem m v x)))
  exact tendsto_nhds_limUnder ⟨y, hy⟩

lemma eventually_UF {p : ℕ → Prop} (h : ∀ᶠ m in atTop, p m) : ∀ᶠ m in (UF : Filter ℕ), p m :=
  Filter.hyperfilter_le_cofinite (Nat.cofinite_eq_atTop ▸ h)

lemma Phi_mono (v : ℕ) : Monotone (Phi v) := fun x y hxy =>
  le_of_tendsto_of_tendsto' (tendsto_psi v x) (tendsto_psi v y) (fun m => psi_mono m v hxy)

lemma Phi_mem (v : ℕ) (x : ℝ) : Phi v x ∈ Set.Icc (0:ℝ) 6 :=
  isClosed_Icc.mem_of_tendsto (tendsto_psi v x) (Filter.Eventually.of_forall (fun m => psi_mem m v x))

/-- Lemma 2′: `φ_v(x) ≤ x`. -/
lemma Phi_le {v : ℕ} (h1 : 1 ≤ v) (h2 : v ≤ 400) {x : ℝ} (hx : 0 ≤ x) (hx4 : x ≤ 4) :
    Phi v x ≤ x := by
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨d, hd⟩ := exists_nat_ge (8 / ε)
  have hdε : 8 ≤ d * ε := by rwa [div_le_iff₀ hε] at hd
  obtain ⟨K, hK⟩ := upper_lin 400 d
  apply le_of_tendsto (tendsto_psi v x)
  apply eventually_UF
  filter_upwards [eventually_ge_atTop (d+K+2)] with m hm
  have hm' : ((d+K+2 : ℕ) : ℝ) ≤ m := by exact_mod_cast hm
  push_cast at hm'
  have hk := hK (time m x) v h1 h2
  have hu := time_upper (m := m) hx
  have hk' : (d:ℝ) * Nat.log 2 (C (time m x) v) ≤ (d+1) * Nat.log 2 (C (time m x) 3) + K := by
    exact_mod_cast hk
  have hmpos : (0:ℝ) < m := by linarith
  unfold psi
  apply (min_le_right _ _).trans
  rw [div_le_iff₀ hmpos]
  have hd0 : (0:ℝ) < d := by
    have : (0:ℝ) < d * ε := by linarith
    exact pos_of_mul_pos_left this hε.le
  have h3 : (d:ℝ) * Nat.log 2 (C (time m x) v) < (d+1) * (x*m+1) + K := by
    have : ((d:ℝ)+1) * Nat.log 2 (C (time m x) 3) < (d+1) * (x*m+1) :=
      mul_lt_mul_of_pos_left hu (by linarith)
    linarith
  have h4 : (d+1) * (x*m+1) + K ≤ d * ((x+ε)*m) := by nlinarith
  have := lt_of_lt_of_le h3 h4
  have := (mul_lt_mul_iff_of_pos_left hd0).mp (by linarith : (d:ℝ) * Nat.log 2 (C (time m x) v) <
    d * ((x+ε)*m))
  linarith

/-- A lower bound for `ψ` from a linear lower bound on logarithms. -/
lemma Phi_ge_of {v : ℕ} (hlin : ∀ d : ℕ, ∃ K, ∀ n,
      d * Nat.log 2 (C n 3) ≤ (d+1) * Nat.log 2 (C n v) + K)
    {x : ℝ} (hx4 : x ≤ 4) : x ≤ Phi v x := by
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨d, hd⟩ := exists_nat_ge (8 / ε)
  have hdε : 8 ≤ d * ε := by rwa [div_le_iff₀ hε] at hd
  have hd0 : (0:ℝ) < d := by
    have : (0:ℝ) < d * ε := by linarith
    exact pos_of_mul_pos_left this hε.le
  obtain ⟨K, hK⟩ := hlin d
  have hl : ∀ᶠ m in (UF : Filter ℕ), x ≤ psi m v x + ε := by
    apply eventually_UF
    filter_upwards [eventually_ge_atTop (K+1)] with m hm
    have hm' : ((K+1 : ℕ) : ℝ) ≤ m := by exact_mod_cast hm
    push_cast at hm'
    have hmpos : (0:ℝ) < m := by linarith
    have hk : (d:ℝ) * Nat.log 2 (C (time m x) 3) ≤ (d+1) * Nat.log 2 (C (time m x) v) + K := by
      exact_mod_cast hK (time m x)
    have hs := time_spec m x
    set y := (Nat.log 2 (C (time m x) v) : ℝ) with hy
    have hy0 : 0 ≤ y := by positivity
    unfold psi
    rw [← hy]
    have hxy : (x - ε) * m ≤ y := by
      by_contra! hc
      have h1 : (d:ℝ) * (x*m) ≤ (d+1) * y + K :=
        le_trans (mul_le_mul_of_nonneg_left hs hd0.le) hk
      have h2 : ((d:ℝ)+1) * y ≤ (d+1) * ((x-ε)*m) :=
        mul_le_mul_of_nonneg_left hc.le (by linarith)
      have h3 : (d:ℝ) * ε * m ≥ 8 * m := by nlinarith
      nlinarith
    rcases le_total 6 (y/m) with h6|h6
    · rw [min_eq_left h6]; linarith
    · rw [min_eq_right h6]
      have : x - ε ≤ y/m := by rw [le_div_iff₀ hmpos]; exact hxy
      linarith
  have := ge_of_tendsto ((tendsto_psi v x).add_const ε) hl
  linarith

lemma Phi_three {x : ℝ} (hx : 0 ≤ x) (hx4 : x ≤ 4) : Phi 3 x = x :=
  le_antisymm (Phi_le (by decide) (by decide) hx hx4)
    (Phi_ge_of (fun d => ⟨0, fun n => by nlinarith⟩) hx4)

lemma Phi_four {x : ℝ} (hx : 0 ≤ x) (hx4 : x ≤ 4) : Phi 4 x = x :=
  le_antisymm (Phi_le (by decide) (by decide) hx hx4) (Phi_ge_of lower_lin4 hx4)

lemma Phi_five (h35 : ∀ d, 3 ≤ d → d ≤ 5 → {i : ℕ | a i = d}.Infinite)
    (h7 : {i : ℕ | a i = 7}.Infinite) (h9 : {i : ℕ | a i = 9}.Finite)
    {x : ℝ} (hx : 0 ≤ x) (hx4 : x ≤ 4) : Phi 5 x = x :=
  le_antisymm (Phi_le (by decide) (by decide) hx hx4) (Phi_ge_of (lower_lin5 h35 h7 h9) hx4)

end A124056Seven

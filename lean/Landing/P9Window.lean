import Landing.P9Prob

/-!
# Windows of primes and their weights

Part of the Lean proof that 9 occurs infinitely often in A124056 (modules P9Fast to P9Final): notes/11_nine.md
of the repository factor-counting-sequence. It uses the lemmas of `Landing.P7Port`, which are adapted from pull
request lefttosolve2/open-math-agents#281431 by @Valdemar1703 (credits there), and those of `Landing.P8Fast` to
`Landing.P8Final`. The comparison of time intervals with sizes of primes and the forced consecutive outputs of a
product of primes come from the argument of @Valdemar1703 for 7.

A window has base `lo` (in units of `log₂ T = m`), `L` levels of width `η`. The level of `p` is
`⌊(log₂ p − lo·m)/(η m)⌋`. A prime of the window has weight `1/(L · #level)`.
-/
open Finset

namespace A124056Seven

/-- A crude Chebyshev bound: `π(2^K) ≥ 2^(K − 4√K − 10)`. -/
lemma pi_lower {K : ℕ} (hK : 1 ≤ K) : 2^(K - (4*Nat.sqrt K + 10)) ≤ (2^K).primeCounting := by
  set q := Nat.sqrt K with hq
  set t := 2*q+5 with ht
  have hlt : K < (K/t+1)*t := by
    have := Nat.lt_mul_div_succ K (show 0 < t by omega); rwa [mul_comm] at this
  by_cases h0 : K/t = 0
  · rw [h0] at hlt
    rw [show K - (4*q+10) = 0 by omega, pow_zero]
    have h2 : Nat.primeCounting 2 ≤ (2^K).primeCounting :=
      Nat.monotone_primeCounting (by
        calc 2 = 2^1 := rfl
          _ ≤ 2^K := Nat.pow_le_pow_right (by decide) hK)
    have : Nat.primeCounting 2 = 1 := by decide
    omega
  · have h2 := half_sqrt hq (show 2*q+2 ≤ t by omega)
    set s := K/t - 1 with hs
    have hst : (s+1)*t ≤ K := by
      rw [show s + 1 = K/t by omega]; exact Nat.div_mul_le_self K t
    have hps := pi_scale (t := t) (s := s) (by omega) (by omega)
    have e : (s+1)*t = s*t + t := by ring
    have hle : K - (4*q+10) ≤ s*t := by
      have : (K/t+1)*t = (s+1)*t + t := by rw [show K/t = s+1 by omega]; ring
      omega
    calc 2^(K - (4*q+10)) ≤ 2^(s*t) := Nat.pow_le_pow_right (by decide) hle
      _ ≤ _ := hps
      _ ≤ _ := Nat.monotone_primeCounting (Nat.pow_le_pow_right (by decide) hst)

/-- Primes in `[2^A, 2^B)`. -/
lemma primes_between (A B : ℕ) :
    (2^(B-1)).primeCounting - 2^A ≤
      #((range (2^B)).filter (fun p => p.Prime ∧ 2^A ≤ p)) := by
  rw [← Nat.primesLE_card_eq_primeCounting]
  have h1 : Nat.primesLE (2^(B-1)) ⊆ (range (2^B)).filter (fun p => p.Prime ∧ 2^A ≤ p) ∪
      range (2^A) := by
    intro p hp
    obtain ⟨hle, hpr⟩ := Nat.mem_primesLE.mp hp
    rcases le_or_gt (2^A) p with h|h
    · apply mem_union_left
      refine mem_filter.mpr ⟨mem_range.mpr ?_, hpr, h⟩
      have : 2^(B-1) < 2^B ∨ B = 0 := by
        rcases Nat.eq_zero_or_pos B with hb|hb
        · right; exact hb
        · left; exact Nat.pow_lt_pow_right (by decide) (by omega)
      rcases this with h'|h'
      · omega
      · subst h'; have := hpr.two_le; simp at hle; omega
    · exact mem_union_right _ (mem_range.mpr h)
  have := (card_le_card h1).trans (card_union_le _ _)
  rw [card_range] at this
  omega

/-- The level of `p`. -/
noncomputable def lev (m : ℕ) (lo η : ℝ) (p : ℕ) : ℕ := ⌊((Nat.log 2 p : ℝ) - lo*m) / (η*m)⌋₊

open Classical in
/-- The window. -/
noncomputable def win (m L : ℕ) (lo η : ℝ) : Finset ℕ :=
  (range (2^⌈(lo + L*η)*m⌉₊)).filter
    (fun p => p.Prime ∧ lo*m ≤ (Nat.log 2 p : ℝ) ∧ lev m lo η p < L)

/-- A level of the window. -/
noncomputable def levset (m L : ℕ) (lo η : ℝ) (l : ℕ) : Finset ℕ :=
  (win m L lo η).filter (fun p => lev m lo η p = l)

/-- The weight of a prime of the window. -/
noncomputable def wt (m L : ℕ) (lo η : ℝ) (p : ℕ) : ℝ :=
  1 / (L * #(levset m L lo η (lev m lo η p)))

section Window
variable {m L : ℕ} {lo η : ℝ}

lemma mem_win {p : ℕ} (hp : p ∈ win m L lo η) :
    p.Prime ∧ lo*m ≤ (Nat.log 2 p : ℝ) ∧ lev m lo η p < L := by
  classical
  unfold win at hp
  exact (mem_filter.mp hp).2

lemma lev_spec (hm : 0 < m) (hη : 0 < η) {p : ℕ} (hp : lo*m ≤ (Nat.log 2 p : ℝ)) :
    (lo + lev m lo η p * η)*m ≤ Nat.log 2 p ∧ (Nat.log 2 p : ℝ) < (lo + (lev m lo η p + 1) * η)*m := by
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have hηm : 0 < η*m := mul_pos hη hm'
  have h0 : 0 ≤ ((Nat.log 2 p : ℝ) - lo*m) / (η*m) := div_nonneg (by linarith) hηm.le
  have h1 := Nat.floor_le h0
  have h2 := Nat.lt_floor_add_one (((Nat.log 2 p : ℝ) - lo*m) / (η*m))
  unfold lev
  set l := ⌊((Nat.log 2 p : ℝ) - lo*m) / (η*m)⌋₊
  rw [le_div_iff₀ hηm] at h1
  rw [div_lt_iff₀ hηm] at h2
  constructor <;> nlinarith

lemma lev_of (hm : 0 < m) (hη : 0 < η) {p l : ℕ}
    (h1 : (lo + l * η)*m ≤ Nat.log 2 p) (h2 : (Nat.log 2 p : ℝ) < (lo + (l + 1) * η)*m) :
    lev m lo η p = l := by
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have hηm : 0 < η*m := mul_pos hη hm'
  unfold lev
  rw [Nat.floor_eq_iff (div_nonneg (by nlinarith) hηm.le)]
  constructor
  · rw [le_div_iff₀ hηm]; nlinarith
  · rw [div_lt_iff₀ hηm]; nlinarith

lemma wt_nonneg (p : ℕ) : 0 ≤ wt m L lo η p := by
  unfold wt; positivity

lemma levset_sum (l : ℕ) : ∑ p ∈ levset m L lo η l, wt m L lo η p ≤ 1 / L := by
  have : ∀ p ∈ levset m L lo η l, wt m L lo η p = 1 / (L * #(levset m L lo η l)) := by
    intro p hp
    unfold wt
    rw [(mem_filter.mp hp).2]
  rw [sum_congr rfl this, sum_const, nsmul_eq_mul]
  rcases Nat.eq_zero_or_pos #(levset m L lo η l) with h|h
  · rw [h]; simp
  · rcases Nat.eq_zero_or_pos L with hL|hL
    · subst hL; simp
    · apply le_of_eq; field_simp

/-- A set of levels has weight at most `#T / L`. -/
lemma wt_levels (T : Finset ℕ) :
    ∑ p ∈ (win m L lo η).filter (fun p => lev m lo η p ∈ T), wt m L lo η p ≤ #T / L := by
  rw [← sum_fiberwise_of_maps_to (g := lev m lo η) (t := T) (fun p hp => (mem_filter.mp hp).2)]
  calc _ ≤ ∑ l ∈ T, (1 / L : ℝ) := by
        apply sum_le_sum
        intro l hl
        have e : ((win m L lo η).filter (fun p => lev m lo η p ∈ T)).filter
            (fun p => lev m lo η p = l) = levset m L lo η l := by
          ext p
          simp only [levset, mem_filter]
          constructor
          · rintro ⟨⟨h1, _⟩, h2⟩; exact ⟨h1, h2⟩
          · rintro ⟨h1, h2⟩; exact ⟨⟨h1, h2 ▸ hl⟩, h2⟩
        rw [e]; exact levset_sum l
    _ = _ := by rw [sum_const, nsmul_eq_mul]; ring

/-- The weights of a window sum to 1 if no level is empty. -/
lemma wt_sum_one (hL : 0 < L) (hne : ∀ l < L, (levset m L lo η l).Nonempty) :
    ∑ p ∈ win m L lo η, wt m L lo η p = 1 := by
  rw [← sum_fiberwise_of_maps_to (g := lev m lo η) (t := range L)
    (fun p hp => mem_range.mpr (mem_win hp).2.2)]
  have : ∀ l ∈ range L, ∑ p ∈ (win m L lo η).filter (fun p => lev m lo η p = l),
      wt m L lo η p = 1 / L := by
    intro l hl
    change ∑ p ∈ levset m L lo η l, wt m L lo η p = 1 / L
    have : ∀ p ∈ levset m L lo η l, wt m L lo η p = 1 / (L * #(levset m L lo η l)) := by
      intro p hp
      unfold wt
      rw [(mem_filter.mp hp).2]
    rw [sum_congr rfl this, sum_const, nsmul_eq_mul]
    have h := (hne l (mem_range.mp hl)).card_pos
    field_simp
  rw [sum_congr rfl this, sum_const, card_range, nsmul_eq_mul]
  field_simp

/-- The level `l` contains the primes in `[2^A, 2^B)`. -/
lemma levset_card (hm : 0 < m) (hη : 0 < η) {l : ℕ} (hl : l < L) :
    #((range (2^⌈(lo + (l+1)*η)*m⌉₊)).filter (fun p => p.Prime ∧ 2^⌈(lo + l*η)*m⌉₊ ≤ p)) ≤
      #(levset m L lo η l) := by
  classical
  apply card_le_card
  intro p hp
  obtain ⟨hp1, hpr, hp2⟩ := mem_filter.mp hp
  have hp1 := mem_range.mp hp1
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have hA : ⌈(lo + l*η)*m⌉₊ ≤ Nat.log 2 p :=
    (Nat.le_log_iff_pow_le (by decide) hpr.ne_zero).mpr hp2
  have hB : Nat.log 2 p < ⌈(lo + (l+1)*η)*m⌉₊ := Nat.log_lt_of_lt_pow hpr.ne_zero hp1
  have hA' : (lo + l*η)*m ≤ Nat.log 2 p := (Nat.ceil_le.mp hA)
  have hB' : (Nat.log 2 p : ℝ) < (lo + (l+1)*η)*m := Nat.lt_ceil.mp hB
  have hlev := lev_of hm hη hA' hB'
  have hLR : ((l:ℝ)+1) ≤ L := by exact_mod_cast hl
  simp only [levset, win, mem_filter]
  refine ⟨⟨mem_range.mpr ?_, hpr, ?_, by omega⟩, hlev⟩
  · apply lt_of_lt_of_le hp1
    apply Nat.pow_le_pow_right (by decide)
    apply Nat.ceil_mono
    nlinarith
  · have : 0 ≤ (l:ℝ) * η * m := by positivity
    nlinarith

/-- `wt p · 2^(log₂ p) ≤ 2^(g+1)`, if each level is wide enough. -/
lemma wt_mul_pow (hm : 0 < m) (hη : 0 < η) (hL : 0 < L) {g : ℕ}
    (hg : ∀ l < L, 4*Nat.sqrt (⌈(lo + (l+1)*η)*m⌉₊ - 1) + 10 ≤ g)
    (hgap : ∀ l < L, ⌈(lo + l*η)*m⌉₊ + g + 3 ≤ ⌈(lo + (l+1)*η)*m⌉₊)
    {p : ℕ} (hp : p ∈ win m L lo η) :
    wt m L lo η p * 2^(Nat.log 2 p) ≤ 2^(g+1) := by
  obtain ⟨hpr, hp1, hp2⟩ := mem_win hp
  set l := lev m lo η p
  set A := ⌈(lo + l*η)*m⌉₊
  set B := ⌈(lo + (l+1)*η)*m⌉₊
  have hgl : 4*Nat.sqrt (B-1)+10 ≤ g := hg l hp2
  have hgap' : A + g + 3 ≤ B := hgap l hp2
  have hc := levset_card (L := L) (lo := lo) hm hη hp2
  have hpb := primes_between A B
  have hpi := pi_lower (K := B - 1) (by omega)
  have hsub : B - 1 - (4*Nat.sqrt (B-1) + 10) ≥ B - 1 - g := by omega
  have h1 : 2^(B-1-g) ≤ 2^(B - 1 - (4*Nat.sqrt (B-1) + 10)) := Nat.pow_le_pow_right (by decide) hsub
  have h2 : 2^A * 2 ≤ 2^(B-1-g) := by
    rw [← pow_succ]; exact Nat.pow_le_pow_right (by decide) (by omega)
  have hcard : 2^(B-2-g) ≤ #(levset m L lo η l) := by
    have : 2^(B-1-g) = 2^(B-2-g) * 2 := by rw [← pow_succ]; congr 1; omega
    have hx : (2^(B-1)).primeCounting - 2^A ≤ #(levset m L lo η l) := hpb.trans hc
    omega
  have hlog : Nat.log 2 p + 1 ≤ B := by
    have := (lev_spec hm hη hp1).2
    have : Nat.log 2 p < B := Nat.lt_ceil.mpr this
    omega
  have hcR : (2:ℝ)^(B-2-g) ≤ #(levset m L lo η l) := by exact_mod_cast hcard
  have hpos : (0:ℝ) < (2:ℝ)^(B-2-g) := by positivity
  have hLR : (1:ℝ) ≤ L := by exact_mod_cast hL
  have hcpos : (0:ℝ) < #(levset m L lo η l) := lt_of_lt_of_le hpos hcR
  unfold wt
  rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
  calc (2:ℝ)^(Nat.log 2 p) ≤ 2^(B-2-g) * 2^(g+1) := by
        rw [← pow_add]; exact pow_le_pow_right₀ (by norm_num) (by omega)
    _ ≤ 2^(g+1) * (L * #(levset m L lo η l)) := by
        rw [mul_comm]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        nlinarith

end Window
end A124056Seven

import Landing.LGen

/-!
# Counter-visit identity for the lag-1 sequences (from `FactorCounting/GenCounter.lean`, unchanged
except the namespace), and the class-map structures of `FactorCounting/ClassS.lean`.
-/

namespace FactorCounting.Lag

variable {g : ℕ → ℕ}

/-- Events of strictly smaller classes dividing `s`. -/
def Eg (g : ℕ → ℕ) (n s : ℕ) : ℕ :=
  ((Finset.range (n + 1)).filter (fun j => g (c g j) ∣ s ∧ g (c g j) ≠ s)).card

lemma Dg_eq_cocc_add_Eg (n s : ℕ) : Dg g n s = cocc g n s + Eg g n s := by
  unfold Dg cocc Eg
  rw [← Finset.card_union_of_disjoint]
  · congr 1; ext j
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_union]
    constructor
    · rintro ⟨h1, h2⟩
      by_cases h : g (c g j) = s
      · exact Or.inl ⟨h1, h⟩
      · exact Or.inr ⟨h1, h2, h⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2, -⟩)
      · exact ⟨h1, h2 ▸ dvd_rfl⟩
      · exact ⟨h1, h2⟩
  · rw [Finset.disjoint_filter]; intro j _ h1 h2; exact h2.2 h1

lemma Dg_zero_le (s : ℕ) : Dg g 0 s ≤ 1 := by
  have := Dg_le (g := g) 0 s; omega

theorem gen_counter_hit_exists {s a N y : ℕ} (haN : a ≤ N) (hy1 : Dg g a s < y)
    (hy2 : y ≤ Dg g N s) : ∃ t, a < t ∧ t ≤ N ∧ g (c g t) ∣ s ∧ Dg g t s = y := by
  classical
  have ex : ∃ k, y ≤ Dg g (a + k) s := ⟨N - a, by rw [show a + (N - a) = N by omega]; exact hy2⟩
  set k := Nat.find ex
  have hk : y ≤ Dg g (a + k) s := Nat.find_spec ex
  have hk0 : k ≠ 0 := by intro h0; rw [h0] at hk; simp at hk; omega
  obtain ⟨k', hk'⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  have hprev : Dg g (a + k') s < y := by
    have := Nat.find_min ex (show k' < k by omega); omega
  have hkN : k ≤ N - a := Nat.find_min' ex (by rw [show a + (N - a) = N by omega]; exact hy2)
  have hstep := Dg_succ (g := g) (a + k') s
  rw [show a + k' + 1 = a + k by omega] at hstep
  have hdv : g (c g (a + k)) ∣ s := by
    by_contra hnd; rw [if_neg hnd] at hstep; omega
  rw [if_pos hdv] at hstep
  exact ⟨a + k, by omega, by omega, hdv, by omega⟩

theorem gen_counter_hit_unique {s t t' : ℕ} (ht : g (c g t) ∣ s) (ht' : g (c g t') ∣ s)
    (hD : Dg g t s = Dg g t' s) : t = t' := by
  by_contra hne
  wlog h : t < t' generalizing t t'
  · exact this ht' ht hD.symm (Ne.symm hne) (by omega)
  rw [Dg_split s h.le] at hD
  have : t' ∈ (Finset.Ico (t + 1) (t' + 1)).filter (fun j => g (c g j) ∣ s) := by
    simp only [Finset.mem_filter, Finset.mem_Ico]; exact ⟨⟨by omega, by omega⟩, ht'⟩
  have := Finset.card_pos.mpr ⟨t', this⟩
  omega

/-- Divisor maps: `g m ∣ m` for `m ≥ 1`. -/
structure DivMap (g : ℕ → ℕ) : Prop where
  dvd : ∀ m, 1 ≤ m → g m ∣ m

lemma DivMap.pos {g : ℕ → ℕ} (hg : DivMap g) (m : ℕ) (hm : 1 ≤ m) : 1 ≤ g m := by
  rcases Nat.eq_zero_or_pos (g m) with h | h
  · have := hg.dvd m hm; rw [h, zero_dvd_iff] at this; omega
  · exact h

lemma DivMap.one {g : ℕ → ℕ} (hg : DivMap g) : g 1 = 1 :=
  Nat.eq_one_of_dvd_one (hg.dvd 1 le_rfl)

/-- **Theorem L(a), δ = 1 (part (i))**: for every divisor map some class is visited infinitely often. -/
def TheoremL1 : Prop :=
  ∀ g : ℕ → ℕ, DivMap g → ∃ s, ∀ N, ∃ n > N, g (c g n) = s

end FactorCounting.Lag

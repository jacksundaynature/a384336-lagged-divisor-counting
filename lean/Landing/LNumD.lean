import Mathlib

/-!
# The prime-factor recursion majorant `Ymaj`

`Ymaj q 0 = 0`, `Ymaj q 1 = 1`, `Ymaj q n = q * ∑_{p ∣ n prime} Ymaj q (n / p)` for `n ≥ 2`.

We prove:
* basic facts (`Ymaj_one`, `Ymaj_eq`, nonnegativity, `1 ≤ Ymaj q n`, `q ≤ Ymaj q n`);
* the proper-divisor inequality `one_add_proper_le`
  (`1 + κ ∑_{d ∣ n, d < n} Y(d) ≤ Y(n)` for `q = 2(1+κ)`);
* the majorant principle `le_majorant` for functions satisfying
  `g n ≤ a + κ ∑_{d proper} g d`;
* low-rank sums `sum_Omega_eq_le`, `sum_Omega_le_le`
  (`∑_{n ≤ X, Ω(n) = r} Y(n)/n ≤ (q ∑_{p ≤ X} 1/p)^r`);
* the pointwise bound `Ymaj_le_pow_mul_factorial` (`Y(n) ≤ q^Ω(n) Ω(n)!`).
-/

namespace FactorCounting.Num

open Finset

noncomputable def Ymaj (q : ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => 1
  | n + 2 => q * ∑ p ∈ (n + 2).primeFactors.attach, Ymaj q ((n + 2) / p.1)
termination_by n => n
decreasing_by
  exact Nat.div_lt_self (by omega) (Nat.prime_of_mem_primeFactors p.2).one_lt

theorem Ymaj_zero (q : ℝ) : Ymaj q 0 = 0 := by rw [Ymaj]

theorem Ymaj_one (q : ℝ) : Ymaj q 1 = 1 := by rw [Ymaj]

theorem Ymaj_eq (q : ℝ) {n : ℕ} (hn : 2 ≤ n) :
    Ymaj q n = q * ∑ p ∈ n.primeFactors, Ymaj q (n / p) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  rw [Ymaj]
  congr 1
  exact Finset.sum_attach _ (fun p => Ymaj q ((k + 2) / p))

lemma div_prime_lt {n p : ℕ} (hn : 2 ≤ n) (hp : p ∈ n.primeFactors) : n / p < n :=
  Nat.div_lt_self (by omega) (Nat.prime_of_mem_primeFactors hp).one_lt

lemma one_le_div_prime {n p : ℕ} (hn : 1 ≤ n) (hp : p ∈ n.primeFactors) : 1 ≤ n / p :=
  Nat.div_pos (Nat.le_of_dvd hn (Nat.dvd_of_mem_primeFactors hp))
    (Nat.prime_of_mem_primeFactors hp).pos

theorem Ymaj_nonneg {q : ℝ} (hq : 0 ≤ q) (n : ℕ) : 0 ≤ Ymaj q n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases (show n = 0 ∨ n = 1 ∨ 2 ≤ n by omega) with rfl | rfl | hn
    · rw [Ymaj_zero]
    · rw [Ymaj_one]; norm_num
    · rw [Ymaj_eq q hn]
      exact mul_nonneg hq (Finset.sum_nonneg fun p hp => ih _ (div_prime_lt hn hp))

theorem one_le_Ymaj {q : ℝ} (hq : 1 ≤ q) {n : ℕ} (hn : 1 ≤ n) : 1 ≤ Ymaj q n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases (show n = 1 ∨ 2 ≤ n by omega) with rfl | hn2
    · rw [Ymaj_one]
    · rw [Ymaj_eq q hn2]
      obtain ⟨p, hp⟩ := Nat.nonempty_primeFactors.mpr (by omega : 1 < n)
      have h1 : 1 ≤ Ymaj q (n / p) := ih _ (div_prime_lt hn2 hp) (one_le_div_prime hn hp)
      have h2 : Ymaj q (n / p) ≤ ∑ p ∈ n.primeFactors, Ymaj q (n / p) :=
        Finset.single_le_sum (f := fun p => Ymaj q (n / p))
          (fun p _ => Ymaj_nonneg (by linarith) _) hp
      nlinarith

theorem le_Ymaj {q : ℝ} (hq : 1 ≤ q) {n : ℕ} (hn : 2 ≤ n) : q ≤ Ymaj q n := by
  rw [Ymaj_eq q hn]
  obtain ⟨p, hp⟩ := Nat.nonempty_primeFactors.mpr (by omega : 1 < n)
  have h1 : 1 ≤ Ymaj q (n / p) := one_le_Ymaj hq (one_le_div_prime (by omega) hp)
  have h2 : Ymaj q (n / p) ≤ ∑ p ∈ n.primeFactors, Ymaj q (n / p) :=
    Finset.single_le_sum (f := fun p => Ymaj q (n / p))
      (fun p _ => Ymaj_nonneg (by linarith) _) hp
  nlinarith

/-! ### (b) proper-divisor inequality -/

lemma mem_divisors_div_of_mem_properDivisors {n d : ℕ} (hd : d ∈ n.properDivisors) :
    ∃ p ∈ n.primeFactors, d ∈ (n / p).divisors := by
  rw [Nat.mem_properDivisors] at hd
  obtain ⟨⟨k, hk⟩, hlt⟩ := hd
  have hk0 : k ≠ 0 := by rintro rfl; simp at hk; omega
  have hk1 : k ≠ 1 := by rintro rfl; simp at hk; omega
  obtain ⟨p, hp, hpk⟩ : ∃ p, p.Prime ∧ p ∣ k := ⟨k.minFac, Nat.minFac_prime hk1, Nat.minFac_dvd k⟩
  obtain ⟨j, hj⟩ := hpk
  have hn : n = p * (d * j) := by rw [hk, hj]; ring
  have hn0 : n ≠ 0 := by omega
  refine ⟨p, Nat.mem_primeFactors.mpr ⟨hp, ⟨d * j, hn⟩, hn0⟩, ?_⟩
  rw [hn, Nat.mul_div_cancel_left _ hp.pos, Nat.mem_divisors]
  refine ⟨dvd_mul_right _ _, ?_⟩
  intro h; rw [h, mul_zero] at hn; exact hn0 hn

lemma sum_biUnion_le_sum {ι α : Type*} [DecidableEq ι] [DecidableEq α] (s : Finset ι)
    (t : ι → Finset α) (f : α → ℝ) (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ s.biUnion t, f x ≤ ∑ i ∈ s, ∑ x ∈ t i, f x := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have h := Finset.sum_union_inter (s₁ := t a) (s₂ := s.biUnion t) (f := f)
    have h0 : 0 ≤ ∑ x ∈ t a ∩ s.biUnion t, f x := Finset.sum_nonneg fun x _ => hf x
    linarith

theorem one_add_proper_le (κ : ℝ) (hκ : 0 ≤ κ) (n : ℕ) (hn : 1 ≤ n) :
    1 + κ * ∑ d ∈ n.properDivisors, Ymaj (2 * (1 + κ)) d ≤ Ymaj (2 * (1 + κ)) n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases (show n = 1 ∨ 2 ≤ n by omega) with rfl | hn2
    · simp [Ymaj_one]
    · have hY : ∀ m, 0 ≤ Ymaj (2 * (1 + κ)) m := Ymaj_nonneg (by linarith)
      have hsub : n.properDivisors ⊆ n.primeFactors.biUnion (fun p => (n / p).divisors) := by
        intro d hd
        obtain ⟨p, hp, hdp⟩ := mem_divisors_div_of_mem_properDivisors hd
        exact Finset.mem_biUnion.mpr ⟨p, hp, hdp⟩
      have h1 : ∑ d ∈ n.properDivisors, Ymaj (2 * (1 + κ)) d ≤
          ∑ p ∈ n.primeFactors, ∑ d ∈ (n / p).divisors, Ymaj (2 * (1 + κ)) d :=
        (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun x _ _ => hY x)).trans
          (sum_biUnion_le_sum _ _ _ hY)
      have h2 : ∀ p ∈ n.primeFactors, κ * ∑ d ∈ (n / p).divisors, Ymaj (2 * (1 + κ)) d ≤
          (1 + κ) * Ymaj (2 * (1 + κ)) (n / p) := by
        intro p hp
        have hm1 := one_le_div_prime (by omega : 1 ≤ n) hp
        have := ih _ (div_prime_lt hn2 hp) hm1
        rw [← Nat.cons_self_properDivisors (by omega : n / p ≠ 0), Finset.sum_cons]
        nlinarith
      have h3 : Ymaj (2 * (1 + κ)) n =
          2 * ((1 + κ) * ∑ p ∈ n.primeFactors, Ymaj (2 * (1 + κ)) (n / p)) := by
        rw [Ymaj_eq _ hn2]; ring
      have h4 : 2 * (1 + κ) ≤ Ymaj (2 * (1 + κ)) n := le_Ymaj (by linarith) hn2
      have h5 : κ * ∑ p ∈ n.primeFactors, ∑ d ∈ (n / p).divisors, Ymaj (2 * (1 + κ)) d ≤
          (1 + κ) * ∑ p ∈ n.primeFactors, Ymaj (2 * (1 + κ)) (n / p) := by
        rw [Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_le_sum h2
      have h6 := mul_le_mul_of_nonneg_left h1 hκ
      linarith

/-! ### (c) majorant -/

theorem le_majorant (g : ℕ → ℝ) (a κ : ℝ) (ha : 0 ≤ a) (hκ : 0 ≤ κ) (_hg : ∀ n, 0 ≤ g n)
    (X : ℕ)
    (hrec : ∀ n, 1 ≤ n → n ≤ X → g n ≤ a + κ * ∑ d ∈ n.properDivisors, g d) :
    ∀ n, 1 ≤ n → n ≤ X → g n ≤ a * Ymaj (2 * (1 + κ)) n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn hnX
    have hsum : ∑ d ∈ n.properDivisors, g d ≤
        ∑ d ∈ n.properDivisors, a * Ymaj (2 * (1 + κ)) d := by
      apply Finset.sum_le_sum
      intro d hd
      have hlt := (Nat.mem_properDivisors.mp hd).2
      exact ih d hlt (Nat.pos_of_mem_properDivisors hd) (by omega)
    have hb := one_add_proper_le κ hκ n hn
    rw [← Finset.mul_sum] at hsum
    have h1 := mul_le_mul_of_nonneg_left hsum hκ
    have h2 := mul_le_mul_of_nonneg_left hb ha
    have h3 := hrec n hn hnX
    nlinarith

/-! ### (d) low-rank sums -/

lemma Omega_mul_prime {p m : ℕ} (hp : p.Prime) (hm : m ≠ 0) :
    (p * m).primeFactorsList.length = m.primeFactorsList.length + 1 := by
  rw [(Nat.perm_primeFactorsList_mul hp.ne_zero hm).length_eq, List.length_append,
    Nat.primeFactorsList_prime hp]
  simp; omega

lemma Omega_div_prime {n p : ℕ} (hn : n ≠ 0) (hp : p ∈ n.primeFactors) :
    n.primeFactorsList.length = (n / p).primeFactorsList.length + 1 := by
  have hpp := Nat.prime_of_mem_primeFactors hp
  have hdvd := Nat.dvd_of_mem_primeFactors hp
  have hm : n / p ≠ 0 := by
    intro h; rw [Nat.div_eq_zero_iff] at h
    rcases h with h | h
    · exact hpp.ne_zero h
    · exact absurd (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hdvd) (by omega)
  conv_lhs => rw [← Nat.mul_div_cancel' hdvd]
  exact Omega_mul_prime hpp hm

lemma Ymaj_div_eq {q : ℝ} {n : ℕ} (hn : 2 ≤ n) :
    Ymaj q n / n = ∑ p ∈ n.primeFactors,
      q * ((1 / (p : ℝ)) * (Ymaj q (n / p) / ((n / p : ℕ) : ℝ))) := by
  rw [Ymaj_eq q hn, Finset.mul_sum, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro p hp
  have hpp := Nat.prime_of_mem_primeFactors hp
  have hdvd := Nat.dvd_of_mem_primeFactors hp
  have hm1 := one_le_div_prime (by omega : 1 ≤ n) hp
  have hcast : (n : ℝ) = (p : ℝ) * ((n / p : ℕ) : ℝ) := by
    rw [← Nat.cast_mul, Nat.mul_div_cancel' hdvd]
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hpp.ne_zero
  have hm0 : ((n / p : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : n / p ≠ 0)
  rw [hcast]
  field_simp

theorem sum_Omega_eq_le (q : ℝ) (hq : 0 ≤ q) (X r : ℕ) :
    ∑ n ∈ (Finset.Icc 1 X).filter (fun n => n.primeFactorsList.length = r), Ymaj q n / n
      ≤ (q * ∑ p ∈ Nat.primesLE X, (1 : ℝ) / p) ^ r := by
  have hY : ∀ m, 0 ≤ Ymaj q m := Ymaj_nonneg hq
  have hF : ∀ m : ℕ, 0 ≤ Ymaj q m / m := fun m => div_nonneg (hY m) (Nat.cast_nonneg m)
  have hH : 0 ≤ ∑ p ∈ Nat.primesLE X, (1 : ℝ) / p :=
    Finset.sum_nonneg fun p _ => div_nonneg zero_le_one (Nat.cast_nonneg p)
  induction r with
  | zero =>
    have hsub : (Finset.Icc 1 X).filter (fun n => n.primeFactorsList.length = 0) ⊆ {1} := by
      intro n hn
      simp only [Finset.mem_filter, Finset.mem_Icc, List.length_eq_zero_iff,
        Nat.primeFactorsList_eq_nil] at hn
      simp only [Finset.mem_singleton]
      omega
    refine (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun x _ _ => hF x)).trans ?_
    simp [Ymaj_one]
  | succ r ih =>
    set S := (Finset.Icc 1 X).filter (fun n => n.primeFactorsList.length = r + 1) with hS
    set T := (Finset.Icc 1 X).filter (fun n => n.primeFactorsList.length = r) with hT
    set P := Nat.primesLE X with hP
    let F : ℕ → ℕ → ℝ := fun p m => q * ((1 / (p : ℝ)) * (Ymaj q m / (m : ℝ)))
    have hFnn : ∀ p m, 0 ≤ F p m := fun p m =>
      mul_nonneg hq (mul_nonneg (div_nonneg zero_le_one (Nat.cast_nonneg p)) (hF m))
    have step1 : ∑ n ∈ S, Ymaj q n / n = ∑ n ∈ S, ∑ p ∈ n.primeFactors, F p (n / p) := by
      apply Finset.sum_congr rfl
      intro n hn
      rw [hS, Finset.mem_filter, Finset.mem_Icc] at hn
      have hn2 : 2 ≤ n := by
        by_contra h
        have : n = 1 := by omega
        subst this; simp at hn
      exact Ymaj_div_eq hn2
    have step2 : ∑ n ∈ S, ∑ p ∈ n.primeFactors, F p (n / p) =
        ∑ p ∈ P, ∑ n ∈ S.filter (fun n => p ∣ n), F p (n / p) := by
      apply Finset.sum_comm'
      intro n p
      simp only [hS, hP, Finset.mem_filter, Finset.mem_Icc, Nat.mem_primeFactors,
        Nat.mem_primesLE]
      constructor
      · rintro ⟨⟨⟨h1, h2⟩, h3⟩, hp, hd, hn0⟩
        exact ⟨⟨⟨⟨h1, h2⟩, h3⟩, hd⟩, (Nat.le_of_dvd (by omega) hd).trans h2, hp⟩
      · rintro ⟨⟨⟨⟨h1, h2⟩, h3⟩, hd⟩, hpX, hp⟩
        exact ⟨⟨⟨h1, h2⟩, h3⟩, hp, hd, by omega⟩
    have step3 : ∀ p ∈ P, ∑ n ∈ S.filter (fun n => p ∣ n), F p (n / p) ≤ ∑ m ∈ T, F p m := by
      intro p hp
      have hpp : p.Prime := (Nat.mem_primesLE.mp hp).2
      rw [← Finset.sum_image (f := F p) (g := fun n => n / p)]
      · apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun x _ _ => hFnn p x)
        intro m hm
        rw [Finset.mem_image] at hm
        obtain ⟨n, hn, rfl⟩ := hm
        simp only [hS, hT, Finset.mem_filter, Finset.mem_Icc] at hn ⊢
        obtain ⟨⟨⟨h1, h2⟩, h3⟩, hd⟩ := hn
        have hpn : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hpp, hd, by omega⟩
        have := Omega_div_prime (by omega) hpn
        refine ⟨⟨one_le_div_prime h1 hpn, (Nat.div_le_self n p).trans h2⟩, by omega⟩
      · intro x hx y hy hxy
        simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hx hy
        have hx' := Nat.div_mul_cancel hx.2
        have hy' := Nat.div_mul_cancel hy.2
        simp only at hxy
        rw [← hx', ← hy', hxy]
    have step4 : ∑ p ∈ P, ∑ m ∈ T, F p m =
        (q * ∑ p ∈ P, (1 : ℝ) / p) * ∑ m ∈ T, Ymaj q m / m := by
      rw [show q * ∑ p ∈ P, (1 : ℝ) / p = ∑ p ∈ P, q * (1 / (p : ℝ)) from
        Finset.mul_sum _ _ _, Finset.sum_mul_sum]
      apply Finset.sum_congr rfl
      intro p _
      apply Finset.sum_congr rfl
      intro m _
      simp only [F]
      ring
    rw [step1, step2]
    calc ∑ p ∈ P, ∑ n ∈ S.filter (fun n => p ∣ n), F p (n / p)
        ≤ ∑ p ∈ P, ∑ m ∈ T, F p m := Finset.sum_le_sum step3
      _ = (q * ∑ p ∈ P, (1 : ℝ) / p) * ∑ m ∈ T, Ymaj q m / m := step4
      _ ≤ (q * ∑ p ∈ P, (1 : ℝ) / p) * (q * ∑ p ∈ P, (1 : ℝ) / p) ^ r :=
          mul_le_mul_of_nonneg_left ih (mul_nonneg hq hH)
      _ = (q * ∑ p ∈ P, (1 : ℝ) / p) ^ (r + 1) := by ring

theorem sum_Omega_le_le (q : ℝ) (hq : 0 ≤ q) (X K : ℕ) :
    ∑ n ∈ (Finset.Icc 1 X).filter (fun n => n.primeFactorsList.length ≤ K), Ymaj q n / n
      ≤ ∑ r ∈ Finset.range (K + 1), (q * ∑ p ∈ Nat.primesLE X, (1 : ℝ) / p) ^ r := by
  have hF : ∀ m : ℕ, 0 ≤ Ymaj q m / m :=
    fun m => div_nonneg (Ymaj_nonneg hq m) (Nat.cast_nonneg m)
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun n => n.primeFactorsList.length)
    (t := Finset.range (K + 1))]
  · apply Finset.sum_le_sum
    intro r _
    refine le_trans ?_ (sum_Omega_eq_le q hq X r)
    apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun x _ _ => hF x)
    intro n hn
    simp only [Finset.mem_filter] at hn ⊢
    exact ⟨hn.1.1, hn.2⟩
  · intro n hn
    simp only [Finset.mem_filter] at hn
    simp only [Finset.mem_range]
    omega

/-! ### (e) pointwise growth -/

theorem Ymaj_le_pow_mul_factorial {q : ℝ} (hq : 1 ≤ q) {n : ℕ} (hn : 1 ≤ n) :
    Ymaj q n ≤ q ^ n.primeFactorsList.length * (n.primeFactorsList.length).factorial := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases (show n = 1 ∨ 2 ≤ n by omega) with rfl | hn2
    · simp [Ymaj_one]
    · obtain ⟨p0, hp0⟩ := Nat.nonempty_primeFactors.mpr (by omega : 1 < n)
      obtain ⟨k, hk⟩ : ∃ k, n.primeFactorsList.length = k + 1 :=
        ⟨_, Omega_div_prime (by omega) hp0⟩
      have hbound : ∀ p ∈ n.primeFactors, Ymaj q (n / p) ≤ q ^ k * (k.factorial : ℝ) := by
        intro p hp
        have h1 := ih _ (div_prime_lt hn2 hp) (one_le_div_prime hn hp)
        have h2 := Omega_div_prime (by omega) hp
        have h3 : (n / p).primeFactorsList.length = k := by omega
        rwa [h3] at h1
      have hcard : (n.primeFactors.card : ℝ) ≤ (k + 1 : ℕ) := by
        rw [← hk]
        exact_mod_cast List.toFinset_card_le _
      have hsum : ∑ p ∈ n.primeFactors, Ymaj q (n / p) ≤
          n.primeFactors.card * (q ^ k * (k.factorial : ℝ)) := by
        have := Finset.sum_le_sum hbound
        simpa [Finset.sum_const, nsmul_eq_mul] using this
      have hpos : 0 ≤ q ^ k * (k.factorial : ℝ) := by positivity
      rw [Ymaj_eq q hn2, hk, Nat.factorial_succ, pow_succ]
      push_cast at hcard ⊢
      have h4 : (n.primeFactors.card : ℝ) * (q ^ k * (k.factorial : ℝ)) ≤
          ((k : ℝ) + 1) * (q ^ k * (k.factorial : ℝ)) := mul_le_mul_of_nonneg_right hcard hpos
      have h5 := mul_le_mul_of_nonneg_left (hsum.trans h4) (by linarith : (0 : ℝ) ≤ q)
      nlinarith

end FactorCounting.Num

import Landing.P9Params

/-!
# Elementary estimates used to choose `m`

Part of the Lean proof that 9 occurs infinitely often in A124056 (modules P9Fast to P9Final): notes/11_nine.md
of the repository factor-counting-sequence. It uses the lemmas of `Landing.P7Port`, which are adapted from pull
request lefttosolve2/open-math-agents#281431 by @Valdemar1703 (credits there), and those of `Landing.P8Fast` to
`Landing.P8Final`. The comparison of time intervals with sizes of primes and the forced consecutive outputs of a
product of primes come from the argument of @Valdemar1703 for 7.

Conversions between `Nat.log 2` and powers of two, ceilings, and the growth of `√m`.
-/
open Finset Filter

namespace A124056Seven

lemma le_pow_of_log {X E : ℕ} (h : (Nat.log 2 X : ℝ) + 1 ≤ E) : X ≤ 2^E := by
  rcases Nat.eq_zero_or_pos X with rfl|hX
  · exact Nat.zero_le _
  have h1 := Nat.lt_pow_succ_log_self (b := 2) (by decide) X
  have h2 : Nat.log 2 X + 1 ≤ E := by exact_mod_cast h
  exact h1.le.trans (Nat.pow_le_pow_right (by decide) h2)

lemma pow_le_of_log {X E : ℕ} (h1 : 1 ≤ E) (h : (E:ℝ) ≤ Nat.log 2 X) : 2^E ≤ X := by
  have h2 : E ≤ Nat.log 2 X := by exact_mod_cast h
  have hX : X ≠ 0 := by
    rintro rfl
    simp at h2; omega
  exact (Nat.pow_le_pow_right (by decide) h2).trans (Nat.pow_log_le_self 2 hX)

lemma ceil_add_le {z w : ℝ} {c : ℕ} (hz : 0 ≤ z) (h : z + c + 1 ≤ w) : ⌈z⌉₊ + c ≤ ⌈w⌉₊ := by
  have h1 := Nat.ceil_lt_add_one hz
  have h2 := Nat.le_ceil w
  have : ((⌈z⌉₊ + c : ℕ) : ℝ) < ⌈w⌉₊ := by push_cast; linarith
  exact_mod_cast this.le

lemma ev_sqrt {c : ℝ} (hc : 0 < c) (A B : ℕ) :
    ∀ᶠ m : ℕ in atTop, (A:ℝ) + B * Nat.sqrt (5*m+5) ≤ c * m := by
  filter_upwards [eventually_ge_atTop (⌈(4*(A + 5*B^2/c + c/4))/(3*c)⌉₊)] with m hm
  set q := Nat.sqrt (5*m+5)
  have hq : (q:ℝ)*q ≤ 5*m+5 := by exact_mod_cast Nat.sqrt_le (5*m+5)
  have hm' : (4*(A + 5*B^2/c + c/4))/(3*c) ≤ m := (Nat.ceil_le.mp hm)
  rw [div_le_iff₀ (by positivity)] at hm'
  have hB : (B:ℝ) * q ≤ 5*B^2/c + c*q*q/20 := by
    have h0 : 0 ≤ (10*B - c*q)^2 := sq_nonneg _
    have : (B:ℝ) * q * (20*c) ≤ (5*B^2/c + c*q*q/20) * (20*c) := by
      field_simp
      nlinarith
    exact le_of_mul_le_mul_right this (by positivity)
  have : c*q*q/20 ≤ c*(5*m+5)/20 := by
    apply div_le_div_of_nonneg_right _ (by norm_num)
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hq hc.le
  nlinarith

/-- The width used for the weights. -/
def gw (m : ℕ) : ℕ := 4 * Nat.sqrt (5*m+5) + 10

lemma ev_gw {c : ℝ} (hc : 0 < c) (A B : ℕ) :
    ∀ᶠ m : ℕ in atTop, (A:ℝ) + B * gw m ≤ c * m := by
  filter_upwards [ev_sqrt hc (A + 10*B) (4*B)] with m hm
  unfold gw; push_cast at hm ⊢; linarith

/-- An upper bound for a count from convergence. -/
lemma C_le_conv {m v E : ℕ} {x ε : ℝ} (hm : 0 < m) (h : |psi m v x - Phi v x| < ε)
    (h6 : Phi v x + ε < 6) (hE : (Phi v x + ε) * m + 1 ≤ E) : C (time m x) v ≤ 2^E :=
  le_pow_of_log (by have := log_upper hm h h6; linarith)

/-- A lower bound for a count from convergence. -/
lemma C_ge_conv {m v E : ℕ} {x ε : ℝ} (hm : 0 < m) (h : |psi m v x - Phi v x| < ε)
    (h1 : 1 ≤ E) (hE : (E:ℝ) ≤ (Phi v x - ε) * m) : 2^E ≤ C (time m x) v :=
  pow_le_of_log h1 (hE.trans (log_lower hm h))

lemma sum_proper_le {v E : ℕ} (hv : v ≤ 400) {c : ℕ → ℕ}
    (h : ∀ d ∈ v.divisors.erase v, c d ≤ 2^E) :
    (∑ d ∈ v.divisors.erase v, c d) + 1 ≤ 2^(E+9) := by
  have h2 : ∑ d ∈ v.divisors.erase v, c d ≤ v * 2^E := by
    calc _ ≤ ∑ _d ∈ v.divisors.erase v, 2^E := sum_le_sum h
      _ = #(v.divisors.erase v) * 2^E := by rw [sum_const, smul_eq_mul]
      _ ≤ v * 2^E := by
          apply Nat.mul_le_mul_right
          exact (card_erase_le).trans (Nat.card_divisors_le_self v)
  have h3 : 1 ≤ 2^E := Nat.one_le_two_pow
  rw [pow_add]
  have : v * 2^E + 1 ≤ 512 * 2^E := by nlinarith
  calc _ ≤ v * 2^E + 1 := by omega
    _ ≤ 512 * 2^E := this
    _ = _ := by ring

lemma prime_big {p : ℕ} {z : ℝ} (hp : p.Prime) (h : z ≤ (Nat.log 2 p : ℝ)) :
    2^⌈z⌉₊ ≤ p := by
  have h1 : ⌈z⌉₊ ≤ Nat.log 2 p := Nat.ceil_le.mpr h
  exact (Nat.pow_le_pow_right (by decide) h1).trans (Nat.pow_log_le_self 2 hp.ne_zero)

lemma levset_ne {m L : ℕ} {lo η : ℝ} (hm : 0 < m) (hη : 0 < η) {g l : ℕ} (hl : l < L)
    (hg : 4*Nat.sqrt (⌈(lo + (l+1)*η)*m⌉₊ - 1) + 10 ≤ g)
    (hgap : ⌈(lo + l*η)*m⌉₊ + g + 3 ≤ ⌈(lo + (l+1)*η)*m⌉₊) :
    (levset m L lo η l).Nonempty := by
  set A := ⌈(lo + l*η)*m⌉₊
  set B := ⌈(lo + (l+1)*η)*m⌉₊
  have hgl : 4*Nat.sqrt (B-1)+10 ≤ g := hg
  have hgap' : A + g + 3 ≤ B := hgap
  have hc := levset_card (L := L) (lo := lo) hm hη hl
  have hpb := primes_between A B
  have hpi := pi_lower (K := B - 1) (by omega)
  have hsub : B - 1 - (4*Nat.sqrt (B-1) + 10) ≥ B - 1 - g := by omega
  have h1 : 2^(B-1-g) ≤ 2^(B - 1 - (4*Nat.sqrt (B-1) + 10)) := Nat.pow_le_pow_right (by decide) hsub
  have h2 : 2^A * 2 ≤ 2^(B-1-g) := by
    rw [← pow_succ]; exact Nat.pow_le_pow_right (by decide) (by omega)
  have hA : 1 ≤ 2^A := Nat.one_le_two_pow
  have hx : (2^(B-1)).primeCounting - 2^A ≤ #(levset m L lo η l) := hpb.trans hc
  apply card_pos.mp
  omega

end A124056Seven

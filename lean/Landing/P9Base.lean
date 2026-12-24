import Landing.P9Fast

/-!
# General tools for notes/11_nine.md

Part of the Lean proof that 9 occurs infinitely often in A124056 (modules P9Fast to P9Final): notes/11_nine.md
of the repository factor-counting-sequence. It uses the lemmas of `Landing.P7Port`, which are adapted from pull
request lefttosolve2/open-math-agents#281431 by @Valdemar1703 (credits there), and those of `Landing.P8Fast` to
`Landing.P8Final`. The comparison of time intervals with sizes of primes and the forced consecutive outputs of a
product of primes come from the argument of @Valdemar1703 for 7.

`fixed_upper_gen`: Lemma 2′ for all values up to `R` (the counts of `1, …, R` are at most a
fixed power of the count of 3). `outputs_cover`: the outputs of a value `v` before `n` cover all
integers of `[1, T]`, `T = ∑_{d ∣ v} c n d`, except at most `∑_{d ∣ v, d < v} c n d + 1`
(the core of Lemma 7 (b) of note 11).
-/
open Finset Filter

namespace A124056Seven

section Counts
variable {c : ℕ → ℕ → ℕ} (hc : ∀ n v, c n v = ((List.range n).map a).count v)
include hc

/-- Lemma 2′ for the values up to `R`. -/
lemma fixed_upper_gen {s n t R : ℕ} (ht : 10000 ≤ t) (hR : R + 20 ≤ t) (hs : 1 ≤ s)
    (hs' : 2*(s+4*R)+20 ≤ t) (hx : c n 3 ≤ 2^(s*t)) :
    ∀ v, 1 ≤ v → v ≤ R → c n v ≤ 2^((s+4*R)*t) := by
  suffices hh : ∀ r ≤ R, ∀ v, 1 ≤ v → v ≤ r → c n v ≤ 2^((s+4*r)*t) from hh R le_rfl
  intro r
  induction r with
  | zero => intros; omega
  | succ r ih =>
    intro hr v hv hv'
    let Y := 2^((s+4*r)*t)
    have hxy : c n 3 ≤ Y := hx.trans
      (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (by omega)))
    have hd : (∑ d ∈ v.divisors.erase v, c n d) ≤ R*Y := by
      have sub : v.divisors.erase v ⊆ Ioc 0 r := by
        intro d hd
        obtain ⟨ene,hd⟩ := mem_erase.mp hd
        have := Nat.le_of_dvd hv (Nat.dvd_of_mem_divisors hd)
        exact mem_Ioc.mpr ⟨Nat.pos_of_mem_divisors hd,by omega⟩
      have := card_le_card sub
      rw [Nat.card_Ioc] at this
      calc
        _ ≤ ∑ _d ∈ v.divisors.erase v, Y := by
          exact sum_le_sum fun d he => ih (by omega) d (mem_Ioc.mp (sub he)).1
            (mem_Ioc.mp (sub he)).2
        _ ≤ _ := by rw [sum_const,smul_eq_mul]; exact Nat.mul_le_mul_right _ (by omega)
    by_cases h : v ≤ 2
    · have h' := at_most_three hc hv h n
      have := Nat.lt_two_pow_self (n:=(s+4*(r+1))*t)
      have := Nat.pow_le_pow_right (show 0 < 2 by decide)
        (show 2 ≤ (s+4*(r+1))*t by nlinarith)
      omega
    have hg := common_gaps hc (r:=0) (by decide) (by omega : 0+2 < v)
      (n:=n) le_rfl (by intros; omega)
    have h2t : R + 2 ≤ 2^t := by have := Nat.lt_two_pow_self (n:=t); omega
    have hy : R*Y + 2*Y ≤ 2^((s+4*r+1)*t) := by
      calc R*Y + 2*Y = (R+2)*Y := by ring
        _ ≤ 2^t * Y := Nat.mul_le_mul_right _ h2t
        _ = _ := by rw [← pow_add]; congr 1; ring
    have hu := reduce_count (by omega : 8 ≤ t) (by omega : 2*(s+4*r+1)+5 ≤ t)
      (show 7 ≤ 2^t by have := Nat.lt_two_pow_self (n:=t); omega) (by omega) (n:=c n v)
      (by change (c n v).primeCounting ≤ c n 3 + _ + 7 at hg
          have : 0 < Y := by unfold Y; positivity
          omega)
    exact hu.le.trans (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (by omega)))

/-- The outputs of `v` before `n` cover all but `∑_{d ∣ v, d < v} c n d + 1` integers of
`[1, ∑_{d ∣ v} c n d]`. -/
lemma outputs_cover {v n : ℕ} (h : 2 < v) (Y : Finset ℕ)
    (hY : ∀ y ∈ Y, 1 ≤ y ∧ y ≤ ∑ d ∈ v.divisors, c n d) :
    ∃ O : Finset ℕ, (∀ y ∈ O, ∃ i, i+1 < n ∧ a i = v ∧ a (i+1) = y) ∧
      #Y ≤ #(Y ∩ O) + (∑ d ∈ v.divisors.erase v, c n d) + 1 := by
  set T := ∑ d ∈ v.divisors, c n d with hT
  let S := (range (n-1)).filter (fun i => a i = v)
  let L := S.image (fun i => a (i+1))
  have hc' : L.card = c (n-1) v := by
    unfold L
    rw [hits hc, card_image_of_injOn]
    intro i hi j hj he
    have e := (mem_filter.mp hi).2
    have f := (mem_filter.mp hj).2
    rcases lt_trichotomy i j with ht|ht|ht
    · exact False.elim ((out_strict hc (by have := later_index h e; omega) ht
        (e.trans f.symm)).ne he)
    · exact ht
    · exact False.elim ((out_strict hc (by have := later_index h f; omega) ht
        (f.trans e.symm)).ne he.symm)
  have et : T = c n v + ∑ d ∈ v.divisors.erase v, c n d :=
    (add_sum_erase _ _ (Nat.mem_divisors_self _ (by omega))).symm
  have hL : L ⊆ Ioc 0 T := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    obtain ⟨hi,e⟩ := mem_filter.mp hi
    have hin := mem_range.mp hi
    refine mem_Ioc.mpr ⟨pos_a _,?_⟩
    rw [outcome hc e]
    exact sum_le_sum fun d _ => count_mono hc (by omega : i+1 ≤ n) d
  have hY' : Y ⊆ Ioc 0 T := fun y hy => mem_Ioc.mpr ⟨(hY y hy).1, (hY y hy).2⟩
  have hcn : c n v ≤ c (n-1) v + 1 := by
    cases n with
    | zero => simp [hc]
    | succ m => rw [show m+1-1 = m by omega, add_visit hc]; split <;> omega
  have h1 := card_sdiff_add_card_inter Y L
  have h2 := card_sdiff_add_card_inter (Ioc 0 T) L
  rw [inter_eq_right.mpr hL, Nat.card_Ioc] at h2
  have h3 : #(Y \ L) ≤ #(Ioc 0 T \ L) := card_le_card (sdiff_subset_sdiff hY' le_rfl)
  refine ⟨L, fun y hy => ?_, by omega⟩
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
  obtain ⟨hi,e⟩ := mem_filter.mp hi
  exact ⟨i, by have := mem_range.mp hi; omega, e, rfl⟩

end Counts
end A124056Seven

import Mathlib.Tactic

/-!
# The outputs at the visits of `2q`: the combinatorial part

`c j` is the number of visits of `q` up to the `j`-th visit of `2q` (`1 ≤ j ≤ J`), and `4 + c j + j` is the
output there. `Hist J c`: `c` is monotone, at most 4, and no output is 7, 10 or 12.
-/

namespace FactorCounting.Seven

structure Hist (J : ℕ) (c : ℕ → ℕ) : Prop where
  mono : ∀ i j, 1 ≤ i → i ≤ j → j ≤ J → c i ≤ c j
  le4 : ∀ j, 1 ≤ j → j ≤ J → c j ≤ 4
  n7 : ∀ j, 1 ≤ j → j ≤ J → 4 + c j + j ≠ 7
  n10 : ∀ j, 1 ≤ j → j ≤ J → 4 + c j + j ≠ 10
  n12 : ∀ j, 1 ≤ j → j ≤ J → 4 + c j + j ≠ 12

variable {J : ℕ} {c : ℕ → ℕ} (H : Hist J c)
include H

/-- 11, 13, 14 forbidden, or 11, 13 forbidden (then 14 is reached only from the output 9 with counter 0, after
the output 7): all outputs are at most 9. -/
theorem Hist.le_nine (n11 : ∀ j, 1 ≤ j → j ≤ J → 4 + c j + j ≠ 11)
    (n13 : ∀ j, 1 ≤ j → j ≤ J → 4 + c j + j ≠ 13) :
    ∀ j, 1 ≤ j → j ≤ J → 4 + c j + j ≤ 9 := by
  intro j h1
  induction j, h1 using Nat.le_induction with
  | base => intro h; have := H.le4 1 le_rfl h; omega
  | succ j h1 ih =>
    intro h
    have a := ih (by omega)
    have b := H.le4 (j + 1) (by omega) h
    have d := H.n10 (j + 1) (by omega) h
    have e := n11 (j + 1) (by omega) h
    have f := H.n12 (j + 1) (by omega) h
    have g := n13 (j + 1) (by omega) h
    by_contra hc
    have hj : j = 5 := by omega
    subst hj
    have k := H.mono 3 5 (by omega) (by omega) (by omega)
    have l := H.n7 3 (by omega) (by omega)
    omega

/-- 13, 14 forbidden: all outputs are at most 11. -/
theorem Hist.le_eleven (n13 : ∀ j, 1 ≤ j → j ≤ J → 4 + c j + j ≠ 13)
    (n14 : ∀ j, 1 ≤ j → j ≤ J → 4 + c j + j ≠ 14) :
    ∀ j, 1 ≤ j → j ≤ J → 4 + c j + j ≤ 11 := by
  intro j h1
  induction j, h1 using Nat.le_induction with
  | base => intro h; have := H.le4 1 le_rfl h; omega
  | succ j h1 ih =>
    intro h
    have a := ih (by omega)
    have a' := H.n10 j h1 (by omega)
    have b := H.le4 (j + 1) (by omega) h
    have f := H.n12 (j + 1) (by omega) h
    have g := n13 (j + 1) (by omega) h
    have g' := n14 (j + 1) (by omega) h
    by_contra hc
    have hj : 6 ≤ j := by omega
    have k := H.mono 3 5 (by omega) (by omega) (by omega)
    have k' := H.mono 5 j (by omega) (by omega) (by omega)
    have l := H.n7 3 (by omega) (by omega)
    have l' := H.n10 5 (by omega) (by omega)
    omega

/-- 11, 14 forbidden: an output greater than 9 occurs only at the fifth visit. -/
theorem Hist.five (n11 : ∀ j, 1 ≤ j → j ≤ J → 4 + c j + j ≠ 11)
    (n14 : ∀ j, 1 ≤ j → j ≤ J → 4 + c j + j ≠ 14) :
    ∀ j, 1 ≤ j → j ≤ J → 4 + c j + j ≤ 9 ∨ j = 5 ∧ c j = 4 := by
  intro j h1
  induction j, h1 using Nat.le_induction with
  | base => intro h; have := H.le4 1 le_rfl h; omega
  | succ j h1 ih =>
    intro h
    have a := ih (by omega)
    have b := H.le4 (j + 1) (by omega) h
    have m := H.mono j (j + 1) h1 (by omega) h
    have d := H.n10 (j + 1) (by omega) h
    have e := n11 (j + 1) (by omega) h
    have f := H.n12 (j + 1) (by omega) h
    have g' := n14 (j + 1) (by omega) h
    by_contra hc
    have hj : j = 5 := by omega
    subst hj
    have k := H.mono 3 5 (by omega) (by omega) (by omega)
    have l := H.n7 3 (by omega) (by omega)
    omega

end FactorCounting.Seven

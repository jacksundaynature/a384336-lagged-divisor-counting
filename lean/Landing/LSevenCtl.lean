import Landing.LSevenHist

/-!
# Checks for the combinatorial part

`Model F J c`: `c` is monotone and at most 4 on `1, …, J`, no output `4 + c j + j` is in `F`, and some visit
`j ≥ 3` has `c j ≥ 3` (this holds if there are three emitters). For `F = {7, 10, 11, 12, 13}` there is no model.
This is the case of the theorem in which 11 and 13 are finite; 14 may be infinite. If 7, 10 or 12 is removed from
`F`, there is a model. So this argument needs each of the three values. This does not say that the theorem is false
for two of them.
-/

namespace FactorCounting.Seven

def Model (F : List ℕ) (J : ℕ) (c : ℕ → ℕ) : Prop :=
  (∀ i j, 1 ≤ i → i ≤ j → j ≤ J → c i ≤ c j) ∧ (∀ j, 1 ≤ j → j ≤ J → c j ≤ 4) ∧
    (∀ j, 1 ≤ j → j ≤ J → 4 + c j + j ∉ F) ∧ ∃ j, 3 ≤ j ∧ j ≤ J ∧ 3 ≤ c j

theorem no_model (J : ℕ) (c : ℕ → ℕ) : ¬ Model [7, 10, 11, 12, 13] J c := by
  rintro ⟨h1, h2, h3, j, h4, h5, h6⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at h3
  have H : Hist J c := ⟨h1, h2, fun j a b => (h3 j a b).1, fun j a b => (h3 j a b).2.1,
    fun j a b => (h3 j a b).2.2.2.1⟩
  have := H.le_nine (fun j a b => (h3 j a b).2.2.1) (fun j a b => (h3 j a b).2.2.2.2) j (by omega) h5
  omega

/-- 7 allowed: the outputs 5, 6, 7, 8, 9, 14. -/
theorem model_without_7 : Model [10, 11, 12, 13] 6 (fun j => if j ≤ 5 then 0 else 4) := by
  refine ⟨fun i j _ _ _ => ?_, fun j _ _ => ?_, fun j _ _ => ?_, 6, by simp⟩ <;>
    simp only [List.mem_cons, List.not_mem_nil, or_false] <;> split_ifs <;> omega

/-- 10 allowed: the outputs 8, 9, 10. -/
theorem model_without_10 : Model [7, 11, 12, 13] 3 (fun _ => 3) := by
  refine ⟨fun i j _ _ _ => le_rfl, fun j _ _ => by dsimp only; omega, fun j _ _ => ?_, 3, by simp⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false]; omega

/-- 12 allowed: the outputs 5, 8, 9, 12. -/
theorem model_without_12 : Model [7, 10, 11, 13] 4 (fun j => if j ≤ 1 then 0 else if j ≤ 3 then 2 else 4) := by
  refine ⟨fun i j _ _ _ => ?_, fun j _ _ => ?_, fun j _ _ => ?_, 4, by simp⟩ <;>
    simp only [List.mem_cons, List.not_mem_nil, or_false] <;> split_ifs <;> omega

end FactorCounting.Seven

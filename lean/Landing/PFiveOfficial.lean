import Landing.PFive
import FactorCounting.Bridge

/-! The value 5 occurs infinitely often in A124056, stated for the Left to Solve definition `OMA.S_mo_376929.F`. -/

namespace FactorCounting.Parent

theorem five_infinite_official : {n : ℕ | OMA.S_mo_376929.F n = 5}.Infinite := by
  rw [← FactorCounting.F_eq_official]
  exact five_infinite

end FactorCounting.Parent

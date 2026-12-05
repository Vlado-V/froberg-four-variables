module

public import FrobergFour.Mixed.PfaffianCaseLayouts
public import FrobergFour.Mixed.PfaffianSignedLayout

/-! The shift-balance identity of the Hilbert resolution for both layouts of Appendix B. -/

@[expose] public section

namespace FrobergFourMixed

open Finset PfaffianHomogeneity
open scoped BigOperators

theorem SignedPfaffianLayout.degree_balance {r n : ℕ} {d : ℕ → ℕ}
    (L : SignedPfaffianLayout r n d) :
    (∑ i : OddIndex L.Order, (((2*n:ℕ):ℤ)-2*(L.degrees i:ℤ))) = (2*n:ℕ) := by
  have hi (i : OddIndex L.Order) : ((2*n:ℕ):ℤ)-2*(L.degrees i:ℤ) = 2*L.weight (L.indexEquiv i) := by
    have hh := L.weight_eq_shift (L.indexEquiv i)
    unfold SignedPfaffianLayout.degrees
    push_cast
    omega
  calc
    _ = ∑ i : OddIndex L.Order, 2*L.weight (L.indexEquiv i) := Finset.sum_congr rfl (fun i _ => hi i)
    _ = _ := by rw [← Finset.mul_sum, Equiv.sum_comp, L.sum_weights, Nat.cast_mul, Nat.cast_ofNat]

theorem PositivePfaffianCase.degree_balance {r t k : ℕ} {d : ℕ → ℕ}
    (h : PositivePfaffianCase r t k d) :
    (∑ i : OddIndex (positiveCaseOrder t k d), (((2*pfaffianHalf t+1:ℕ):ℤ)-2*(h.generatorDegree i:ℤ))) =
      (2*pfaffianHalf t+1:ℕ) := by
  push_cast
  change (∑ i, positiveLayoutWeight (pfaffianHalf t) (fun j : Fin k => d j.val) (h.vertexEquiv i)) = _
  rw [Equiv.sum_comp]
  exact h.weight_total

end FrobergFourMixed

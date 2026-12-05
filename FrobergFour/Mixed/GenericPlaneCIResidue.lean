module

public import FrobergFour.Mixed.BinaryCIResidue
public import FrobergFour.Mixed.GenericCoordinateSection

/-! The binary restrictions of the generic plane complete intersection are coprime. -/

@[expose] public section

noncomputable section

open scoped BigOperators

namespace FrobergFourMixed

open MvPolynomial

/-- The coordinate reductions of the two independent generic ternary forms are
nonzero and relatively prime. -/
theorem genericPlaneCI_binaryRestrictions (d : Fin 2 → ℕ) (hd : ∀ i, 0 < d i) :
    let K := GenericField 3 d
    let f := coefficientForms K 3 d (genericCoefficients 3 d)
    coordinateSection 2 (f 0).val ≠ 0 ∧ coordinateSection 2 (f 1).val ≠ 0 ∧
      IsRelPrime (coordinateSection 2 (f 0).val) (coordinateSection 2 (f 1).val) := by
  let K := GenericField 3 d
  let f := coefficientForms K 3 d (genericCoefficients 3 d)
  let F := fun i => coordinateSectionForms 2 (d i) (f i)
  let T := (∑ i, (d i - 1)) + 1
  have hzero : hilbertFunction K 2 (degreeIdeal K 2 d F) T = 0 :=
    (hilbertFunction_adjoin_coordinate_eq_zero_iff f T).mp
      (genericHilbertFunction_adjoin_coordinate_zero (n := 2) (by decide) d)
  have hI : degreeIdeal K 2 d F = Ideal.span {(F 0).val, (F 1).val} := by
    unfold degreeIdeal
    congr 1
    ext x
    simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff, Fin.exists_fin_two]
    exact or_congr eq_comm eq_comm
  rw [hI] at hzero
  exact binaryCI_coprime_of_hilbert_zero (F 0) (F 1) (hd 0) (hd 1) hzero

end FrobergFourMixed

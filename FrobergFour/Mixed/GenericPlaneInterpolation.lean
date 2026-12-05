module

public import FrobergFour.Mixed.GenericChartCoefficients
public import FrobergFour.Mixed.GenericPlaneCIResidue
public import FrobergFour.Mixed.AffineChart
public import FrobergFour.Mixed.SectionInterpolation

/-! The two-equation plane complete intersection with its actual independent
coefficients has a finite point field on its homogeneous chart. -/

@[expose] public section

namespace FrobergFourMixed

open FrobergFour.Mixed

/-- Transfer the affine point field to the degree-zero chart of the same pair. -/
theorem planeCIChart_isField_of_affine {K : Type*} [Field K] {a b : ℕ}
    (f : Forms K 3 a) (g : Forms K 3 b)
    (h : IsField (Poly K 2 ⧸ (planeCIIdeal f g).map (coordinateAtOne 2).toRingHom)) :
    IsField (PlaneCIChart f g) :=
  ((awayEquivAffineSection (planeCIGrade f g) (planeCISection_mem f g)).trans
    (coordinateAtOneReductionEquiv 2 (planeCIIdeal f g)).toRingEquiv).toMulEquiv.isField h

theorem planeCIIdeal_genericPointIdeal (d : Fin 2 → ℕ) :
    let F := GenericField 3 d
    let f := coefficientForms F 3 d (genericCoefficients 3 d)
    planeCIIdeal (f 0) (f 1) = genericPointIdeal d := by
  dsimp only
  unfold planeCIIdeal genericPointIdeal degreeIdeal
  congr 1
  ext x
  simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff, Fin.exists_fin_two]
  exact or_congr eq_comm eq_comm

/-- The generic ternary pair supplies the field hypothesis for the
full-interpolation variation of the exceptional and signed two-positive branches. -/
theorem genericPlaneCI_chart_isField (d : Fin 2 → ℕ) (hd : ∀ i, 0 < d i) :
    let F := GenericField 3 d
    let f := coefficientForms F 3 d (genericCoefficients 3 d)
    IsField (PlaneCIChart (f 0) (f 1)) := by
  let F := GenericField 3 d
  let f := coefficientForms F 3 d (genericCoefficients 3 d)
  let I := planeCIIdeal (f 0) (f 1)
  have hI : I = genericPointIdeal d := planeCIIdeal_genericPointIdeal d
  apply planeCIChart_isField_of_affine
  change IsField (Poly F 2 ⧸ I.map (coordinateAtOne (K := F) 2).toRingHom)
  rw [hI]
  exact genericDehomogeneousQuotient_isField d hd

end FrobergFourMixed

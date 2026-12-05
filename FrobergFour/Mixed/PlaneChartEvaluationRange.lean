module

public import FrobergFour.Mixed.TensorPlaneChart

@[expose] public section

noncomputable section

namespace FrobergFour.Mixed

open FrobergFourMixed

attribute [local instance] MvPolynomial.gradedAlgebra homogeneousAwayAlgebra

variable {K : Type*} [Field K] {a b : ℕ} (f : Forms K 3 a) (g : Forms K 3 b)

/-- Polynomial evaluation on the affine chart factors through the homogeneous
piece of the plane complete intersection. -/
theorem planeCIChartEval_on_forms (v : ℕ) :
    (planeCIChartEval f g).toLinearMap.comp (Forms K 3 v).subtype =
      (dehomogenize (planeCIGrade f g) (planeCISection_mem f g) v).comp
        (quotientGradeMap (Forms K 3) (planeCIIdeal f g) v) := by
  apply LinearMap.ext
  intro p
  exact chartEvalAlgHom_homogeneous (planeCIGrade f g) (planeCISection_mem f g)
    (quotientGradeMap (Forms K 3) (planeCIIdeal f g) v p)

/-- Degree `v` polynomials evaluate onto the whole degree `v` filtration
piece of the chart. -/
theorem planeCIChartEval_range (v : ℕ) :
    ((planeCIChartEval f g).toLinearMap.comp (Forms K 3 v).subtype).range =
      planeCIPiece f g (v : ℤ) := by
  rw [planeCIChartEval_on_forms, LinearMap.range_comp,
    LinearMap.range_eq_top.mpr (quotientGradeMap_surjective (Forms K 3) (planeCIIdeal f g) v),
    Submodule.map_top]
  exact (dehomogeneousPiece_nat (planeCIGrade f g) (planeCISection_mem f g) v).symm

end FrobergFour.Mixed

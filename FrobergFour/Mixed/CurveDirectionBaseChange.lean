module

public import FrobergFour.Mixed.CurveMultiplicationCoordinates
public import FrobergFour.Mixed.CurveDirectionDefect

/-! Contraction defects computed on the fixed curve and on its two coefficient-field extensions. -/

@[expose] public section

noncomputable section

namespace FrobergFour.Mixed

open FrobergFourMixed Module Matrix
open scoped BigOperators

attribute [local instance] MvPolynomial.gradedAlgebra principalQuotientGradedAlgebra

variable {H K E : Type*} [Field H] [Field K] [Field E] [Algebra H K] [Algebra K E]
    [Algebra H E] [IsScalarTower H K E]

/-- A product matrix descended to H and then mapped to K imposes the same number of
constraints on a point over E computed in either field of projective coordinates. -/
theorem pointConstraintMatrix_rank_scalarTower {rows cols idx : Type*}
    [Fintype rows] [Fintype cols] [Fintype idx] (T : idx → Matrix rows cols H)
    (p : cols → E) :
    (pointConstraintMatrix (fun i => (T i).map (algebraMap H K)) p).rank =
      (pointConstraintMatrix T p).rank := by
  rw [← FrobergFourMixed.matrix_rank_map_fieldHom (algebraMap (IntermediateField.adjoin K (Set.range p)) E),
    ← FrobergFourMixed.matrix_rank_map_fieldHom (algebraMap (IntermediateField.adjoin H (Set.range p)) E),
    pointConstraintMatrix_map, pointConstraintMatrix_map]
  congr 2
  funext i
  ext j k
  simp only [Matrix.map_apply,← IsScalarTower.algebraMap_apply H K E]

/-- Moving forms of degree e use the complementary pieces in degree t−e for the cofactor.
Their total defect is the sum of the defects for the functional on the extended curve,
in multiplication tables over the fixed field. -/
theorem principalDirectionDefect_eq_fixed {a n t : ℕ} (f : Forms H n a) {I : Type*} [Fintype I]
    (e : I → ℕ) (he : ∀ i, e i ≤ t)
    (p : Fin (finrank H (principalGrade f t)) → E) :
    let C := principalGradedMultiplicationCoordinates K f
    let G := principalGrade (homogeneousCoefficientMap K n a f)
    gradedDirectionDefect G (fun i => Nat.add_sub_of_le (he i)) (fun i => C.basis (e i))
      (fun i => C.basis (t-e i)) (C.basis t) p =
      ∑ i, (C.dim (t-e i) - (pointConstraintMatrix (C.table (e i) t (he i)) p).rank) := by
  intro C G
  unfold gradedDirectionDefect
  apply Finset.sum_congr rfl
  intro i _
  rw [Fintype.card_fin, ← C.table_map (e i) t (he i)]
  exact congrArg (fun q => C.dim (t-e i) - q) (pointConstraintMatrix_rank_scalarTower (K := K) _ p)

end FrobergFour.Mixed

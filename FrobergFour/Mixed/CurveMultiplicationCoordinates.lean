module

public import FrobergFour.Mixed.CurveBasisBaseChange
public import FrobergFour.Mixed.CurveIncidenceGraded

/-! Multiplication coordinates and independent families for the incidence
argument on a principal homogeneous quotient. -/

@[expose] public section

noncomputable section

namespace FrobergFour.Mixed

open FrobergFourMixed (Forms)
open Module

attribute [local instance] MvPolynomial.gradedAlgebra principalQuotientGradedAlgebra

variable {H : Type*} [Field H] {n a : ℕ}

instance principalGradeFinite (f : Forms H n a) (i : ℕ) :
    Module.Finite H (principalGrade f i) :=
  Module.Finite.of_surjective _ (quotientGradeMap_surjective (Forms H n) (Ideal.span {f.val}) i)

variable (E : Type*) [Field E] [Algebra H E]

private theorem gradedBilinearProduct_apply_eq_gradedMultiplyAt
    {F A : Type*} [Field F] [CommRing A] [Algebra F A]
    (G : ℕ → Submodule F A) [GradedAlgebra G] {d c t : ℕ} (h : d + c = t)
    (x : G d) (y : G c) : gradedBilinearProduct G h x y = gradedMultiplyAt G x h y := by
  subst t
  rfl

/-- Start with finite bases of the curve over its fixed coefficient field and
lift them along the extension, keeping their product tables over the fixed field. -/
def principalGradedMultiplicationCoordinates (f : Forms H n a) :
    GradedMultiplicationCoordinates (principalGrade (homogeneousCoefficientMap E n a f)) H where
  dim i := finrank H (principalGrade f i)
  basis i := principalGradeBasis E f (Module.finBasis H (principalGrade f i))
  table i t hit :=
    basisMultiplicationTable (gradedBilinearProduct (principalGrade f) (Nat.add_sub_of_le hit))
      (Module.finBasis H (principalGrade f i))
      (Module.finBasis H (principalGrade f (t - i)))
      (Module.finBasis H (principalGrade f t))
  table_map i t hit := by
    funext j
    ext k l
    simp only [Matrix.map_apply, basisMultiplicationTable,
      gradedBilinearProduct_apply_eq_gradedMultiplyAt, principalGradeBasis_product_repr]

section GenericFamily

variable {I σ : Type*} (f : Forms H n a) (degree : I → ℕ)

/-- A retained tuple in the chosen graded incidence coordinates. -/
def genericPrincipalTuple
    (label : (Σ i : I, Fin (finrank H (principalGrade f (degree i)))) → σ) :
    ∀ i, principalGrade (homogeneousCoefficientMap (FractionRing (MvPolynomial σ H)) n a f)
      (degree i) :=
  genericPrincipalForms f degree (fun i => Module.finBasis H (principalGrade f (degree i))) label

/-- The coordinates of the retained tuple are algebraically independent in
the bases used for the product tables. -/
theorem genericPrincipalTuple_algebraicIndependent
    (label : (Σ i : I, Fin (finrank H (principalGrade f (degree i)))) → σ)
    (hl : Function.Injective label) :
    AlgebraicIndependent H (fun j : Σ i : I, Fin (finrank H (principalGrade f (degree i))) =>
      ((principalGradedMultiplicationCoordinates (FractionRing (MvPolynomial σ H)) f).basis
        (degree j.1)).equivFun (genericPrincipalTuple f degree label j.1) j.2) :=
  genericPrincipalForms_algebraicIndependent f degree
    (fun i => Module.finBasis H (principalGrade f (degree i))) label hl

end GenericFamily

end FrobergFour.Mixed

module

public import FrobergFour.Mixed.CurveCoefficientField
public import FrobergFour.Mixed.CurveGradeTransport
public import FrobergFour.Mixed.CurveMultiplicationCoordinates
public import FrobergFour.Mixed.CurveProjectionGenericity
public import FrobergFour.Mixed.PlaneInductionTuple

/-! The one-fixed-equation coefficient field and the retained vectors on the
actual coordinate-plane section of the universal four-variable tuple. -/

@[expose] public section

noncomputable section

namespace FrobergFourMixed.PlaneInductionTuple.CurveCanonical

open FrobergFour.Mixed FrobergFourMixed MvPolynomial
open Module

attribute [local instance] MvPolynomial.gradedAlgebra principalQuotientGradedAlgebra

abbrev Base (A : ℕ) := GenericCurveField ℚ (TernaryRemainderIndex A)

abbrev equation (A : ℕ) : Forms (Base A) 3 A := genericCurveForm ℚ A id

namespace DegreeTransport

variable {r : ℕ} (D : Fin r → ℕ) (i : Fin r) (A : ℕ) (hi : D i = A) (hA : 0 < A)

@[instance_reducible] def atAlgebra : Algebra (Base A) (GenericField 4 D) := by
  subst A
  exact fixedPlaneAlgebra D i hA

abbrev atParameter := FixedPlaneParameters D i (hi.symm ▸ hA)

@[instance_reducible] def atParameterAlgebra :
    Algebra (MvPolynomial (atParameter D i A hi hA) (Base A)) (GenericField 4 D) := by
  subst A
  exact fixedPlaneParameterAlgebra D i hA

theorem at_isFractionRing :
    letI := atParameterAlgebra D i A hi hA
    IsFractionRing (MvPolynomial (atParameter D i A hi hA) (Base A)) (GenericField 4 D) := by
  subst A
  exact fixedPlaneParameter_isFractionRing D i hA

theorem at_isScalarTower :
    letI := atAlgebra D i A hi hA
    letI := atParameterAlgebra D i A hi hA
    IsScalarTower (Base A) (MvPolynomial (atParameter D i A hi hA) (Base A)) (GenericField 4 D) := by
  subst A
  exact fixedPlaneParameter_isScalarTower D i hA

theorem at_equation :
    letI := atAlgebra D i A hi hA
    coordinateSection 3 (coefficientForms (GenericField 4 D) 4 D (genericCoefficients 4 D) i).val =
      (homogeneousCoefficientMap (GenericField 4 D) 3 A (equation A)).val := by
  subst A
  exact congrArg Subtype.val (coordinateSection_eq_fixedPlaneBaseChange D i hA)

theorem at_retained_independent {m : ℕ} (a : Fin m → ℕ) (j : Fin m ↪ Fin r)
    (hj : ∀ l, D (j l) = a l) (hdisj : ∀ l, j l ≠ i) :
    letI := atAlgebra D i A hi hA
    AlgebraicIndependent (Base A)
      (genericCoefficients 4 D ∘ planeSublistCoefficientIndex 3 D a j hj) := by
  subst A
  exact fixedPlane_planeSublist_independent D i hA a j hj hdisj

end DegreeTransport

open DegreeTransport

variable {m k : ℕ} (A : ℕ) (a : Fin m → ℕ) (e : Fin k → ℕ)

abbrev fixedDegree (A : ℕ) : Fin 1 → ℕ := fun _ => A

abbrev fixedIndex : Fin (1+m+k) := ((0 : Fin 1).castAdd m).castAdd k

theorem degree_fixedIndex : degrees (fixedDegree A) a e (fixedIndex (m := m) (k := k)) = A :=
  (Fin.append_left (Fin.append (fixedDegree A) a) e ((0 : Fin 1).castAdd m)).trans
    (Fin.append_left (fixedDegree A) a 0)

abbrev retainedIndex : Fin m ↪ Fin (1+m+k) := (Fin.natAddEmb 1).trans (Fin.castAddEmb k)

theorem degree_retainedIndex (i : Fin m) :
    degrees (fixedDegree A) a e (retainedIndex (k := k) i) = a i :=
  (Fin.append_left (Fin.append (fixedDegree A) a) e (i.natAdd 1)).trans
    (Fin.append_right (fixedDegree A) a i)

variable (hA : 0 < A)

@[instance_reducible] def algebra : Algebra (Base A) (F (fixedDegree A) a e) :=
  atAlgebra _ _ A (degree_fixedIndex A a e) hA

abbrev Parameter := atParameter _ _ A (degree_fixedIndex A a e) hA

abbrev ParameterRing := MvPolynomial (Parameter A a e hA) (Base A)

@[instance_reducible] def parameterAlgebra :
    Algebra (ParameterRing A a e hA) (F (fixedDegree A) a e) :=
  atParameterAlgebra _ _ A (degree_fixedIndex A a e) hA

theorem parameter_isFractionRing :
    letI := parameterAlgebra A a e hA
    IsFractionRing (ParameterRing A a e hA) (F (fixedDegree A) a e) :=
  at_isFractionRing _ _ A (degree_fixedIndex A a e) hA

theorem parameter_isScalarTower :
    letI := algebra A a e hA
    letI := parameterAlgebra A a e hA
    IsScalarTower (Base A) (ParameterRing A a e hA) (F (fixedDegree A) a e) :=
  at_isScalarTower _ _ A (degree_fixedIndex A a e) hA

abbrev extendedEquation : Forms (F (fixedDegree A) a e) 3 A :=
  letI := algebra A a e hA
  homogeneousCoefficientMap _ 3 A (equation A)

theorem fixed_section_eq :
    coordinateSectionForms 3 A (fixed (fixedDegree A) a e 0) = extendedEquation A a e hA := by
  apply Subtype.ext
  exact at_equation _ _ A (degree_fixedIndex A a e) hA

abbrev projected (i : Fin m) : principalGrade (extendedEquation A a e hA) (a i) :=
  quotientGradeMap (Forms _ 3) (Ideal.span {(extendedEquation A a e hA).val}) _
    (coordinateSectionForms 3 (a i) (retained (fixedDegree A) a e i))

set_option maxHeartbeats 650000 in
theorem projected_independent :
    letI := algebra A a e hA
    let C := principalGradedMultiplicationCoordinates (F (fixedDegree A) a e) (equation A)
    AlgebraicIndependent (Base A) (retainedGradedCoefficients C a (projected A a e hA)) := by
  let _ := algebra A a e hA
  let D := degrees (fixedDegree A) a e
  let j := retainedIndex (m := m) (k := k)
  let hj := degree_retainedIndex A a e
  let u := genericCoefficients 4 D ∘ planeSublistCoefficientIndex 3 D a j hj
  have hAI : AlgebraicIndependent (Base A) u := by
    apply at_retained_independent D _ A (degree_fixedIndex A a e) hA a j hj
    intro l hl
    have heq := congrArg Fin.val hl
    change 1 + l.val = 0 at heq
    omega
  let z := fun i => coordinateSectionForms 3 (a i) (retained (fixedDegree A) a e i)
  have hz : z = coefficientForms (F (fixedDegree A) a e) 3 a u := by
    rw [← coordinateSectionForms_coefficientSublist 3 D a j hj (genericCoefficients 4 D)]
    funext i
    apply Subtype.ext
    rfl
  have hzI : AlgebraicIndependent (Base A) (fun l : CoefficientIndex 3 a =>
      (formsBasis (F (fixedDegree A) a e) 3 (a l.1)).repr (z l.1) l.2) := by
    convert hAI using 1
    funext l
    rw [hz]
    change (formsBasis (F (fixedDegree A) a e) 3 (a l.1)).equivFun
      (coefficientForms _ 3 a u l.1) l.2 = u l
    unfold coefficientForms
    rw [LinearEquiv.apply_symm_apply]
  let b (i : Fin m) :=
    let _ := principalGradeFinite (equation A) (a i)
    Module.finBasis (Base A) (principalGrade (equation A) (a i))
  have hd := principalQuotient_projected_coordinates_algebraicIndependent (E := F (fixedDegree A) a e)
    (equation A) a b z hzI
  exact hd

abbrev sectionEquiv (u : ℕ) : sectionGrade (fixedDegree A) a e u ≃ₗ[F (fixedDegree A) a e]
    principalGrade (extendedEquation A a e hA) u :=
  planeCurveSectionGradeEquiv (fixedIdeal (fixedDegree A) a e) (fixed (fixedDegree A) a e 0)
    (extendedEquation A a e hA) (degreeIdeal_singleton_eq_span _ _) (fixed_section_eq A a e hA) u

theorem sectionEquiv_projection (i : Fin m) :
    sectionEquiv A a e hA (a i)
      (quotientGradeMap (grade (fixedDegree A) a e) (sectionIdeal (fixedDegree A) a e)
        (a i) (f (fixedDegree A) a e i)) = projected A a e hA i :=
  planeCurveSectionGradeEquiv_mk _ _ _ _ _ _ _

theorem sectionEquiv_product [GradedAlgebra (sectionGrade (fixedDegree A) a e)] {u v w : ℕ} (h : u+v=w)
    (x : sectionGrade (fixedDegree A) a e u) (y : sectionGrade (fixedDegree A) a e v) :
    sectionEquiv A a e hA w (gradedBilinearProduct (sectionGrade (fixedDegree A) a e) h x y) =
      gradedBilinearProduct (principalGrade (extendedEquation A a e hA)) h
        (sectionEquiv A a e hA u x) (sectionEquiv A a e hA v y) := by
  apply Subtype.ext
  exact planeCurveSectionGradeEquiv_mul_val _ _ _ _ _ rfl

end FrobergFourMixed.PlaneInductionTuple.CurveCanonical

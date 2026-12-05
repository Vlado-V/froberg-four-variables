module

public import FrobergFour.Mixed.GenericPlaneBlocks
public import FrobergFour.Mixed.PlaneRelationDimension
public import FrobergFour.Mixed.PlaneSplitIndex

/-! The universal lowered tuple for the plane deformation, over the fraction
field containing all three independent coefficient blocks. -/

@[expose] public section

noncomputable section

namespace FrobergFourMixed.PlaneInductionTuple

open FrobergFourMixed FrobergFour.Mixed Module MvPolynomial
open scoped BigOperators

variable {p m k : ℕ} (d : Fin p → ℕ) (a : Fin m → ℕ) (e : Fin k → ℕ)

attribute [local instance] MvPolynomial.gradedAlgebra

abbrev degrees := Fin.append (Fin.append d a) e
abbrev F := GenericField 4 (degrees d a e)
abbrev tuple := coefficientForms (F d a e) 4 (degrees d a e) (genericCoefficients 4 (degrees d a e))
abbrev kept := leftFormsBlock (tuple d a e)
abbrev fixed := leftFormsBlock (kept d a e)
abbrev retained := rightFormsBlock (kept d a e)
abbrev moving := rightFormsBlock (tuple d a e)

abbrev fixedIdeal := degreeIdeal (F d a e) 4 d (fixed d a e)
abbrev ring := Poly (F d a e) 4 ⧸ fixedIdeal d a e
abbrev grade := quotientGrade (Forms (F d a e) 4) (fixedIdeal d a e)

instance : GradedAlgebra (grade d a e) :=
  quotientGradedAlgebra _ _ (gradedFamilyIdeal_isHomogeneous (Forms (F d a e) 4) (fixed d a e))

instance (w : ℕ) : FiniteDimensional (F d a e) (grade d a e w) :=
  Module.Finite.of_surjective _ (quotientGradeMap_surjective _ (fixedIdeal d a e) w)

abbrev H : grade d a e 1 :=
  quotientGradeMap (Forms (F d a e) 4) (fixedIdeal d a e) 1 ⟨X 0, isHomogeneous_X _ 0⟩

abbrev f (i : Fin m) : grade d a e (a i) :=
  quotientGradeMap (Forms (F d a e) 4) (fixedIdeal d a e) _ (retained d a e i)

abbrev g (j : Fin k) : grade d a e (e j) :=
  quotientGradeMap (Forms (F d a e) 4) (fixedIdeal d a e) _ (moving d a e j)

abbrev sectionIdeal : Ideal (ring d a e) := planeSectionIdeal (grade d a e) (H d a e)
abbrev sectionRing := ring d a e ⧸ sectionIdeal d a e
abbrev sectionGrade (w : ℕ) : Submodule (F d a e) (sectionRing d a e) :=
  planeSectionGrade (grade d a e) (H d a e) w

/-- The same generic field works for both adjacent lower degrees. -/
theorem loweredQuotient_finrank (w : ℕ) :
    finrank (F d a e) (quotientGrade (grade d a e) (gradedFamilyIdeal _ (f d a e) ⊔
      gradedFamilyIdeal _ (g d a e)) w) = genericHilbertFunction 4 (degrees d a e) w :=
  finrank_generic_lowered_blocks d a e 4 w

/-- The actual cokernel of retained multiplication on the plane realizes
the ternary Hilbert function for precisely the retained generator list. -/
theorem retainedCoker_finrank {c : Fin m → ℕ} {w : ℕ} (hw : ∀ i, a i+c i=w) :
    finrank (F d a e) (sectionGrade d a e w ⧸
      (retainedPlaneMultiplication (grade d a e) (H d a e) (f d a e) hw).range) =
        genericHilbertFunction 3 (Fin.append d a) w := by
  letI := quotientGradedAlgebra (grade d a e) (sectionIdeal d a e)
    (span_singleton_isHomogeneous (grade d a e) (H d a e))
  let fP := fun i => quotientGradeMap (grade d a e) (sectionIdeal d a e) _ (f d a e i)
  change finrank (F d a e) (sectionGrade d a e w ⧸
    (gradedFamilyMultiplication (sectionGrade d a e) fP hw).range) = _
  rw [finrank_coker_gradedFamilyMultiplication_eq]
  exact finrank_generic_retained_plane_blocks d a e 3 w

private def fixedEmbedding : Fin p ↪ Fin (p+m+k) :=
  (Fin.castAddEmb m).trans (Fin.castAddEmb k)

private theorem fixedDegree (i : Fin p) : degrees d a e (fixedEmbedding (m := m) (k := k) i) = d i :=
  (Fin.append_left (Fin.append d a) e (i.castAdd m)).trans (Fin.append_left d a i)

/-- The coordinate is regular modulo the fixed equations, with all the
independent coefficients of the lowered tuple already in the ground field. -/
theorem coordinate_injective (hp : p ≤ 3) :
    Function.Injective ((H d a e).val * ·) := by
  have h := genericCoordinate_nonZeroDivisor_of_coefficientSublist 3 (degrees d a e) d
    (fixedEmbedding (m := m) (k := k)) (fixedDegree d a e) (by decide) hp
  have hreg : (H d a e).val ∈ nonZeroDivisors (ring d a e) := h
  apply (injective_iff_map_eq_zero (LinearMap.mulLeft (F d a e) (H d a e).val)).mpr
  exact mem_nonZeroDivisors_iff_left.mp hreg

theorem fixedGrade_finrank (hp : p ≤ 4) (w : ℕ) :
    (finrank (F d a e) (grade d a e w) : ℤ) = predictionCoefficient 4 d w := by
  rw [finrank_quotientGrade_forms]
  have h := genericHilbertFunction_of_coefficient_sublist (n := 4) (degrees d a e) d
    (fixedEmbedding (m := m) (k := k)) (fixedDegree d a e) w
  change hilbertFunction (F d a e) 4 (fixedIdeal d a e) w = genericHilbertFunction 4 d w at h
  rw [h]
  exact genericHilbertFunction_eq_coefficient_of_le (by decide) hp d w

theorem sectionGrade_finrank (hp : p ≤ 3) (w : ℕ) :
    (finrank (F d a e) (sectionGrade d a e w) : ℤ) = predictionCoefficient 3 d w := by
  change (finrank (F d a e) (quotientGrade (grade d a e)
    (Ideal.span {Ideal.Quotient.mk (fixedIdeal d a e) (X 0)}) w) : ℤ) = _
  rw [finrank_coordinateReduction_grade, coordinateSection_map_degreeIdeal]
  have h := genericHilbertFunction_coordinateSection_sublist 3 (degrees d a e) d
    (fixedEmbedding (m := m) (k := k)) (fixedDegree d a e) w
  change hilbertFunction (F d a e) 3 (degreeIdeal _ 3 d
    (fun i => coordinateSectionForms 3 _ (fixed d a e i))) w = genericHilbertFunction 3 d w at h
  rw [h]
  exact genericHilbertFunction_eq_coefficient_of_le (by decide) hp d w

end FrobergFourMixed.PlaneInductionTuple

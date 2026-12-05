module

public import FrobergFour.Mixed.CurveDirectionDefect
public import FrobergFour.Mixed.CurveDirectionalRank
public import FrobergFour.Mixed.PlaneSplitRank
import Lean.Elab.Tactic.Omega

/-! The retained quotient, multiplication bases and normalized functionals of the plane-curve deformation. -/

@[expose] public section

noncomputable section

namespace FrobergFourMixed.PlaneInductionTuple

open FrobergFourMixed FrobergFour.Mixed Module Matrix Cardinal

variable {m k : ℕ} (d : Fin 1 → ℕ) (a : Fin m → ℕ) (e : Fin k → ℕ)
variable {c : Fin m → ℕ} {b : Fin k → ℕ} {t : ℕ}

/-- The canonical plane grading of the quotient by the single fixed equation. -/
instance curveSectionGradedAlgebra : GradedAlgebra (sectionGrade d a e) :=
  quotientGradedAlgebra _ _ (span_singleton_isHomogeneous (grade d a e) (H d a e))

instance curveSectionFiniteDimensional (i : ℕ) :
    FiniteDimensional (F d a e) (sectionGrade d a e i) :=
  Module.Finite.of_surjective _ (quotientGradeMap_surjective _ (sectionIdeal d a e) i)

/-- The retained image in the original, raised degree. -/
abbrev curveRetainedImage (hf : ∀ i, a i + c i = t) :
    Submodule (F d a e) (sectionGrade d a e (1 + t)) :=
  let hf' : ∀ i, a i + (1 + c i) = 1 + t := fun i => by rw [← hf i]; omega
  (retainedPlaneMultiplication (grade d a e) (H d a e) (f d a e) hf').range

/-- The restrictions to the plane of lowered coefficients of actual
relations in the universal modified tuple. -/
abbrev curveRestrictedRelations (hf : ∀ i, a i + c i = t) (hg : ∀ j, e j + b j = t) :
    Submodule (F d a e) (∀ j, sectionGrade d a e (b j)) :=
  (lowerRelationRestriction (splitGradedMultiplication (grade d a e) (f d a e)
    (g d a e) hf hg) (restrictLowerCofactors (grade d a e) (H d a e) c b)).range

variable {e} in
theorem curveRaisedCofactorDegree (hg : ∀ j, e j + b j = t) (j : Fin k) :
    (1 + e j) + b j = 1 + t := by rw [← hg j]; omega

/-- The dimension of the actual retained quotient is its positive ternary
coefficient at the deformation degree. -/
theorem curveRetainedCoker_finrank (hf : ∀ i, a i + c i = t)
    (hd : ∀ i, 0 < d i) (ha : ∀ i, 0 < a i)
    (hprior : ∀ v ≤ 1 + t, 0 < predictionCoefficient 3 (Fin.append d a) v) :
    (finrank (F d a e) (sectionGrade d a e (1 + t) ⧸ curveRetainedImage d a e hf) : ℤ) =
      predictionCoefficient 3 (Fin.append d a) (1 + t) := by
  have hpos (i : Fin (1 + m)) : 0 < Fin.append d a i := by
    induction i using Fin.addCases with
    | left i => simpa only [Fin.append_left] using hd i
    | right i => simpa only [Fin.append_right] using ha i
  let hf' : ∀ i, a i + (1 + c i) = 1 + t := fun i => by rw [← hf i]; omega
  rw [show finrank (F d a e) (sectionGrade d a e (1 + t) ⧸ curveRetainedImage d a e hf) =
      genericHilbertFunction 3 (Fin.append d a) (1 + t) from retainedCoker_finrank d a e hf',
    FrobergFour.Mixed.Ternary.genericHilbertFunction_ternary _ hpos,
    prediction_eq_toNat_of_priorPositive (fun i hi => hprior i hi.le),
    Int.toNat_of_nonneg (hprior _ le_rfl).le]

/-- The remaining geometric estimate on normalized functionals on the
canonical curve, using bases in the coefficient field of the lowered tuple. -/
def CurvePositiveStrata
    (hf : ∀ i, a i + c i = t) (hg : ∀ j, e j + b j = t)
    {r w : Type*} [Fintype r] [Fintype w] [DecidableEq r]
    {ι κ : Fin k → Type*} [∀ j, Fintype (ι j)] [∀ j, Fintype (κ j)]
    (bs : Basis r (F d a e) (curveRetainedImage d a e hf))
    (bu : ∀ j, Basis (ι j) (F d a e) (sectionGrade d a e (1 + e j)))
    (bc : ∀ j, Basis (κ j) (F d a e) (sectionGrade d a e (b j)))
    (bw : Basis w (F d a e) (sectionGrade d a e (1 + t))) : Prop :=
  let S := curveRetainedImage d a e hf
  let T := LinearMap.toMatrix bs bw S.subtype
  let z := finrank (F d a e) (sectionGrade d a e (1 + t) ⧸ S)
  ∀ q : ℕ, let E := DirectionPointField (F d a e) (Σ j, ι j) q
    ∀ (point : w → E), (∃ j, point j = 1) →
      Tᵀ.map (algebraMap (F d a e) E) *ᵥ point = 0 →
      let D := gradedDirectionDefect (sectionGrade d a e) (curveRaisedCofactorDegree hg)
        bu bc bw point
      0 < D → D < z ∧ Algebra.trdeg (F d a e)
        (IntermediateField.adjoin (F d a e) (Set.range point)) ≤
          ((z - 1 - D : ℕ) : Cardinal)

end FrobergFourMixed.PlaneInductionTuple

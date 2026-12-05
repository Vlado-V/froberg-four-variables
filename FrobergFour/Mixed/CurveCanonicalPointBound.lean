module

public import FrobergFour.Mixed.CurveFixedStrata
public import FrobergFour.Mixed.CurveRetainedTower

/-! Applying the fixed-curve incidence estimate to the actual retained forms and
to the raised moving degrees of the universal plane deformation. -/

@[expose] public section

noncomputable section

namespace FrobergFour.Mixed

open FrobergFourMixed Module Matrix Cardinal
open scoped BigOperators

attribute [local instance] MvPolynomial.gradedAlgebra principalQuotientGradedAlgebra

section Principal

variable {H K E : Type*} [Field H] [Field K] [Field E] [Algebra H K] [Algebra H E]
  [Algebra K E] [IsScalarTower H K E] {A : ℕ} (f : Forms H 3 A)

local notation "CK" => principalGradedMultiplicationCoordinates K f
local notation "GK" => principalGrade (homogeneousCoefficientMap K 3 A f)
local notation "GE" => principalGrade (homogeneousCoefficientMap E 3 A f)

set_option backward.isDefEq.respectTransparency false in
/-- On the actual field extension, a normalized point annihilating the retained
multiplication map satisfies the fixed-curve incidence bound. -/
theorem canonicalCurvePrincipalPointBound [Infinite E]
    [IsDomain (PrincipalFormQuotient (homogeneousCoefficientMap E 3 A f))]
    [UniqueFactorizationMonoid (PrincipalFormQuotient (homogeneousCoefficientMap E 3 A f))]
    (hf : f.val ≠ 0) {r m t : ℕ} (d : Fin r → ℕ) (hm : m < r)
    (ht : 2*A ≤ t+2) (hact : ∀ i, d i < t) (data : CurveDegreeData d hm A t)
    (g : ∀ i, GK (planeRetainedDegrees d hm.le i))
    (hind : AlgebraicIndependent H (retainedGradedCoefficients CK (planeRetainedDegrees d hm.le) g))
    (retCof : Fin m → ℕ) (hret : ∀ i, planeRetainedDegrees d hm.le i + retCof i = t)
    {β : Type*} [Fintype β] [DecidableEq β]
    (bs : Basis β K (gradedFamilyMultiplication GK g hret).range)
    (p : Fin ((CK).dim t) → E) (hp : ∃ i, p i = 1)
    (hnull : (LinearMap.toMatrix bs ((CK).basis t)
        (gradedFamilyMultiplication GK g hret).range.subtype)ᵀ.map (algebraMap K E) *ᵥ p = 0) :
    let e := planeTailDegrees d hm.le
    let D := ∑ j, ((CK).dim (t-e j) - (pointConstraintMatrix ((CK).table (e j) t
      (hact (planeTailIndex hm.le j)).le) p).rank)
    let z := (predictionCoefficient 3 (Fin.append (fun _ : Fin 1 => A)
      (planeRetainedDegrees d hm.le)) t).toNat
    0 < D → D < z ∧ Algebra.trdeg K (IntermediateField.adjoin K (Set.range p)) ≤
      ((z-1-D : ℕ) : Cardinal) := by
  let b := planeRetainedDegrees d hm.le
  let gE := fun i => principalGradeMapTower (K := K) (E := E) f (b i) (g i)
  obtain ⟨hi, hK⟩ := retainedGradedCoefficients_tower_independent (E := E) f b g hind
  have hann := principalGradeBasis_tower_family_mem_apolarIdeal (E := E) f g hret bs
    (Module.finBasis H (principalGrade f t)) p hnull
  exact fixedCurve_positiveStrata (K := K) f hf d hm ht hact data gE hi
    (fun i => hK (Set.mem_range_self i)) p hp hann

end Principal

end FrobergFour.Mixed

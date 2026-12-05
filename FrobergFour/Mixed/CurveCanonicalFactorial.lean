module

public import FrobergFour.Mixed.CurveCanonicalCoefficients
public import FrobergFour.Mixed.CurveDirectionalRank
public import FrobergFour.Mixed.CurveRationalTower

/-! Factoriality of the actual fixed plane curve over the generic incidence point field. -/

@[expose] public section

noncomputable section

namespace FrobergFourMixed.PlaneInductionTuple.CurveCanonical

open FrobergFour.Mixed

variable {m k : ℕ} (A : ℕ) (a : Fin m → ℕ) (e : Fin k → ℕ) (hA : 0 < A)

theorem extendedEquation_domain_factorial :
    IsDomain (PrincipalFormQuotient (extendedEquation A a e hA)) ∧
      UniqueFactorizationMonoid (PrincipalFormQuotient (extendedEquation A a e hA)) := by
  let _ := algebra A a e hA
  let _ := parameterAlgebra A a e hA
  let _ := parameter_isFractionRing A a e hA
  let _ := parameter_isScalarTower A a e hA
  obtain ⟨hD,hU⟩ := genericCurveRing_factorial ℚ A (id : TernaryRemainderIndex A → _) hA
  let _ : IsDomain (PrincipalFormQuotient (equation A)) := hD
  let _ : UniqueFactorizationMonoid (PrincipalFormQuotient (equation A)) := hU
  exact fractionField_principalQuotient_domain_factorial (Parameter A a e hA) (equation A)

/-- The scalar extension of the actual fixed equation is a factorial domain
over the rational function field used by the generic direction and point. -/
theorem directionPoint_domain_factorial (σ : Type*) (q : ℕ) :
    letI := algebra A a e hA
    let E := DirectionPointField (F (fixedDegree A) a e) σ q
    IsDomain (PrincipalFormQuotient (homogeneousCoefficientMap E 3 A (equation A))) ∧
      UniqueFactorizationMonoid (PrincipalFormQuotient (homogeneousCoefficientMap E 3 A (equation A))) := by
  let _ := algebra A a e hA
  let K := F (fixedDegree A) a e
  obtain ⟨hD, hU⟩ := extendedEquation_domain_factorial A a e hA
  let _ : IsDomain (PrincipalFormQuotient (homogeneousCoefficientMap K 3 A (equation A))) := hD
  let _ : UniqueFactorizationMonoid (PrincipalFormQuotient (homogeneousCoefficientMap K 3 A (equation A))) := hU
  exact twoRationalExtensions_principalQuotient_domain_factorial (K := K) σ (Fin q) (equation A)

end FrobergFourMixed.PlaneInductionTuple.CurveCanonical

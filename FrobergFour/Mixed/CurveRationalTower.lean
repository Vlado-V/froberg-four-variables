module

public import FrobergFour.Mixed.CurveTranscendentalExtension

/-! The plane curve after adjoining the generic direction and point coordinates. -/

@[expose] public section

noncomputable section

namespace FrobergFour.Mixed

open FrobergFourMixed (Forms)

theorem rationalParameterExtension_principalQuotient_domain_factorial
    {H E : Type*} [Field H] [Field E] [Algebra H E] {n a : ℕ} (f : Forms H n a)
    (σ : Type*) [Algebra H (FractionRing (MvPolynomial σ E))]
    (hmap : (algebraMap E (FractionRing (MvPolynomial σ E))).comp (algebraMap H E) =
      algebraMap H (FractionRing (MvPolynomial σ E)))
    [IsDomain (PrincipalFormQuotient (homogeneousCoefficientMap E n a f))]
    [UniqueFactorizationMonoid (PrincipalFormQuotient (homogeneousCoefficientMap E n a f))] :
    IsDomain (PrincipalFormQuotient (homogeneousCoefficientMap (FractionRing (MvPolynomial σ E)) n a f)) ∧
      UniqueFactorizationMonoid
        (PrincipalFormQuotient (homogeneousCoefficientMap (FractionRing (MvPolynomial σ E)) n a f)) := by
  have h := rationalFunction_principalQuotient_domain_factorial σ (homogeneousCoefficientMap E n a f)
  have heq := homogeneousCoefficientMap_tower_of_algebraMap_eq hmap f
  rwa [heq] at h

/-- The factoriality statement for a rational parameter extension applies
to any chosen presentation of the fraction field. -/
theorem fractionField_principalQuotient_domain_factorial {H E : Type*} [Field H] [Field E]
    [Algebra H E] (σ : Type*) [Algebra (MvPolynomial σ H) E] [IsFractionRing (MvPolynomial σ H) E]
    [IsScalarTower H (MvPolynomial σ H) E] {n a : ℕ} (f : Forms H n a)
    [IsDomain (PrincipalFormQuotient f)] [UniqueFactorizationMonoid (PrincipalFormQuotient f)] :
    IsDomain (PrincipalFormQuotient (homogeneousCoefficientMap E n a f)) ∧
      UniqueFactorizationMonoid (PrincipalFormQuotient (homogeneousCoefficientMap E n a f)) := by
  let R := MvPolynomial σ H
  let L := FractionRing R
  let e : L ≃ₐ[R] E := IsLocalization.algEquiv (nonZeroDivisors R) L E
  have hmap : e.toRingHom.comp (algebraMap H L) = algebraMap H E := by
    ext h
    change e (algebraMap H L h) = algebraMap H E h
    rw [IsScalarTower.algebraMap_apply H R L, IsScalarTower.algebraMap_apply H R E, e.commutes]
  let p := homogeneousCoefficientMap L n a f
  let q := homogeneousCoefficientMap E n a f
  have hpq : MvPolynomial.map e.toRingHom p.val = q.val := by
    simp only [p, q, homogeneousCoefficientMap_val, MvPolynomial.map_map, hmap]
  let Q : PrincipalFormQuotient p ≃+* PrincipalFormQuotient q :=
    Ideal.quotientEquiv _ _ (MvPolynomial.mapEquiv (Fin n) e.toRingEquiv) (by
      rw [Ideal.map_span, Set.image_singleton]
      exact congrArg Ideal.span (congrArg (fun x => ({x} : Set _)) hpq.symm))
  obtain ⟨hD,hU⟩ := rationalFunction_principalQuotient_domain_factorial σ f
  exact ⟨Q.symm.toMulEquiv.isDomain _, Q.toMulEquiv.uniqueFactorizationMonoid hU⟩

section TwoRationalExtensions

variable {H K : Type*} [Field H] [Field K] [Algebra H K] (σ ι : Type*)

local notation "DirectionField" => FractionRing (MvPolynomial σ K)
local notation "PointField" => FractionRing (MvPolynomial ι DirectionField)

/-- Factoriality of a plane quotient persists when the direction variables
and then the projective point coordinates are adjoined. -/
theorem twoRationalExtensions_principalQuotient_domain_factorial {n a : ℕ} (f : Forms H n a)
    [IsDomain (PrincipalFormQuotient (homogeneousCoefficientMap K n a f))]
    [UniqueFactorizationMonoid (PrincipalFormQuotient (homogeneousCoefficientMap K n a f))] :
    IsDomain (PrincipalFormQuotient (homogeneousCoefficientMap PointField n a f)) ∧
      UniqueFactorizationMonoid (PrincipalFormQuotient (homogeneousCoefficientMap PointField n a f)) := by
  obtain ⟨hD, hU⟩ := rationalParameterExtension_principalQuotient_domain_factorial (E := K) f σ rfl
  let _ : IsDomain (PrincipalFormQuotient (homogeneousCoefficientMap DirectionField n a f)) := hD
  let _ : UniqueFactorizationMonoid (PrincipalFormQuotient (homogeneousCoefficientMap DirectionField n a f)) := hU
  exact rationalParameterExtension_principalQuotient_domain_factorial (E := DirectionField) f ι rfl

end TwoRationalExtensions

end FrobergFour.Mixed

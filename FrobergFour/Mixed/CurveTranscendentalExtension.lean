module

public import FrobergFour.Mixed.CurveBasisBaseChange
public import FrobergFour.Mixed.GenericCurveGrading
public import Mathlib.GroupTheory.MonoidLocalization.UniqueFactorization
public import Mathlib.RingTheory.MvPolynomial.Localization
public import Mathlib.RingTheory.Polynomial.UniqueFactorization
public import Mathlib.RingTheory.TensorProduct.Quotient

/-! The actual principal quotient after adjoining independent incidence parameters. -/

@[expose] public section

noncomputable section

namespace FrobergFour.Mixed

open FrobergFourMixed (Forms Poly)
open scoped TensorProduct

variable {H : Type*} [Field H]

/-- Purely transcendental base change of a factorial domain remains a factorial
domain. It is a localization of the polynomial ring over the original domain. -/
theorem rationalFunctionTensor_domain_factorial (D σ : Type*) [CommRing D] [IsDomain D]
    [UniqueFactorizationMonoid D] [Algebra H D] :
    IsDomain (FractionRing (MvPolynomial σ H) ⊗[H] D) ∧
      UniqueFactorizationMonoid (FractionRing (MvPolynomial σ H) ⊗[H] D) := by
  let R := MvPolynomial σ H
  let L := FractionRing R
  let T := R ⊗[H] D
  let e : T ≃ₐ[H] MvPolynomial σ D :=
    (Algebra.TensorProduct.comm H R D).trans
      ((MvPolynomial.algebraTensorAlgEquiv H D).restrictScalars H)
  let _ : IsDomain T := e.toMulEquiv.isDomain (MvPolynomial σ D)
  let _ : UniqueFactorizationMonoid T := e.symm.toMulEquiv.uniqueFactorizationMonoid inferInstance
  let _ : Algebra T (L ⊗[R] T) := Algebra.TensorProduct.rightAlgebra
  let _ : IsLocalization (Algebra.algebraMapSubmonoid T (nonZeroDivisors R)) (L ⊗[R] T) :=
    isLocalizedModule_iff_isLocalization.mp inferInstance
  have hmap : Function.Injective (algebraMap R T) := by
    intro p q hpq
    have he (p : R) : e (algebraMap R T p) = MvPolynomial.map (algebraMap H D) p := by
      change MvPolynomial.algebraTensorAlgEquiv H D ((1 : D) ⊗ₜ[H] p) = _
      rw [MvPolynomial.algebraTensorAlgEquiv_tmul, one_smul]
    have h := congrArg e hpq
    rw [he, he] at h
    exact MvPolynomial.map_injective _ (RingHom.injective _) h
  have hden : Algebra.algebraMapSubmonoid T (nonZeroDivisors R) ≤ nonZeroDivisors T :=
    map_le_nonZeroDivisors_of_injective _ hmap le_rfl
  let _ : IsDomain (L ⊗[R] T) := IsLocalization.isDomain_of_le_nonZeroDivisors (L ⊗[R] T) hden
  have hU : UniqueFactorizationMonoid (L ⊗[R] T) :=
    UniqueFactorizationMonoid.of_isLocalization (Algebra.algebraMapSubmonoid T (nonZeroDivisors R)) _
  let e' := Algebra.TensorProduct.cancelBaseChange H R L L D
  exact ⟨e'.symm.toMulEquiv.isDomain _, e'.toMulEquiv.uniqueFactorizationMonoid hU⟩

section PrincipalQuotient

variable (E : Type*) [Field E] [Algebra H E] {n a : ℕ}

/-- Tensor extension of the whole quotient algebra is the quotient by the
coefficientwise extended equation. -/
def principalQuotientTensorEquiv (f : Forms H n a) :
    E ⊗[H] PrincipalFormQuotient f ≃ₐ[E]
      PrincipalFormQuotient (homogeneousCoefficientMap E n a f) := by
  let I : Ideal (Poly H n) := Ideal.span {f.val}
  let J : Ideal (Poly E n) := Ideal.span {(homogeneousCoefficientMap E n a f).val}
  let e := MvPolynomial.algebraTensorAlgEquiv (σ := Fin n) H E
  refine (Algebra.TensorProduct.tensorQuotientEquiv (R := H) E (Poly H n) E I).trans
    (Ideal.quotientEquivAlg _ J e ?_)
  simp only [I, J, Ideal.map_span, Set.image_singleton, homogeneousCoefficientMap_val,
    Algebra.TensorProduct.includeRight_apply, e]
  change Ideal.span {MvPolynomial.map (algebraMap H E) f.val} =
    Ideal.span {MvPolynomial.algebraTensorAlgEquiv H E ((1 : E) ⊗ₜ[H] f.val)}
  rw [MvPolynomial.algebraTensorAlgEquiv_tmul, one_smul]

theorem finrank_principalGrade_coefficient_extension (f : Forms H n a) (i : ℕ) :
    Module.finrank E (principalGrade (homogeneousCoefficientMap E n a f) i) =
      Module.finrank H (principalGrade f i) :=
  (principalGradeIsBaseChange E f i).equiv.finrank_eq.symm.trans Module.finrank_baseChange

end PrincipalQuotient

theorem rationalFunction_principalQuotient_domain_factorial {n a : ℕ} (σ : Type*)
    (f : Forms H n a) [IsDomain (PrincipalFormQuotient f)]
    [UniqueFactorizationMonoid (PrincipalFormQuotient f)] :
    IsDomain (PrincipalFormQuotient (homogeneousCoefficientMap (FractionRing (MvPolynomial σ H)) n a f)) ∧
      UniqueFactorizationMonoid
        (PrincipalFormQuotient (homogeneousCoefficientMap (FractionRing (MvPolynomial σ H)) n a f)) := by
  let e := principalQuotientTensorEquiv (FractionRing (MvPolynomial σ H)) f
  obtain ⟨hD, hU⟩ := rationalFunctionTensor_domain_factorial (H := H) (PrincipalFormQuotient f) σ
  exact ⟨e.symm.toMulEquiv.isDomain _, e.toMulEquiv.uniqueFactorizationMonoid hU⟩

section GenericCurve

variable (K : Type*) [Field K] {σ : Type*} (a : ℕ) (c : TernaryRemainderIndex a → σ)

abbrev genericCurveForm : Forms (GenericCurveField K σ) 3 a :=
  ⟨genericCurveEquation K a c, genericCurveEquation_isHomogeneous K a c⟩

abbrev GenericCurveParameterField (τ : Type*) := FractionRing (MvPolynomial τ (GenericCurveField K σ))

abbrev parameterExtendedCurveForm (τ : Type*) : Forms (GenericCurveParameterField K (σ := σ) τ) 3 a :=
  homogeneousCoefficientMap (GenericCurveParameterField K (σ := σ) τ) 3 a (genericCurveForm K a c)

theorem parameterExtendedCurveForm_ne_zero (τ : Type*) :
    (parameterExtendedCurveForm K a c τ).val ≠ 0 := by
  intro h
  apply genericCurveEquation_ne_zero K a c
  exact MvPolynomial.map_injective _ (RingHom.injective _) (h.trans (map_zero _).symm)

/-- The generic curve stays factorial over a rational parameter field, with the
equation used by the actual graded multiplication maps. -/
theorem parameterExtendedCurve_domain_factorial [Finite σ] (ha : 0 < a) (τ : Type*) :
    IsDomain (PrincipalFormQuotient (parameterExtendedCurveForm K a c τ)) ∧
      UniqueFactorizationMonoid (PrincipalFormQuotient (parameterExtendedCurveForm K a c τ)) := by
  obtain ⟨hD, hU⟩ := genericCurveRing_factorial K a c ha
  let _ : IsDomain (PrincipalFormQuotient (genericCurveForm K a c)) := hD
  let _ : UniqueFactorizationMonoid (PrincipalFormQuotient (genericCurveForm K a c)) := hU
  exact rationalFunction_principalQuotient_domain_factorial τ (genericCurveForm K a c)

theorem finrank_parameterExtendedCurveGrade (τ : Type*) (i : ℕ) :
    Module.finrank (GenericCurveParameterField K (σ := σ) τ)
      (principalGrade (parameterExtendedCurveForm K a c τ) i) =
        (i + 2).choose 2 - if a ≤ i then (i - a + 2).choose 2 else 0 :=
  (finrank_principalGrade_coefficient_extension _ (genericCurveForm K a c) i).trans
    (finrank_genericCurveGrade K a c i)

theorem isUnit_of_mem_parameterExtendedCurveGrade_zero (τ : Type*)
    {q : PrincipalFormQuotient (parameterExtendedCurveForm K a c τ)}
    (hq : q ∈ principalGrade (parameterExtendedCurveForm K a c τ) 0) (h0 : q ≠ 0) : IsUnit q :=
  isUnit_of_mem_quotientGrade_zero (MvPolynomial.homogeneousSubmodule_zero _) hq h0

end GenericCurve

end FrobergFour.Mixed

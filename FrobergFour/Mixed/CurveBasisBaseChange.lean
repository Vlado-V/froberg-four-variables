module

public import FrobergFour.Mixed.CoefficientMatrix
public import FrobergFour.Mixed.GradedPrincipalQuotient
public import FrobergFour.Mixed.PlaneMultiplication
public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import Mathlib.RingTheory.AlgebraicIndependent.Basic
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.TensorProduct.IsBaseChangeFree
public import Mathlib.RingTheory.TensorProduct.IsBaseChangeRightExact

/-! Scalar extension of actual homogeneous pieces and product tables in a
principal quotient of a polynomial ring. -/

@[expose] public section

noncomputable section

namespace FrobergFour.Mixed

open FrobergFourMixed (Forms Poly formsBasis formsBasis_val)
open Module
open scoped TensorProduct

attribute [local instance] MvPolynomial.gradedAlgebra

variable {H : Type*} [Field H] (E : Type*) [Field E] [Algebra H E]

/-- Extend the coefficients of an actual homogeneous polynomial. -/
def homogeneousCoefficientMap (n t : ℕ) : Forms H n t →ₗ[H] Forms E n t :=
  ((MvPolynomial.mapAlgHom (Algebra.ofId H E)).toLinearMap.comp
    (Forms H n t).subtype).codRestrict ((Forms E n t).restrictScalars H) fun p => by
    exact MvPolynomial.IsHomogeneous.map p.property (algebraMap H E)

@[simp] theorem homogeneousCoefficientMap_val {n t : ℕ} (p : Forms H n t) :
    (homogeneousCoefficientMap E n t p).val = MvPolynomial.map (algebraMap H E) p.val :=
  rfl

@[simp] theorem homogeneousCoefficientMap_formsBasis {n t : ℕ} (i : Sym (Fin n) t) :
    homogeneousCoefficientMap E n t (formsBasis H n t i) = formsBasis E n t i := by
  apply Subtype.ext
  simp only [homogeneousCoefficientMap_val, formsBasis_val, MvPolynomial.map_monomial, map_one]

theorem homogeneousCoefficientMap_isBaseChange (n t : ℕ) :
    IsBaseChange E (homogeneousCoefficientMap (H := H) E n t) := by
  classical
  let b := formsBasis H n t
  let b' := formsBasis E n t
  let e : E ⊗[H] Forms H n t ≃ₗ[E] Forms E n t :=
    (b.baseChange E).equiv b' (Equiv.refl _)
  refine IsBaseChange.of_equiv e ?_
  have h : (e.toLinearMap.restrictScalars H).comp
      (TensorProduct.mk H E (Forms H n t) 1) = homogeneousCoefficientMap E n t := by
    apply b.ext
    intro i
    change e ((1 : E) ⊗ₜ[H] b i) = homogeneousCoefficientMap E n t (b i)
    rw [← Module.Basis.baseChange_apply, show e = _ from rfl, Module.Basis.equiv_apply]
    exact (homogeneousCoefficientMap_formsBasis E i).symm
  exact LinearMap.congr_fun h

theorem homogeneousCoefficientMap_tower_of_algebraMap_eq {H E L : Type*} [Field H] [Field E] [Field L]
    [Algebra H E] [Algebra E L] [Algebra H L] {n a : ℕ}
    (h : (algebraMap E L).comp (algebraMap H E) = algebraMap H L) (f : Forms H n a) :
    homogeneousCoefficientMap L n a (homogeneousCoefficientMap E n a f) =
      homogeneousCoefficientMap L n a f := by
  apply Subtype.ext
  simp only [homogeneousCoefficientMap_val, MvPolynomial.map_map, h]

theorem homogeneousCoefficientMap_tower {H E L : Type*} [Field H] [Field E] [Field L]
    [Algebra H E] [Algebra E L] [Algebra H L] [IsScalarTower H E L]
    {n a : ℕ} (f : Forms H n a) :
    homogeneousCoefficientMap L n a (homogeneousCoefficientMap E n a f) =
      homogeneousCoefficientMap L n a f :=
  homogeneousCoefficientMap_tower_of_algebraMap_eq (IsScalarTower.algebraMap_eq H E L).symm f

variable {n a : ℕ}

abbrev PrincipalFormQuotient (f : Forms H n a) := Poly H n ⧸ Ideal.span {f.val}

abbrev principalGrade (f : Forms H n a) (i : ℕ) :=
  quotientGrade (Forms H n) (Ideal.span {f.val}) i

/-- The graded algebra on the principal quotient is induced by its homogeneous equation. -/
@[instance_reducible]
def principalQuotientGradedAlgebra (f : Forms H n a) : GradedAlgebra (principalGrade f) :=
  quotientGradedAlgebra _ _ <| by
    apply Ideal.homogeneous_span
    intro p hp
    obtain rfl := Set.mem_singleton_iff.mp hp
    exact ⟨a, f.property⟩

/-- Extend coefficients in the entire principal quotient algebra. -/
def principalQuotientMap (f : Forms H n a) :
    PrincipalFormQuotient f →ₐ[H] PrincipalFormQuotient (homogeneousCoefficientMap E n a f) :=
  Ideal.quotientMapₐ _ (MvPolynomial.mapAlgHom (Algebra.ofId H E)) <| Ideal.span_le.mpr <| by
    intro p hp
    obtain rfl := Set.mem_singleton_iff.mp hp
    exact Ideal.subset_span (Set.mem_singleton _)

@[simp] theorem principalQuotientMap_mk (f : Forms H n a) (p : Poly H n) :
    principalQuotientMap E f (Ideal.Quotient.mk (Ideal.span {f.val}) p) =
      Ideal.Quotient.mk (Ideal.span {(homogeneousCoefficientMap E n a f).val})
        (MvPolynomial.map (algebraMap H E) p) := rfl

/-- Coefficient extension restricts to each actual quotient homogeneous piece. -/
def principalGradeMap (f : Forms H n a) (i : ℕ) :
    principalGrade f i →ₗ[H] principalGrade (homogeneousCoefficientMap E n a f) i :=
  ((principalQuotientMap E f).toLinearMap.comp (principalGrade f i).subtype).codRestrict
    ((principalGrade (homogeneousCoefficientMap E n a f) i).restrictScalars H) fun x => by
      obtain ⟨p, hp, hpq⟩ := x.property
      change Ideal.Quotient.mk (Ideal.span {f.val}) p = x.val at hpq
      change principalQuotientMap E f x.val ∈ principalGrade (homogeneousCoefficientMap E n a f) i
      rw [← hpq, principalQuotientMap_mk]
      exact ⟨_, (homogeneousCoefficientMap E n i ⟨p, hp⟩).property, rfl⟩

@[simp] theorem principalGradeMap_val (f : Forms H n a) (i : ℕ) (x : principalGrade f i) :
    (principalGradeMap E f i x).val = principalQuotientMap E f x.val := rfl

@[simp] theorem principalGradeMap_quotientGradeMap (f : Forms H n a) (i : ℕ) (p : Forms H n i) :
    principalGradeMap E f i (quotientGradeMap (Forms H n) (Ideal.span {f.val}) i p) =
      quotientGradeMap (Forms E n) (Ideal.span {(homogeneousCoefficientMap E n a f).val}) i
        (homogeneousCoefficientMap E n i p) := rfl

/-- The exact sequence for the principal homogeneous ideal commutes with
coefficient extension. Consequently its quotient piece is a base change. -/
theorem principalGradeIsBaseChange (f : Forms H n a) (t : ℕ) :
    IsBaseChange E (principalGradeMap E f t) := by
  classical
  let f' := homogeneousCoefficientMap E n a f
  let m := if h : a ≤ t then gradedPrincipalMultiplication (Forms H n) f h else 0
  let m' := if h : a ≤ t then gradedPrincipalMultiplication (Forms E n) f' h else 0
  let q := quotientGradeMap (Forms H n) (Ideal.span {f.val}) t
  let q' := quotientGradeMap (Forms E n) (Ideal.span {f'.val}) t
  have hcommM : (homogeneousCoefficientMap E n t).comp m =
      (m'.restrictScalars H).comp (homogeneousCoefficientMap E n (t - a)) := by
    apply LinearMap.ext
    intro p
    apply Subtype.ext
    by_cases h : a ≤ t
    · simp only [m, m', dite_eq_left h, LinearMap.comp_apply, LinearMap.restrictScalars_apply,
        homogeneousCoefficientMap_val, f']
      exact map_mul (MvPolynomial.map (algebraMap H E)) f.val p.val
    · simp [m, m', h]
  have hcommQ : (principalGradeMap E f t).comp q =
      (q'.restrictScalars H).comp (homogeneousCoefficientMap E n t) := by
    apply LinearMap.ext
    intro p
    exact principalGradeMap_quotientGradeMap E f t p
  have hexact : Function.Exact m q := by
    rw [LinearMap.exact_iff]
    by_cases h : a ≤ t
    · simpa only [m, q, dite_eq_left h] using (gradedPrincipalMultiplication_range (Forms H n) f h).symm
    · simpa only [m, q, dite_eq_right h, LinearMap.range_zero] using
        LinearMap.ker_eq_bot.mpr (quotientGradeMap_injective_of_lt_degree (Forms H n) f (by omega))
  have hexact' : Function.Exact m' q' := by
    rw [LinearMap.exact_iff]
    by_cases h : a ≤ t
    · simpa only [m', q', dite_eq_left h] using (gradedPrincipalMultiplication_range (Forms E n) f' h).symm
    · simpa only [m', q', dite_eq_right h, LinearMap.range_zero] using
        LinearMap.ker_eq_bot.mpr (quotientGradeMap_injective_of_lt_degree (Forms E n) f' (by omega))
  exact IsBaseChange.of_right_exact E (homogeneousCoefficientMap E n (t - a))
    (homogeneousCoefficientMap E n t) (principalGradeMap E f t) hcommM hcommQ
    (homogeneousCoefficientMap_isBaseChange E n (t - a))
    (homogeneousCoefficientMap_isBaseChange E n t) hexact
    (quotientGradeMap_surjective (Forms H n) _ t) hexact'
    (quotientGradeMap_surjective (Forms E n) _ t)

/-- Any basis of a principal quotient piece has a basis of coefficientwise
images over the extended field. -/
def principalGradeBasis {ι : Type*} (f : Forms H n a) {t : ℕ}
    (b : Basis ι H (principalGrade f t)) :
    Basis ι E (principalGrade (homogeneousCoefficientMap E n a f) t) :=
  (principalGradeIsBaseChange E f t).basis b

@[simp] theorem principalGradeBasis_apply {ι : Type*} (f : Forms H n a) {t : ℕ}
    (b : Basis ι H (principalGrade f t)) (i : ι) :
    principalGradeBasis E f b i = principalGradeMap E f t (b i) :=
  (principalGradeIsBaseChange E f t).basis_apply b i

theorem principalGradeBasis_repr_map {ι : Type*} (f : Forms H n a) {t : ℕ}
    (b : Basis ι H (principalGrade f t)) (x : principalGrade f t) (i : ι) :
    (principalGradeBasis E f b).repr (principalGradeMap E f t x) i =
      algebraMap H E (b.repr x i) :=
  (principalGradeIsBaseChange E f t).basis_repr_comp_apply b x i

attribute [local instance] principalQuotientGradedAlgebra

theorem principalGradeMap_gradedMultiplyAt (f : Forms H n a) {d c t : ℕ} (h : d + c = t)
    (x : principalGrade f d) (y : principalGrade f c) :
    principalGradeMap E f t (gradedMultiplyAt (principalGrade f) x h y) =
      gradedMultiplyAt (principalGrade (homogeneousCoefficientMap E n a f))
        (principalGradeMap E f d x) h (principalGradeMap E f c y) := by
  subst t
  exact Subtype.ext (map_mul (principalQuotientMap E f) x.val y.val)

/-- The multiplication of lifted basis vectors has the original structure
constants, mapped coefficientwise to the new field. -/
theorem principalGradeBasis_product_repr {ι κ ν : Type*} (f : Forms H n a)
    {d c t : ℕ} (h : d + c = t) (bd : Basis ι H (principalGrade f d))
    (bc : Basis κ H (principalGrade f c)) (bt : Basis ν H (principalGrade f t))
    (i : ι) (j : κ) (k : ν) :
    (principalGradeBasis E f bt).repr
      (gradedMultiplyAt (principalGrade (homogeneousCoefficientMap E n a f))
        (principalGradeBasis E f bd i) h (principalGradeBasis E f bc j)) k =
      algebraMap H E (bt.repr (gradedMultiplyAt (principalGrade f) (bd i) h (bc j)) k) := by
  simp only [principalGradeBasis_apply, ← principalGradeMap_gradedMultiplyAt,
    principalGradeBasis_repr_map]

section Parameters

variable {I σ : Type*} {ι : I → Type*} [∀ i, Finite (ι i)]

/-- Prescribe independently labelled coordinates for forms of possibly
different degrees in the principal quotient. The ambient rational function
field may also carry parameters outside this tuple. -/
def genericPrincipalForms (f : Forms H n a) (degree : I → ℕ)
    (b : ∀ i, Basis (ι i) H (principalGrade f (degree i))) (label : (Σ i, ι i) → σ) :
    ∀ i, principalGrade (homogeneousCoefficientMap (FractionRing (MvPolynomial σ H)) n a f) (degree i) :=
  fun i => (principalGradeBasis (FractionRing (MvPolynomial σ H)) f (b i)).equivFun.symm
    fun j => algebraMap (MvPolynomial σ H) (FractionRing (MvPolynomial σ H))
      (MvPolynomial.X (label ⟨i, j⟩))

@[simp] theorem genericPrincipalForms_equivFun (f : Forms H n a) (degree : I → ℕ)
    (b : ∀ i, Basis (ι i) H (principalGrade f (degree i))) (label : (Σ i, ι i) → σ)
    (i : I) (j : ι i) :
    (principalGradeBasis (FractionRing (MvPolynomial σ H)) f (b i)).equivFun
        (genericPrincipalForms f degree b label i) j =
      algebraMap (MvPolynomial σ H) (FractionRing (MvPolynomial σ H)) (MvPolynomial.X (label ⟨i, j⟩)) := by
  unfold genericPrincipalForms
  rw [LinearEquiv.apply_symm_apply]

/-- The concatenated coordinates of generic forms are independent over the
field of the curve when their parameter labels are distinct. -/
theorem genericPrincipalForms_algebraicIndependent (f : Forms H n a) (degree : I → ℕ)
    (b : ∀ i, Basis (ι i) H (principalGrade f (degree i))) (label : (Σ i, ι i) → σ)
    (hlabel : Function.Injective label) :
    AlgebraicIndependent H (fun j : Σ i, ι i =>
      (principalGradeBasis (FractionRing (MvPolynomial σ H)) f (b j.1)).equivFun
        (genericPrincipalForms f degree b label j.1) j.2) := by
  let L := FractionRing (MvPolynomial σ H)
  let u := IsScalarTower.toAlgHom H (MvPolynomial σ H) L
  have hv := (MvPolynomial.algebraicIndependent_X σ H).map' (f := u)
    (IsFractionRing.injective (MvPolynomial σ H) L)
  simp only [genericPrincipalForms_equivFun]
  have heq : (fun j : Σ i, ι i => algebraMap (MvPolynomial σ H) L
      (MvPolynomial.X (label ⟨j.1, j.2⟩))) = (u ∘ MvPolynomial.X) ∘ label := by
    funext j
    rcases j with ⟨i, j⟩
    rfl
  rw [heq]
  exact hv.comp label hlabel

end Parameters

end FrobergFour.Mixed

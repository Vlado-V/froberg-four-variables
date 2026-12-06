module

public import FrobergFour.Mixed.RankThreeGeometry
public import FrobergFour.Mixed.RankThreeGeometryLinear
public import FrobergFour.LocalizationQuotientBaseChange

/-! Interchanging spatial and parameter localization on the generic section fibre. -/

@[expose] public section

noncomputable section

namespace FrobergFour.Mixed.RankThreeGeometry

open Matrix MvPolynomial
open FrobergFour.LocalizationQuotientBaseChange

private theorem isDomain_of_spatial_localization
    {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]
    [Algebra R S] [Algebra R T] (parameters spatial : Submonoid R)
    [IsLocalization parameters S] [IsLocalization spatial T]
    [Nontrivial S] [IsDomain T]
    (hunit : Algebra.algebraMapSubmonoid S spatial ≤ IsUnit.submonoid S) :
    IsDomain S := by
  let f : T →+* S := IsLocalization.lift (M := spatial) (g := algebraMap R S)
    (fun s => hunit ⟨_, s.prop, rfl⟩)
  let _ : Algebra T S := f.toAlgebra
  let _ : IsScalarTower R T S := IsScalarTower.of_algebraMap_eq' (IsLocalization.lift_comp _).symm
  let _ : IsLocalization (Algebra.algebraMapSubmonoid S spatial) S :=
    IsLocalization.of_le_isUnit hunit
  let _ : IsLocalization (Algebra.algebraMapSubmonoid T parameters) S :=
    IsLocalization.commutes T S S spatial parameters
  exact FrobergFour.Incidence.isDomain_of_nontrivial_localization
    (Algebra.algebraMapSubmonoid T parameters)

section Polynomial

universe u v

variable {K : Type u} {ι : Type v} {r : Type*} [Field K] [Fintype ι] {n : ℕ}

private def swapPolynomialRing :
    MvPolynomial (Fin n) (MvPolynomial ι K) ≃+* MvPolynomial ι (MvPolynomial (Fin n) K) :=
  (MvPolynomial.commAlgEquiv K (Fin n) ι).toRingEquiv

omit [Fintype ι] in
@[simp] private theorem swapPolynomialRing_C (c : MvPolynomial ι K) :
    swapPolynomialRing (n := n) (C c) = MvPolynomial.map C c :=
  MvPolynomial.commAlgEquiv_C c

omit [Fintype ι] in
@[simp] private theorem swapPolynomialRing_map (p : MvPolynomial (Fin n) K) :
    swapPolynomialRing (ι := ι) (MvPolynomial.map C p) = C p := by
  let e := (swapPolynomialRing (K := K) (n := n) (ι := ι)).toRingHom
  have he : e.comp (MvPolynomial.map C) = C := by
    apply MvPolynomial.ringHom_ext
    · intro k
      simp [e, swapPolynomialRing]
    · intro j
      simp [e, swapPolynomialRing]
  exact RingHom.congr_fun he p

private def universalSectionComponent (M : Matrix r ι (MvPolynomial (Fin n) K)) (i : r) :
    MvPolynomial (Fin n) (MvPolynomial ι K) :=
  ∑ j, MvPolynomial.map C (M i j) * C (X j)

@[simp] private theorem swapPolynomialRing_component
    (M : Matrix r ι (MvPolynomial (Fin n) K)) (i : r) :
    swapPolynomialRing (universalSectionComponent M i) = ∑ j, C (M i j) * X j := by
  simp only [universalSectionComponent, map_sum, map_mul,
    swapPolynomialRing_map, swapPolynomialRing_C, MvPolynomial.map_X]

private def universalSectionIdeal (M : Matrix r ι (MvPolynomial (Fin n) K)) :
    Ideal (MvPolynomial (Fin n) (MvPolynomial ι K)) :=
  Ideal.span (Set.range (universalSectionComponent M))

@[simp] private theorem universalSectionIdeal_map_swap
    (M : Matrix r ι (MvPolynomial (Fin n) K)) :
    (universalSectionIdeal M).map swapPolynomialRing.toRingHom = linearEquationIdeal M := by
  rw [universalSectionIdeal, linearEquationIdeal, Ideal.map_span, ← Set.range_comp]
  apply congrArg Ideal.span
  apply congrArg Set.range
  exact funext (swapPolynomialRing_component M)

private theorem universalSectionIdeal_extend
    (M : Matrix r ι (MvPolynomial (Fin n) K)) :
    extendedIdeal (FractionRing (MvPolynomial ι K)) (universalSectionIdeal M) =
      sectionIdeal M (algebraMap (MvPolynomial ι K) _ ∘ X) := by
  rw [extendedIdeal, universalSectionIdeal, sectionIdeal, Ideal.map_span, ← Set.range_comp]
  apply congrArg Ideal.span
  apply congrArg Set.range
  funext i
  simp only [universalSectionComponent, sectionComponent, map_sum, map_mul, map_C,
    MvPolynomial.map_map, Function.comp_apply]
  simp only [C_eq_algebraMap, ← IsScalarTower.algebraMap_eq K (MvPolynomial ι K)
    (FractionRing (MvPolynomial ι K))]

private theorem linearEquationIdeal_extend
    (M : Matrix r ι (MvPolynomial (Fin n) K)) :
    extendedIdeal (FractionRing (MvPolynomial (Fin n) K)) (linearEquationIdeal M) =
      linearEquationIdeal (M.map (algebraMap _ (FractionRing (MvPolynomial (Fin n) K)))) := by
  exact map_linearEquationIdeal M _

private theorem localization_transport_base
    {R S T : Type*} [CommRing R] [CommRing S] [CommRing T] [Algebra S T]
    (e : R ≃+* S) (N : Submonoid S) [IsLocalization N T] :
    let _ : Algebra R T := ((algebraMap S T).comp e.toRingHom).toAlgebra
    IsLocalization (N.comap e.toMonoidHom) T := by
  let _ : Algebra R T := ((algebraMap S T).comp e.toRingHom).toAlgebra
  apply (isLocalization_iff _ _).2
  refine ⟨?_, ?_, ?_⟩
  · intro s
    exact IsLocalization.map_units T (⟨e s.val,s.prop⟩ : N)
  · intro z
    obtain ⟨⟨x,s⟩,h⟩ := IsLocalization.surj N z
    refine ⟨⟨e.symm x, ⟨e.symm s.val, ?_⟩⟩, ?_⟩
    · simp [s.prop]
    · change z * algebraMap S T (e (e.symm s.val)) = algebraMap S T (e (e.symm x))
      simpa only [RingEquiv.apply_symm_apply] using h
  · intro x y h
    change algebraMap S T (e x) = algebraMap S T (e y) at h
    obtain ⟨s, hs⟩ := IsLocalization.exists_of_eq (M := N) h
    refine ⟨⟨e.symm s.val, ?_⟩, ?_⟩
    · simp [s.prop]
    · apply e.injective
      simp only [map_mul, RingEquiv.apply_symm_apply]
      exact hs

/-- A generic section over a field of independent parameters has an integral
affine zero scheme whenever it is nonempty and each spatial evaluation
of the coefficient matrix has rank at least the number of coordinates. -/
theorem genericSectionFibre_isDomain [Fintype r]
    (M : Matrix r ι (MvPolynomial (Fin n) K))
    (hr : ∀ (L : Type (max u v)) [Field L] [Algebra K L]
      (x : Fin n → L), n ≤ (M.map (aeval x : MvPolynomial (Fin n) K →ₐ[K] L).toRingHom).rank)
    (hne : sectionIdeal M (algebraMap (MvPolynomial ι K)
      (FractionRing (MvPolynomial ι K)) ∘ X) ≠ ⊤) :
    IsDomain (MvPolynomial (Fin n) (FractionRing (MvPolynomial ι K)) ⧸
      sectionIdeal M (algebraMap (MvPolynomial ι K) (FractionRing (MvPolynomial ι K)) ∘ X)) := by
  let B := MvPolynomial ι K
  let F := FractionRing B
  let Xs := MvPolynomial (Fin n) K
  let Fx := FractionRing Xs
  let a := algebraMap B F ∘ X
  let J := universalSectionIdeal M
  let J' := linearEquationIdeal M
  let U := Source J
  let S := Target F J
  let T := Target Fx J'
  let e : U ≃+* Source J' := Ideal.quotientEquiv _ _ swapPolynomialRing (universalSectionIdeal_map_swap M).symm
  let parameters := coefficientDenominators (nonZeroDivisors B) J
  let spatial' := coefficientDenominators (nonZeroDivisors Xs) J'
  let spatial := spatial'.comap e.toMonoidHom
  let _ : Algebra U T := ((algebraMap (Source J') T).comp e.toRingHom).toAlgebra
  let _ : IsLocalization spatial T := localization_transport_base e spatial'
  have hp : (extendedIdeal Fx J').IsPrime := by
    change (extendedIdeal Fx (linearEquationIdeal M)).IsPrime
    rw [linearEquationIdeal_extend]
    exact linearEquationIdeal_isPrime _
  let _ : IsDomain T := (Ideal.Quotient.isDomain_iff_prime (extendedIdeal Fx J')).2 hp
  let _ : Nontrivial S := Ideal.Quotient.nontrivial_iff.mpr (show extendedIdeal F J ≠ ⊤ by
    rw [universalSectionIdeal_extend]; exact hne)
  have hunit : Algebra.algebraMapSubmonoid S spatial ≤ IsUnit.submonoid S := by
    rintro _ ⟨u, hu, rfl⟩
    have h' : e u ∈ coefficientDenominators (nonZeroDivisors Xs) J' := hu
    rw [coefficientDenominators_eq] at h'
    obtain ⟨p, hp, he⟩ := h'
    have hu' : u = Ideal.Quotient.mk J (MvPolynomial.map C p) := by
      apply e.injective
      rw [← he]
      change Ideal.Quotient.mk J' (C p) =
        Ideal.Quotient.mk J' (swapPolynomialRing (MvPolynomial.map C p))
      rw [swapPolynomialRing_map]
    have hm : (algebraMap B F).comp (C : K →+* B) = algebraMap K F := by
      change (algebraMap B F).comp (algebraMap K B) = algebraMap K F
      exact (IsScalarTower.algebraMap_eq K B F).symm
    rw [hu', algebraMap_mk, MvPolynomial.map_map, hm]
    let q := Ideal.quotientEquivAlgOfEq F (universalSectionIdeal_extend M)
    apply (isUnit_map_iff q.toRingEquiv _).mp
    change IsUnit (Ideal.Quotient.mk (sectionIdeal M a)
      (MvPolynomial.map (algebraMap K F) p))
    apply sectionFibre_spatial_isUnit M a _ hr (nonZeroDivisors.ne_zero hp)
    exact (MvPolynomial.algebraicIndependent_X ι K).map'
      (f := IsScalarTower.toAlgHom K B F) (IsFractionRing.injective B F)
  let _ : IsDomain S := isDomain_of_spatial_localization (S := S) (T := T) parameters spatial hunit
  exact (Ideal.quotientEquivAlgOfEq F (universalSectionIdeal_extend M)).symm.toRingEquiv.toMulEquiv.isDomain S

/-- A finite nonempty generic section has a point field on its affine chart. -/
theorem genericSectionFibre_isField [Fintype r]
    (M : Matrix r ι (MvPolynomial (Fin n) K))
    (hr : ∀ (L : Type (max u v)) [Field L] [Algebra K L]
      (x : Fin n → L), n ≤ (M.map (aeval x : MvPolynomial (Fin n) K →ₐ[K] L).toRingHom).rank)
    (hFibre : let F := FractionRing (MvPolynomial ι K)
      let I := sectionIdeal M (algebraMap (MvPolynomial ι K) F ∘ X)
      Nontrivial (MvPolynomial (Fin n) F ⧸ I) ∧
        Module.Finite F (MvPolynomial (Fin n) F ⧸ I)) :
    IsField (MvPolynomial (Fin n) (FractionRing (MvPolynomial ι K)) ⧸
      sectionIdeal M (algebraMap (MvPolynomial ι K) (FractionRing (MvPolynomial ι K)) ∘ X)) := by
  let _ := hFibre.2
  let _ := genericSectionFibre_isDomain M hr (Ideal.Quotient.nontrivial_iff.mp hFibre.1)
  exact IsField.of_isDomain_of_finite (FractionRing (MvPolynomial ι K)) _

end Polynomial

end FrobergFour.Mixed.RankThreeGeometry

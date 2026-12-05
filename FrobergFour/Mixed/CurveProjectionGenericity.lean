module

public import FrobergFour.Mixed.CurveBasisBaseChange
public import FrobergFour.Mixed.GenericCoordinateSection
public import Mathlib.RingTheory.AlgebraicIndependent.Basic

/-! A surjective coefficient projection preserves algebraic independence of
the projected coordinates. -/

@[expose] public section

noncomputable section

namespace FrobergFour.Mixed

open Matrix MvPolynomial Module

variable {H E : Type*} [Field H] [Field E] [Algebra H E]

private def matrixLinearPolynomials {ι κ : Type*} [Fintype ι] (M : Matrix κ ι H) :
    κ → MvPolynomial ι H := M.map C *ᵥ X

private theorem aeval_matrixLinearPolynomials {A ι κ : Type*} [CommRing A] [Algebra H A]
    [Fintype ι] (M : Matrix κ ι H) (x : ι → A) (i : κ) :
    aeval x (matrixLinearPolynomials M i) = (M.map (algebraMap H A) *ᵥ x) i := by
  change (aeval x).toRingHom ((M.map C *ᵥ X) i) = _
  rw [RingHom.map_mulVec]
  simp [Matrix.map_map, Function.comp_def]

/-- Surjective linear coordinates preserve algebraic independence. A right
inverse of the matrix supplies a left inverse of the polynomial substitution. -/
theorem algebraicIndependent_mulVec_of_surjective {ι κ : Type*} [Fintype ι] [Fintype κ]
    (M : Matrix κ ι H) (hM : Function.Surjective M.mulVecLin) (x : ι → E)
    (hx : AlgebraicIndependent H x) :
    AlgebraicIndependent H (M.map (algebraMap H E) *ᵥ x) := by
  classical
  obtain ⟨s, hs⟩ := M.mulVecLin.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hM)
  let N := LinearMap.toMatrix' s
  have hMN : M * N = 1 := by
    apply Matrix.toLin'.injective
    rw [Matrix.toLin'_mul, Matrix.toLin'_one, show N = _ from rfl, Matrix.toLin'_toMatrix',
      Matrix.toLin'_apply', hs]
  have hlin : Function.Injective (aeval (R := H) (matrixLinearPolynomials M)) := by
    have hid : (aeval (R := H) (matrixLinearPolynomials N)).comp
        (aeval (R := H) (matrixLinearPolynomials M)) =
        AlgHom.id H (MvPolynomial κ H) := by
      apply MvPolynomial.algHom_ext
      intro i
      simp only [AlgHom.comp_apply, aeval_X, AlgHom.id_apply, aeval_matrixLinearPolynomials]
      change (M.map C *ᵥ (N.map C *ᵥ X)) i = X i
      rw [Matrix.mulVec_mulVec, ← Matrix.map_mul, hMN,
        Matrix.map_one _ (map_zero C) (map_one C), Matrix.one_mulVec]
    apply Function.LeftInverse.injective (g := aeval (R := H) (matrixLinearPolynomials N))
    intro p
    exact AlgHom.congr_fun hid p
  have heval : aeval (R := H) (M.map (algebraMap H E) *ᵥ x) =
      (aeval (R := H) x).comp (aeval (R := H) (matrixLinearPolynomials M)) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp only [AlgHom.comp_apply, aeval_X, aeval_matrixLinearPolynomials]
  rw [algebraicIndependent_iff_injective_aeval, heval]
  exact (algebraicIndependent_iff_injective_aeval.mp hx).comp hlin

section PrincipalGrade

open FrobergFourMixed (Forms formsBasis)

attribute [local instance] MvPolynomial.gradedAlgebra

variable {I : Type*} [Fintype I] {ι : I → Type*} [∀ i, Fintype (ι i)]

/-- A family of forms whose monomial coordinates are independent over the
curve field gives independent coordinates after restriction to the curve. -/
theorem principalQuotient_projected_coordinates_algebraicIndependent {n a : ℕ}
    (f : Forms H n a) (d : I → ℕ) (b : ∀ i, Basis (ι i) H (principalGrade f (d i)))
    (z : ∀ i, Forms E n (d i))
    (hz : AlgebraicIndependent H (fun j : Σ i, Sym (Fin n) (d i) =>
      (formsBasis E n (d j.1)).repr (z j.1) j.2)) :
    AlgebraicIndependent H (fun j : Σ i, ι i =>
      (principalGradeBasis E f (b j.1)).repr
        (quotientGradeMap (Forms E n) (Ideal.span {(homogeneousCoefficientMap E n a f).val})
          (d j.1) (z j.1)) j.2) := by
  classical
  let f' := homogeneousCoefficientMap E n a f
  let q := fun i => quotientGradeMap (Forms H n) (Ideal.span {f.val}) (d i)
  let q' := fun i => quotientGradeMap (Forms E n) (Ideal.span {f'.val}) (d i)
  let L : (∀ i, Forms H n (d i)) →ₗ[H] (∀ i, principalGrade f (d i)) :=
    LinearMap.pi (fun i => (q i).comp (LinearMap.proj i))
  let L' : (∀ i, Forms E n (d i)) →ₗ[E] (∀ i, principalGrade f' (d i)) :=
    LinearMap.pi (fun i => (q' i).comp (LinearMap.proj i))
  let s := Pi.basis (fun i => formsBasis H n (d i))
  let s' := Pi.basis (fun i => formsBasis E n (d i))
  let t := Pi.basis b
  let t' := Pi.basis (fun i => principalGradeBasis E f (b i))
  let M := LinearMap.toMatrix s t L
  let M' := LinearMap.toMatrix s' t' L'
  have hL : Function.Surjective L := by
    intro y
    choose x hx using (fun i => quotientGradeMap_surjective (Forms H n) (Ideal.span {f.val}) (d i) (y i))
    exact ⟨x, funext hx⟩
  have hM : Function.Surjective M.mulVecLin := by
    intro y
    obtain ⟨x, hx⟩ := hL (t.equivFun.symm y)
    refine ⟨s.repr x, ?_⟩
    change M *ᵥ s.repr x = y
    rw [show M = _ from rfl, LinearMap.toMatrix_mulVec_repr]
    change t.equivFun (L x) = y
    rw [hx, LinearEquiv.apply_symm_apply]
  have hs (j : Σ i, Sym (Fin n) (d i)) (i : I) :
      s' j i = homogeneousCoefficientMap E n (d i) (s j i) := by
    change Pi.basis (fun i => formsBasis E n (d i)) j i =
      homogeneousCoefficientMap E n (d i) (Pi.basis (fun i => formsBasis H n (d i)) j i)
    rw [Pi.basis_apply, Pi.basis_apply]
    by_cases h : i = j.1
    · subst i
      simp
    · simp [Pi.single_eq_of_ne h]
  have hMmap : M.map (algebraMap H E) = M' := by
    ext i j
    change algebraMap H E (LinearMap.toMatrix s t L i j) = LinearMap.toMatrix s' t' L' i j
    simp only [LinearMap.toMatrix_apply, t, t', Pi.basis_repr, L, L', LinearMap.pi_apply,
      LinearMap.comp_apply, LinearMap.proj_apply, hs, q, q', f',
      ← principalGradeMap_quotientGradeMap, principalGradeBasis_repr_map]
  have hy : M.map (algebraMap H E) *ᵥ s'.repr z = t'.repr (L' z) := by
    rw [hMmap, show M' = _ from rfl, LinearMap.toMatrix_mulVec_repr]
  have hz' : AlgebraicIndependent H (s'.repr z : (Σ i, Sym (Fin n) (d i)) → E) := by
    convert hz using 1
    funext j
    exact Pi.basis_repr _ z j
  have hind := algebraicIndependent_mulVec_of_surjective M hM (s'.repr z) hz'
  rw [hy] at hind
  convert hind using 1
  funext j
  exact (Pi.basis_repr (fun i => principalGradeBasis E f (b i)) (L' z) j).symm

end PrincipalGrade

open FrobergFourMixed (Forms CoefficientIndex formsBasis coefficientForms
  coordinateCoefficientIndex coordinateSectionForms coordinateSectionForms_coefficientForms)

/-- Coordinate restriction followed by reduction on the curve preserves
independence of the coefficients that survive the coordinate restriction. -/
theorem principalQuotient_coordinateSection_algebraicIndependent {n a r : ℕ} {ι : Fin r → Type*}
    [∀ i, Fintype (ι i)] (f : Forms H n a) (d : Fin r → ℕ)
    (b : ∀ i, Basis (ι i) H (principalGrade f (d i))) (x : CoefficientIndex (n + 1) d → E)
    (hx : AlgebraicIndependent H (x ∘ coordinateCoefficientIndex n d)) :
    AlgebraicIndependent H (fun j : Σ i, ι i =>
      (principalGradeBasis E f (b j.1)).equivFun
        (quotientGradeMap (Forms E n) (Ideal.span {(homogeneousCoefficientMap E n a f).val})
          (d j.1) (coordinateSectionForms n (d j.1)
            (coefficientForms E (n + 1) d x j.1))) j.2) := by
  simp only [Basis.equivFun_apply]
  refine principalQuotient_projected_coordinates_algebraicIndependent (E := E) f d b
    (fun i => coordinateSectionForms n (d i) (coefficientForms E (n + 1) d x i)) ?_
  convert hx using 1
  funext j
  rw [coordinateSectionForms_coefficientForms, ← Basis.equivFun_apply]
  unfold coefficientForms
  rw [LinearEquiv.apply_symm_apply]

end FrobergFour.Mixed

module

public import Mathlib.RingTheory.Artinian.Module
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.MvPolynomial.Localization
public import Mathlib.RingTheory.TensorProduct.Finite

/-! # Purely transcendental extension of a finite point field -/

@[expose] public section

namespace FrobergFour.Mixed

open scoped TensorProduct

variable (k E σ : Type*) [Field k] [Field E] [Algebra k E]

/-- A point field remains integral after adjoining independent parameters.
The base change is a localization of the polynomial ring over the point field. -/
theorem rational_function_tensor_isDomain :
    IsDomain (FractionRing (MvPolynomial σ k) ⊗[k] E) := by
  let R := MvPolynomial σ k
  let K := FractionRing R
  let T := R ⊗[k] E
  let e : T ≃ₐ[k] MvPolynomial σ E :=
    (Algebra.TensorProduct.comm k R E).trans
      ((MvPolynomial.algebraTensorAlgEquiv k E).restrictScalars k)
  let _ : IsDomain T := e.toMulEquiv.isDomain (MvPolynomial σ E)
  let _ : Algebra T (K ⊗[R] T) := Algebra.TensorProduct.rightAlgebra
  let _ : IsLocalization (Algebra.algebraMapSubmonoid T (nonZeroDivisors R)) (K ⊗[R] T) :=
    isLocalizedModule_iff_isLocalization.mp inferInstance
  have hmap : Function.Injective (algebraMap R T) := by
    intro a b hab
    have hcomp (c : R) : e (algebraMap R T c) = MvPolynomial.map (algebraMap k E) c := by
      change MvPolynomial.algebraTensorAlgEquiv k E ((1 : E) ⊗ₜ[k] c) = _
      rw [MvPolynomial.algebraTensorAlgEquiv_tmul, one_smul]
    have h := congrArg e hab
    rw [hcomp, hcomp] at h
    exact MvPolynomial.map_injective _ (RingHom.injective _) h
  have hden : Algebra.algebraMapSubmonoid T (nonZeroDivisors R) ≤ nonZeroDivisors T :=
    map_le_nonZeroDivisors_of_injective _ hmap le_rfl
  let _ : IsDomain (K ⊗[R] T) :=
    IsLocalization.isDomain_of_le_nonZeroDivisors (K ⊗[R] T) hden
  exact (Algebra.TensorProduct.cancelBaseChange k R K K E).symm.toMulEquiv.isDomain _

/-- A finite point field remains a field after a purely transcendental scalar extension. -/
theorem rational_function_tensor_isField [FiniteDimensional k E] :
    IsField (FractionRing (MvPolynomial σ k) ⊗[k] E) := by
  let K := FractionRing (MvPolynomial σ k)
  let _ : IsDomain (K ⊗[k] E) := rational_function_tensor_isDomain k E σ
  let _ : IsArtinianRing (K ⊗[k] E) := IsArtinianRing.of_finite K (K ⊗[k] E)
  exact IsArtinianRing.isField_of_isDomain _

end FrobergFour.Mixed

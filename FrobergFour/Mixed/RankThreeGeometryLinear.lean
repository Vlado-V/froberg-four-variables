module

public import Mathlib.LinearAlgebra.SymmetricAlgebra.Basis
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.RingTheory.MvPolynomial.Ideal
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.Data.Matrix.Basic

/-! Linear equations in the section parameters give an integral affine chart. -/

@[expose] public section

noncomputable section

namespace FrobergFour.Mixed.RankThreeGeometry

open MvPolynomial Module

variable {K ι r : Type*} [Field K] [Fintype ι]

/-- The ideal of the homogeneous linear equations with the given coefficient matrix. -/
def linearEquationIdeal {R : Type*} [CommSemiring R] (B : Matrix r ι R) :
    Ideal (MvPolynomial ι R) :=
  Ideal.span (Set.range fun i => ∑ j, C (B i j) * X j)

/-- Extending coefficients replaces the matrix entries by their images. -/
theorem map_linearEquationIdeal {R S : Type*} [CommSemiring R] [CommSemiring S]
    (B : Matrix r ι R) (f : R →+* S) :
    (linearEquationIdeal B).map (MvPolynomial.map f) = linearEquationIdeal (B.map f) := by
  simp only [linearEquationIdeal, Ideal.map_span, ← Set.range_comp]
  apply congrArg Ideal.span
  apply congrArg Set.range
  funext i
  simp [Matrix.map_apply]

/-- Imposing linear equations on the polynomial generators gives the symmetric
algebra on the quotient of their linear span by the row space of the equations. -/
def linearEquationQuotientEquiv (B : Matrix r ι K) :
    (MvPolynomial ι K ⧸ linearEquationIdeal B) ≃ₐ[K]
      SymmetricAlgebra K ((ι → K) ⧸ Submodule.span K (Set.range B.row)) := by
  classical
  let W := Submodule.span K (Set.range B.row)
  let I := linearEquationIdeal B
  let Q := MvPolynomial ι K ⧸ I
  let N := (ι → K) ⧸ W
  let S := SymmetricAlgebra K N
  let l : (ι → K) →ₗ[K] MvPolynomial ι K := Fintype.linearCombination K X
  let q : MvPolynomial ι K →ₐ[K] Q := Ideal.Quotient.mkₐ K I
  let v : N →ₗ[K] S := SymmetricAlgebra.ι K N
  let f : MvPolynomial ι K →ₐ[K] S :=
    aeval (fun j => v (W.mkQ (Pi.single j 1)))
  have hl (i : r) : l (B.row i) = ∑ j, C (B i j) * X j := by
    simp [l, Fintype.linearCombination_apply, Algebra.smul_def, Matrix.row]
  have hf : f.toLinearMap.comp l = v.comp W.mkQ := by
    apply (Pi.basisFun K ι).ext
    intro i
    simp only [LinearMap.comp_apply, Pi.basisFun_apply, l,
      Fintype.linearCombination_apply_single, one_smul, AlgHom.toLinearMap_apply, f, aeval_X]
  have hI : I ≤ RingHom.ker f.toRingHom := by
    apply Ideal.span_le.mpr
    rintro _ ⟨i, rfl⟩
    show f (∑ j, C (B i j) * X j) = 0
    rw [← hl i]
    change (f.toLinearMap.comp l) (B.row i) = 0
    rw [hf, LinearMap.comp_apply]
    have hz : W.mkQ (B.row i) = 0 :=
      (Submodule.Quotient.mk_eq_zero W).mpr (Submodule.subset_span ⟨i, rfl⟩)
    rw [hz, map_zero]
  let f' : Q →ₐ[K] S := Ideal.Quotient.liftₐ I f (fun _ h => hI h)
  have hf' : f'.comp q = f := Ideal.Quotient.liftₐ_comp _ _ _
  have hW : W ≤ (q.toLinearMap.comp l).ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    change q (l (B.row i)) = 0
    rw [hl i]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨i, rfl⟩)
  let g₁ : N →ₗ[K] Q := W.liftQ (q.toLinearMap.comp l) hW
  let g : S →ₐ[K] Q := SymmetricAlgebra.lift g₁
  have hg (w : ι → K) : g (v (W.mkQ w)) = q (l w) := by
    change SymmetricAlgebra.lift g₁ (SymmetricAlgebra.ι K N (Submodule.Quotient.mk w)) = _
    rw [SymmetricAlgebra.lift_ι_apply]
    rfl
  refine AlgEquiv.ofAlgHom f' g ?_ ?_
  · apply SymmetricAlgebra.algHom_ext
    apply LinearMap.ext
    intro w
    obtain ⟨x, rfl⟩ := W.mkQ_surjective w
    change f' (g (v (W.mkQ x))) = v (W.mkQ x)
    rw [hg]
    change (f'.comp q) (l x) = _
    rw [hf']
    exact LinearMap.congr_fun hf x
  · apply AlgHom.ext
    intro z
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective z
    change (g.comp (f'.comp q)) p = q p
    rw [hf']
    have h : g.comp f = q := by
      apply MvPolynomial.algHom_ext
      intro i
      change g (f (X i)) = q (X i)
      rw [show f (X i) = v (W.mkQ (Pi.single i 1)) by simp [f], hg]
      simp [l, Fintype.linearCombination_apply_single]
    rw [h]

/-- A homogeneous linear system over a field generates a prime ideal. -/
theorem linearEquationIdeal_isPrime (B : Matrix r ι K) :
    (linearEquationIdeal B).IsPrime := by
  let N := (ι → K) ⧸ Submodule.span K (Set.range B.row)
  apply (Ideal.Quotient.isDomain_iff_prime _).mp
  let e := (linearEquationQuotientEquiv B).trans (SymmetricAlgebra.equivMvPolynomial
    (Module.Free.chooseBasis K N))
  exact e.toRingEquiv.toMulEquiv.isDomain _

end FrobergFour.Mixed.RankThreeGeometry

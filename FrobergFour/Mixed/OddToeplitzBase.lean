module

public import FrobergFour.CommonDeletion
public import FrobergFour.Mixed.ToeplitzTriangular
public import FrobergFour.Mixed.PfaffianGeometryGrading
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Lean.Elab.Tactic.Omega

/-! The balanced odd Pfaffian base from the actual shifted Toeplitz
presentations. The adjugate takes each maximal minor into the image, and
the triangular minor calculation then fills the required homogeneous strand. -/

@[expose] public section

noncomputable section

namespace FrobergFourMixed

open Matrix MvPolynomial Finset
open scoped BigOperators

private theorem det_smul_mem_range_submatrix {R I J : Type*}
    [CommRing R] [Fintype I] [Fintype J] [DecidableEq I]
    (M : Matrix I J R) (c : I ↪ J) (y : I → R) :
    (M.submatrix id c).det • y ∈ LinearMap.range M.mulVecLin := by
  classical
  let B := M.submatrix id c
  let z := B.adjugate.mulVec y
  let x := Function.extend c z 0
  refine ⟨x, ?_⟩
  have hx : M.mulVec x = B.mulVec z := by
    funext i
    change (∑ j : J, M i j * x j) = ∑ j : I, M i (c j) * z j
    calc
      _ = ∑ j ∈ (univ : Finset I).map c, M i j * x j := by
        symm
        apply Finset.sum_subset (subset_univ _)
        intro j _ hj
        have hj' : ¬ ∃ k, c k = j := by
          rintro ⟨k, hk⟩
          exact hj (mem_map.mpr ⟨k, mem_univ _, hk⟩)
        simp [x, Function.extend_apply' z (0 : J → R) j hj']
      _ = _ := by
        rw [Finset.sum_map]
        exact Finset.sum_congr rfl (fun j _ => by
          simp [x, c.injective.extend_apply z 0 j])
  rw [Matrix.mulVecLin_apply, hx, show z = B.adjugate.mulVec y from rfl,
    Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.smul_mulVec, Matrix.one_mulVec]

variable (K : Type*) [Field K]

private theorem toeplitzMatrix_eq (p : ℕ) :
    FrobergFour.Mixed.toeplitzMatrix K p = FrobergFour.Toeplitz.matrix K p := by
  funext i j
  unfold FrobergFour.Mixed.toeplitzMatrix FrobergFour.Toeplitz.matrix
  by_cases h : i.val ≤ j.val ∧ j.val < i.val + 4
  · rw [dite_eq_left h, dite_eq_left (by omega : i.val ≤ j.val ∧ j.val - i.val < 4)]
  · rw [dite_eq_right h, dite_eq_right (by omega : ¬ (i.val ≤ j.val ∧ j.val - i.val < 4))]

/-- The unshifted polynomial matrix fills all degree-t targets once t is
at least its number of rows. This holds also for zero rows. -/
theorem toeplitz_homogeneous_target_mem (p t : ℕ) (ht : p ≤ t)
    (y : Fin p → Poly K 4) (hy : ∀ i, (y i).IsHomogeneous t) :
    y ∈ LinearMap.range (FrobergFour.Toeplitz.presentation K p) := by
  classical
  let R := Poly K 4
  let M := FrobergFour.Mixed.toeplitzMatrix K p
  let I : Ideal R := Ideal.span (Set.range (fun c : Fin p ↪o Fin (p + 3) =>
    FrobergFour.Mixed.toeplitzMinor K c))
  let V := LinearMap.range M.mulVecLin
  have hI : FrobergFour.Mixed.toeplitzMinorSpan K p ≤ I.restrictScalars K := by
    apply Submodule.span_le.mpr
    rintro _ ⟨c, rfl⟩
    exact Ideal.subset_span ⟨c, rfl⟩
  rw [FrobergFour.Mixed.toeplitzMinorSpan_eq_homogeneousSubmodule] at hI
  have hz : hilbertFunction K 4 I p = 0 :=
    (hilbertFunction_eq_zero_iff I p).mpr (fun f => hI f.property)
  have hyt (i : Fin p) : y i ∈ I :=
    (hilbertFunction_eq_zero_iff I t).mp (hilbertFunction_zero_of_le I ht hz) ⟨y i, hy i⟩
  have heach (i : Fin p) : y i • Pi.single i (1 : R) ∈ V := by
    let L : R →ₗ[R] (Fin p → R) := LinearMap.toSpanSingleton R _ (Pi.single i 1)
    have hs : I ≤ V.comap L := by
      apply Ideal.span_le.mpr
      rintro _ ⟨c, rfl⟩
      exact det_smul_mem_range_submatrix M c.toEmbedding (Pi.single i 1)
    exact hs (hyt i)
  have hy' : (∑ i : Fin p, y i • Pi.single i (1 : R)) = y := by
    funext j
    simp [Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite]
  have hm : y ∈ V := hy' ▸ Submodule.sum_mem _ (fun i _ => heach i)
  simpa only [V, M, toeplitzMatrix_eq, FrobergFour.Toeplitz.presentation] using hm

/-- The two actual Toeplitz blocks fill the balanced alternating
presentation in the common target degree. -/
theorem commonDeletion_shiftedMatrixMap_surjective (p q t : ℕ)
    (h : FrobergFour.CommonDeletion.Balanced p q) (hp : p ≤ t) (hq : q ≤ t) :
    Function.Surjective
      (shiftedMatrixMap (FrobergFour.CommonDeletion.finiteMatrix K p q)
        (fun _ => 0) (fun _ => 1) t) := by
  classical
  open FrobergFour.CommonDeletion in
  let M := finiteMatrix K p q
  intro y
  let z (i : Row p q) := (y (rowEquiv p q i)).val
  have hz (i) : (z i).IsHomogeneous t := by
    simpa [Multipliers, z] using (y (rowEquiv p q i)).property
  obtain ⟨xp, hxp⟩ := toeplitz_homogeneous_target_mem K p t hp
    (fun i => z (Sum.inl i)) (fun i => hz (Sum.inl i))
  obtain ⟨xq, hxq⟩ := toeplitz_homogeneous_target_mem K q t hq
    (fun i => z (Sum.inr i)) (fun i => hz (Sum.inr i))
  have hsplit : z ∈ LinearMap.range (splitMatrix K p q).mulVecLin := by
    refine ⟨Sum.elim xp xq, ?_⟩
    rw [splitMatrix_apply]
    funext i
    cases i with
    | inl i => exact congrFun hxp i
    | inr i => exact congrFun hxq i
  have hcommon : z ∈ LinearMap.range (presentation K p q) := by
    rwa [range_presentation K p q h]
  obtain ⟨x, hx⟩ := hcommon
  let x' (j : Fin (p + q + 6)) := x ((columnEquiv p q).symm j)
  have hx' : M.mulVecLin x' = fun i => (y i).val := by
    rw [Matrix.mulVecLin_apply, show M = finiteMatrix K p q from rfl,
      show x' = (fun j => x ((columnEquiv p q).symm j)) from rfl,
      finiteMatrix_mulVec, hx]
    funext i
    exact congrArg (fun j => (y j).val) ((rowEquiv p q).apply_symm_apply i)
  have hM : MatrixHasShifts M (fun _ => 0) (fun _ => 1) := by
    intro i j
    simpa [M, Multipliers] using finiteMatrix_homogeneous K p q i j
  refine ⟨fun j => projectMultiplier 1 t (x' j), ?_⟩
  funext i
  apply Subtype.ext
  rw [congrFun (shiftedMatrixMap_val hM t _) i, Matrix.mulVecLin_apply,
    ← projectMultiplier_mulVec hM t x', ← Matrix.mulVecLin_apply,
    congrFun hx' i, projectMultiplier_val_eq_self]

/-- Deleting the first six row coordinates from a size-\(2d+1\)
alternating presentation can leave this degree-\(d-2\) surjective
odd block. This is the Toeplitz witness for the unweighted base. -/
theorem odd_base_deleted_span (d : ℕ) (hd : 3 ≤ d) :
    Function.Surjective (shiftedMatrixMap
      (FrobergFour.CommonDeletion.finiteMatrix K (d - 2) (d - 3))
      (fun _ => 0) (fun _ => 1) (d - 2)) :=
  commonDeletion_shiftedMatrixMap_surjective K (d - 2) (d - 3) (d - 2)
    (Or.inr (by omega)) (by omega) (by omega)

end FrobergFourMixed

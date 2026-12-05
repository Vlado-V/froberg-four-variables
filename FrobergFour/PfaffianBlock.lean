module

public import FrobergFour.PfaffianCongruence
public import FrobergFour.PfaffianHomotopy

/-! The maximal Pfaffians of an even block plus an alternating three-square block. -/

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace FrobergFour.PfaffianBlock

open FrobergFour.Pfaffian FrobergFour.PfaffianHomotopy
open FrobergFour.PfaffianCongruence
open scoped BigOperators

variable (R : Type*) [CommRing R] [Algebra ℚ R]

/-- A block diagonal matrix in an arbitrary coordinate order. -/
def blockThree (m : ℕ) (A : Matrix (Fin (2*m)) (Fin (2*m)) R)
    (S : Matrix (Fin 3) (Fin 3) R)
    (e : Fin (2*m+3) ≃ Fin (2*m) ⊕ Fin 3) : Matrix (Fin (2*m+3)) (Fin (2*m+3)) R :=
  (Matrix.fromBlocks A 0 0 S).submatrix e e

def leftInclusion (m : ℕ) (e : Fin (2*m+3) ≃ Fin (2*m) ⊕ Fin 3) :
    CoordinateSpace R (Fin (2*m)) →ₗ[R] CoordinateSpace R (Fin (2*m+3)) :=
  coordinateMap R (fun i => e.symm (Sum.inl i))

def rightInclusion (m : ℕ) (e : Fin (2*m+3) ≃ Fin (2*m) ⊕ Fin 3) :
    CoordinateSpace R (Fin 3) →ₗ[R] CoordinateSpace R (Fin (2*m+3)) :=
  coordinateMap R (fun i => e.symm (Sum.inr i))

omit [Algebra ℚ R] in
theorem rawTwoForm_blockThree (m : ℕ)
    (A : Matrix (Fin (2*m)) (Fin (2*m)) R) (S : Matrix (Fin 3) (Fin 3) R)
    (e : Fin (2*m+3) ≃ Fin (2*m) ⊕ Fin 3) :
    rawTwoForm R (blockThree R m A S e) =
      ExteriorAlgebra.map (leftInclusion R m e) (rawTwoForm R A) +
        ExteriorAlgebra.map (rightInclusion R m e) (rawTwoForm R S) := by
  have he : rawTwoForm R (blockThree R m A S e) =
      ∑ i : Fin (2*m) ⊕ Fin 3, ∑ j : Fin (2*m) ⊕ Fin 3,
        Matrix.fromBlocks A 0 0 S i j •
          (ExteriorAlgebra.ι R (coordinate R (e.symm i)) *
            ExteriorAlgebra.ι R (coordinate R (e.symm j))) := by
    unfold rawTwoForm blockThree
    apply Fintype.sum_equiv e
    intro i
    apply Fintype.sum_equiv e
    intro j
    simp
  rw [he]
  simp only [Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁,
    Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
    Matrix.zero_apply, zero_smul, Finset.sum_const_zero, add_zero, zero_add,
    Finset.sum_add_distrib, rawTwoForm, map_sum, map_smul, map_mul,
    ExteriorAlgebra.map_apply_ι, leftInclusion, rightInclusion, coordinateMap_coordinate]

theorem twoForm_blockThree (m : ℕ)
    (A : Matrix (Fin (2*m)) (Fin (2*m)) R) (S : Matrix (Fin 3) (Fin 3) R)
    (e : Fin (2*m+3) ≃ Fin (2*m) ⊕ Fin 3) :
    twoForm R (blockThree R m A S e) =
      ExteriorAlgebra.map (leftInclusion R m e) (twoForm R A) +
        ExteriorAlgebra.map (rightInclusion R m e) (twoForm R S) := by
  simp only [twoForm, rawTwoForm_blockThree, smul_add, map_smul]

theorem commute_mapped_twoForm {I V : Type*} [Fintype I]
    [AddCommGroup V] [Module R V] (b : ExteriorAlgebra R V) (hb : b ∈ ⋀[R]^2 V)
    (f : CoordinateSpace R I →ₗ[R] V) (S : Matrix I I R) :
    Commute b (ExteriorAlgebra.map f (twoForm R S)) := by
  simp only [twoForm, rawTwoForm, map_smul, map_sum, map_mul, ExteriorAlgebra.map_apply_ι]
  apply Commute.smul_right
  apply Commute.sum_right
  intro i _
  apply Commute.sum_right
  intro j _
  exact (((ι_commute_degree_two (f (coordinate R i)) hb).mul_left
    (ι_commute_degree_two (f (coordinate R j)) hb)).symm).smul_right _

/-- On an even block plus a three-square block, only the top even-block term
and one copy of the three-square two-form survive in the divided power. -/
theorem pfaffianForm_blockThree (m : ℕ)
    (A : Matrix (Fin (2*m)) (Fin (2*m)) R) (S : Matrix (Fin 3) (Fin 3) R)
    (e : Fin (2*m+3) ≃ Fin (2*m) ⊕ Fin 3) :
    (pfaffianForm R (m+1) (blockThree R m A S e)).val =
      ExteriorAlgebra.map (leftInclusion R m e) (pfaffianForm R m A).val *
        ExteriorAlgebra.map (rightInclusion R m e) (twoForm R S) := by
  let a := ExteriorAlgebra.map (leftInclusion R m e) (twoForm R A)
  let s := ExteriorAlgebra.map (rightInclusion R m e) (twoForm R S)
  have ha : a ∈ ⋀[R]^2 (CoordinateSpace R (Fin (2*m+3))) := by
    simpa only [a, exteriorMap_coe] using
      (exteriorPower.map 2 (leftInclusion R m e) ⟨twoForm R A, twoForm_mem A⟩).property
  have hcomm : Commute a s := commute_mapped_twoForm R a ha (rightInclusion R m e) S
  have hazero : a^(m+1) = 0 := by
    have hz := exterior_above_dimension R (2*m) (2*(m+1)) (by omega)
      ⟨(twoForm R A)^(m+1), homogeneous_pow (twoForm_mem A) (m+1)⟩
    have hz' := congrArg Subtype.val hz
    simpa [a, map_pow] using congrArg (ExteriorAlgebra.map (leftInclusion R m e)) hz'
  have hszero : s*s = 0 := by
    have hz := exterior_above_dimension R 3 4 (by decide)
      ⟨(twoForm R S)^2, homogeneous_pow (twoForm_mem S) 2⟩
    have hz' := congrArg Subtype.val hz
    simpa [s, map_pow, pow_two] using congrArg (ExteriorAlgebra.map (rightInclusion R m e)) hz'
  change invNat R (m+1).factorial • (twoForm R (blockThree R m A S e))^(m+1) = _
  rw [twoForm_blockThree]
  change invNat R (m+1).factorial • (a+s)^(m+1) = _
  rw [add_square_zero_pow R a s hcomm hszero m, hazero, zero_add, smul_smul,
    invNat_factorial_mul, ← hcomm.pow_left m |>.eq]
  simp only [pfaffianForm, map_smul, map_pow, smul_mul_assoc]
  rfl

/-- The coordinate permutation listing the even block before the three-block. -/
def blockOrder (m : ℕ) (e : Fin (2*m+3) ≃ Fin (2*m) ⊕ Fin 3) : Equiv.Perm (Fin (2*m+3)) :=
  finSumFinEquiv.symm.trans e.symm

/-- The product of the ordered volume forms of the two blocks. -/
def blockVolume (m : ℕ) (e : Fin (2*m+3) ≃ Fin (2*m) ⊕ Fin 3) :
    ⋀[R]^(2*m+3) (CoordinateSpace R (Fin (2*m+3))) :=
  ⟨(exteriorPower.map (2*m) (leftInclusion R m e) (topVolume R (2*m))).val *
      (exteriorPower.map 3 (rightInclusion R m e) (topVolume R 3)).val,
    homogeneous_mul
      (exteriorPower.map (2*m) (leftInclusion R m e) (topVolume R (2*m))).property
      (exteriorPower.map 3 (rightInclusion R m e) (topVolume R 3)).property⟩

omit [Algebra ℚ R] in
theorem blockVolume_eq_map_topVolume (m : ℕ)
    (e : Fin (2*m+3) ≃ Fin (2*m) ⊕ Fin 3) :
    blockVolume R m e = exteriorPower.map (2*m+3) (coordinateMap R (blockOrder m e))
      (topVolume R (2*m+3)) := by
  apply Subtype.ext
  simp only [blockVolume, exteriorMap_coe, topVolume, exteriorPower.ιMulti_apply_coe,
    ExteriorAlgebra.map_apply_ιMulti, Function.comp_def, leftInclusion, rightInclusion,
    coordinateMap_coordinate, ExteriorAlgebra.ιMulti_mul_ιMulti]
  congr 1
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp [blockOrder]
  · simp [blockOrder]

/-- The sole sign/unit arising from the order of the two blocks. -/
def blockOrientation (m : ℕ) (e : Fin (2*m+3) ≃ Fin (2*m) ⊕ Fin 3) : R :=
  topCoefficient R (2*m+3) (blockVolume R m e)

omit [Algebra ℚ R] in
theorem blockOrientation_isUnit (m : ℕ)
    (e : Fin (2*m+3) ≃ Fin (2*m) ⊕ Fin 3) : IsUnit (blockOrientation R m e) := by
  let b := coordinateBasis R (2*m+3)
  let f := (topCoefficient R (2*m+3)).compAlternatingMap
    (exteriorPower.ιMulti R (2*m+3))
  have hf : f = b.det := by
    rw [f.eq_smul_basis_det b]
    have hh : f b = 1 := topCoefficient_topVolume R (2*m+3)
    rw [hh, one_smul]
  have hvol : blockOrientation R m e = f (b.reindex (blockOrder m e).symm) := by
    rw [blockOrientation, blockVolume_eq_map_topVolume, topVolume,
      exteriorPower.map_apply_ιMulti]
    change f ((coordinateMap R (blockOrder m e)) ∘ coordinate R) =
      f (b.reindex (blockOrder m e).symm)
    apply congrArg f
    funext i
    simp [b, Module.Basis.reindex_apply, coordinateMap, coordinate]
  rw [hvol, hf]
  exact b.isUnit_det _

omit [Algebra ℚ R] in
theorem blockThree_skew (m : ℕ)
    (A : Matrix (Fin (2*m)) (Fin (2*m)) R) (S : Matrix (Fin 3) (Fin 3) R)
    (hA : ∀ i j, A i j = -A j i) (hS : ∀ i j, S i j = -S j i)
    (e : Fin (2*m+3) ≃ Fin (2*m) ⊕ Fin 3) :
    ∀ i j, blockThree R m A S e i j = -blockThree R m A S e j i := by
  intro i j
  cases hi : e i <;> cases hj : e j <;>
    simp only [blockThree, Matrix.submatrix_apply, hi, hj, Matrix.fromBlocks_apply₁₁,
      Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
      Matrix.zero_apply, neg_zero]
  all_goals first | exact hA _ _ | exact hS _ _

/-- A maximal Pfaffian obtained by deleting a coordinate in the even block vanishes. -/
theorem maximalPfaffians_blockThree_left (m : ℕ)
    (A : Matrix (Fin (2*m)) (Fin (2*m)) R) (S : Matrix (Fin 3) (Fin 3) R)
    (hA : ∀ i j, A i j = -A j i) (hS : ∀ i j, S i j = -S j i)
    (e : Fin (2*m+3) ≃ Fin (2*m) ⊕ Fin 3) (i : Fin (2*m)) :
    signedMaximalPfaffians R (m+1) (blockThree R m A S e) (e.symm (Sum.inl i)) = 0 := by
  rw [signedMaximalPfaffians_eq_top R (m+1) _ (blockThree_skew R m A S hA hS e)]
  have hz := exterior_above_dimension R (2*m) (2*m+1) (by omega)
    (multiplyVector R (2*m) (coordinate R i) (pfaffianForm R m A))
  have hz' := congrArg (ExteriorAlgebra.map (leftInclusion R m e)) (congrArg Subtype.val hz)
  have hleft : ExteriorAlgebra.ι R (coordinate R (e.symm (Sum.inl i))) *
      ExteriorAlgebra.map (leftInclusion R m e) (pfaffianForm R m A).val = 0 := by
    simpa only [multiplyVector_coe, map_mul, ExteriorAlgebra.map_apply_ι,
      leftInclusion, coordinateMap_coordinate, ZeroMemClass.coe_zero, map_zero] using hz'
  have hform : multiplyVector R (2*(m+1)) (coordinate R (e.symm (Sum.inl i)))
      (pfaffianForm R (m+1) (blockThree R m A S e)) = 0 := by
    apply Subtype.ext
    simp only [multiplyVector_coe, pfaffianForm_blockThree, ZeroMemClass.coe_zero]
    rw [← mul_assoc, hleft, zero_mul]
  rw [hform, map_zero]

/-- Deleting a coordinate in the three-block gives its small Pfaffian times
the even Pfaffian and the common orientation unit. -/
theorem maximalPfaffians_blockThree_right (m : ℕ)
    (A : Matrix (Fin (2*m)) (Fin (2*m)) R) (S : Matrix (Fin 3) (Fin 3) R)
    (hA : ∀ i j, A i j = -A j i) (hS : ∀ i j, S i j = -S j i)
    (e : Fin (2*m+3) ≃ Fin (2*m) ⊕ Fin 3) (i : Fin 3) :
    signedMaximalPfaffians R (m+1) (blockThree R m A S e) (e.symm (Sum.inr i)) =
      (blockOrientation R m e * pfaffian R m A) * signedMaximalPfaffians R 1 S i := by
  have hAvol := congrArg Subtype.val (top_scalar R (2*m) (pfaffianForm R m A))
  change (pfaffianForm R m A).val = pfaffian R m A • (topVolume R (2*m)).val at hAvol
  have hSvol := congrArg Subtype.val
    (top_scalar R 3 (multiplyVector R 2 (coordinate R i) (pfaffianForm R 1 S)))
  rw [← signedMaximalPfaffians_eq_top R 1 S hS i] at hSvol
  have hSrow : ExteriorAlgebra.ι R (coordinate R i) * twoForm R S =
      signedMaximalPfaffians R 1 S i • (topVolume R 3).val := by
    simpa [multiplyVector_coe, pfaffianForm, invNat] using hSvol
  have hright : ExteriorAlgebra.ι R (coordinate R (e.symm (Sum.inr i))) *
      ExteriorAlgebra.map (rightInclusion R m e) (twoForm R S) =
      signedMaximalPfaffians R 1 S i •
        ExteriorAlgebra.map (rightInclusion R m e) (topVolume R 3).val := by
    simpa only [map_mul, map_smul, ExteriorAlgebra.map_apply_ι,
      rightInclusion, coordinateMap_coordinate] using
      congrArg (ExteriorAlgebra.map (rightInclusion R m e)) hSrow
  have hcomm : ExteriorAlgebra.ι R (coordinate R (e.symm (Sum.inr i))) *
      ExteriorAlgebra.map (leftInclusion R m e) (topVolume R (2*m)).val =
      ExteriorAlgebra.map (leftInclusion R m e) (topVolume R (2*m)).val *
        ExteriorAlgebra.ι R (coordinate R (e.symm (Sum.inr i))) := by
    simp only [topVolume, exteriorPower.ιMulti_apply_coe, ExteriorAlgebra.map_apply_ιMulti]
    simpa only [pow_mul, neg_one_sq, one_pow, one_smul] using
      ExteriorAlgebra.ι_mul_ιMulti_anticomm (R := R)
        (coordinate R (e.symm (Sum.inr i)))
        ((leftInclusion R m e) ∘ coordinate R)
  have hform : multiplyVector R (2*(m+1)) (coordinate R (e.symm (Sum.inr i)))
      (pfaffianForm R (m+1) (blockThree R m A S e)) =
      (pfaffian R m A * signedMaximalPfaffians R 1 S i) • blockVolume R m e := by
    apply Subtype.ext
    simp only [multiplyVector_coe, pfaffianForm_blockThree, hAvol, map_smul,
      smul_mul_assoc, mul_smul_comm, Submodule.coe_smul, blockVolume, exteriorMap_coe]
    rw [← mul_assoc, hcomm, mul_assoc, hright, mul_smul_comm, smul_smul]
  rw [signedMaximalPfaffians_eq_top R (m+1) _ (blockThree_skew R m A S hA hS e),
    hform, map_smul]
  change (pfaffian R m A * signedMaximalPfaffians R 1 S i) * blockOrientation R m e = _
  ring

/-- If the even Pfaffian is a unit, the maximal-Pfaffian ideal is exactly
the maximal-Pfaffian ideal of the residual three-square matrix. -/
theorem maximalPfaffianIdeal_blockThree (m : ℕ)
    (A : Matrix (Fin (2*m)) (Fin (2*m)) R) (S : Matrix (Fin 3) (Fin 3) R)
    (hA : ∀ i j, A i j = -A j i) (hS : ∀ i j, S i j = -S j i)
    (e : Fin (2*m+3) ≃ Fin (2*m) ⊕ Fin 3) (hpf : IsUnit (pfaffian R m A)) :
    Ideal.span (Set.range (signedMaximalPfaffians R (m+1) (blockThree R m A S e))) =
      Ideal.span (Set.range (signedMaximalPfaffians R 1 S)) := by
  let c := blockOrientation R m e * pfaffian R m A
  have hfactor :
      Ideal.span (Set.range (signedMaximalPfaffians R (m+1) (blockThree R m A S e))) =
        Ideal.span (Set.range (c • signedMaximalPfaffians R 1 S)) := by
    apply le_antisymm
    · apply Ideal.span_le.mpr
      rintro _ ⟨i,rfl⟩
      cases hi : e i with
      | inl j =>
        have he : i = e.symm (Sum.inl j) := by rw [← hi, e.symm_apply_apply]
        rw [he, maximalPfaffians_blockThree_left R m A S hA hS e j]
        exact Ideal.zero_mem _
      | inr j =>
        have he : i = e.symm (Sum.inr j) := by rw [← hi, e.symm_apply_apply]
        rw [he, maximalPfaffians_blockThree_right R m A S hA hS e j]
        exact Ideal.subset_span ⟨j,rfl⟩
    · apply Ideal.span_le.mpr
      rintro _ ⟨i,rfl⟩
      apply Ideal.subset_span
      refine ⟨e.symm (Sum.inr i), ?_⟩
      exact maximalPfaffians_blockThree_right R m A S hA hS e i
  rw [hfactor]
  exact span_range_smul_eq_of_isUnit R c ((blockOrientation_isUnit R m e).mul hpf) _

/-- The signed maximal Pfaffians of a three-square matrix are its three entries. -/
theorem maximalPfaffians_three (S : Matrix (Fin 3) (Fin 3) R)
    (hS : ∀ i j, S i j = -S j i) :
    signedMaximalPfaffians R 1 S = ![S 1 2, -S 0 2, S 0 1] := by
  funext i
  unfold signedMaximalPfaffians
  rw [pfaffian_one R _ (fun a b => hS _ _)]
  fin_cases i <;> norm_num [Fin.succAbove]

/-- In size three, the Pfaffian ideal is the ideal of the three independent entries. -/
theorem maximalPfaffianIdeal_three (S : Matrix (Fin 3) (Fin 3) R)
    (hS : ∀ i j, S i j = -S j i) :
    Ideal.span (Set.range (signedMaximalPfaffians R 1 S)) =
      Ideal.span ({S 0 1, S 0 2, S 1 2} : Set R) := by
  rw [maximalPfaffians_three R S hS]
  apply le_antisymm
  · apply Ideal.span_le.mpr
    rintro _ ⟨i,rfl⟩
    fin_cases i
    · exact Ideal.subset_span (by simp)
    · exact (Ideal.neg_mem_iff _).mpr (Ideal.subset_span (by simp))
    · exact Ideal.subset_span (by simp)
  · apply Ideal.span_le.mpr
    intro a ha
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha
    rcases ha with rfl | rfl | rfl
    · exact Ideal.subset_span ⟨2, by simp⟩
    · have hh : -S 0 2 ∈ Ideal.span (Set.range ![S 1 2, -S 0 2, S 0 1]) :=
        Ideal.subset_span ⟨1, by simp⟩
      exact (Ideal.neg_mem_iff _).mp hh
    · exact Ideal.subset_span ⟨0, by simp⟩

/-- The block ideal is generated by the three Schur-complement entries. -/
theorem maximalPfaffianIdeal_blockThree_entries (m : ℕ)
    (A : Matrix (Fin (2*m)) (Fin (2*m)) R) (S : Matrix (Fin 3) (Fin 3) R)
    (hA : ∀ i j, A i j = -A j i) (hS : ∀ i j, S i j = -S j i)
    (e : Fin (2*m+3) ≃ Fin (2*m) ⊕ Fin 3) (hpf : IsUnit (pfaffian R m A)) :
    Ideal.span (Set.range (signedMaximalPfaffians R (m+1) (blockThree R m A S e))) =
      Ideal.span ({S 0 1, S 0 2, S 1 2} : Set R) := by
  rw [maximalPfaffianIdeal_blockThree R m A S hA hS e hpf, maximalPfaffianIdeal_three R S hS]

end FrobergFour.PfaffianBlock

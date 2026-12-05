module

public import FrobergFour.Pfaffian
public import Mathlib.LinearAlgebra.Determinant

/-! Covariance of the exterior Pfaffian under congruence, and invariance
of the maximal-Pfaffian ideal under invertible changes of coordinates. -/

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace FrobergFour.PfaffianCongruence

open FrobergFour.Pfaffian
open scoped BigOperators

variable (R : Type*) [CommRing R] [Algebra ℚ R]

/-- Send the `i`-th coordinate to the `i`-th row of `P`. -/
def matrixCoordinateMap {I J : Type*} [Fintype J] (P : Matrix I J R) :
    CoordinateSpace R I →ₗ[R] CoordinateSpace R J :=
  Finsupp.linearCombination R (fun i => coordinateVector R (P i))

omit [Algebra ℚ R] in
@[simp] theorem matrixCoordinateMap_coordinate {I J : Type*} [Fintype J]
    (P : Matrix I J R) (i : I) :
    matrixCoordinateMap R P (coordinate R i) = coordinateVector R (P i) := by
  simp [matrixCoordinateMap, coordinate]

omit [Algebra ℚ R] in
private theorem sum_four_swap {I J K L A : Type*}
    [Fintype I] [Fintype J] [Fintype K] [Fintype L] [AddCommMonoid A]
    (f : I → J → K → L → A) :
    (∑ i, ∑ j, ∑ k, ∑ l, f i j k l) = ∑ k, ∑ l, ∑ i, ∑ j, f i j k l := by
  simpa only [Fintype.sum_prod_type] using
    (Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
      (f := fun (ij : I × J) (kl : K × L) => f ij.1 ij.2 kl.1 kl.2))

omit [Algebra ℚ R] in
theorem rawTwoForm_matrixCoordinateMap {I J : Type*} [Fintype I] [Fintype J]
    (P : Matrix I J R) (B : Matrix I I R) :
    ExteriorAlgebra.map (matrixCoordinateMap R P) (rawTwoForm R B) =
      rawTwoForm R (P.transpose * B * P) := by
  simp only [rawTwoForm, map_sum, map_smul, map_mul, ExteriorAlgebra.map_apply_ι,
    matrixCoordinateMap_coordinate, coordinateVector, map_sum, map_smul,
    Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, smul_smul,
    Finset.smul_sum, Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul,
    Finset.sum_smul]
  rw [sum_four_swap, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro l _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  congr 1
  ring

theorem twoForm_matrixCoordinateMap {I J : Type*} [Fintype I] [Fintype J]
    (P : Matrix I J R) (B : Matrix I I R) :
    ExteriorAlgebra.map (matrixCoordinateMap R P) (twoForm R B) =
      twoForm R (P.transpose * B * P) := by
  simp only [twoForm, map_smul, rawTwoForm_matrixCoordinateMap]

omit [Algebra ℚ R] in
theorem topCoefficient_map_topVolume (n : ℕ)
    (P : Matrix (Fin n) (Fin n) R) :
    topCoefficient R n
      (exteriorPower.map n (matrixCoordinateMap R P) (topVolume R n)) = P.det := by
  let A := (topCoefficient R n).compAlternatingMap
    (exteriorPower.ιMulti R n : (CoordinateSpace R (Fin n)) [⋀^Fin n]→ₗ[R]
      ⋀[R]^n (CoordinateSpace R (Fin n)))
  have hA : A (coordinateBasis R n) = 1 := topCoefficient_topVolume R n
  have hAEq : A = (coordinateBasis R n).det := by
    rw [A.eq_smul_basis_det (coordinateBasis R n), hA, one_smul]
  rw [topVolume, exteriorPower.map_apply_ιMulti]
  change A (fun i => matrixCoordinateMap R P (coordinate R i)) = P.det
  rw [hAEq, Module.Basis.det_apply]
  have hmat : (coordinateBasis R n).toMatrix
      (fun i => matrixCoordinateMap R P (coordinate R i)) = P.transpose := by
    ext i j
    simp [Module.Basis.toMatrix_apply, matrixCoordinateMap,
      coordinateBasis, coordinateVector, coordinate, Finsupp.single_apply]
  rw [hmat, Matrix.det_transpose]

omit [Algebra ℚ R] in
theorem topCoefficient_map (n : ℕ) (P : Matrix (Fin n) (Fin n) R)
    (x : ⋀[R]^n (CoordinateSpace R (Fin n))) :
    topCoefficient R n (exteriorPower.map n (matrixCoordinateMap R P) x) =
      P.det * topCoefficient R n x := by
  conv_lhs => rw [top_scalar R n x]
  rw [map_smul, map_smul, topCoefficient_map_topVolume, smul_eq_mul]
  exact mul_comm _ _

theorem pfaffianForm_matrixCoordinateMap {I J : Type*} [Fintype I] [Fintype J]
    (m : ℕ) (P : Matrix I J R) (B : Matrix I I R) :
    exteriorPower.map (2*m) (matrixCoordinateMap R P) (pfaffianForm R m B) =
      pfaffianForm R m (P.transpose * B * P) := by
  apply Subtype.ext
  simp only [exteriorMap_coe, pfaffianForm, map_smul, map_pow,
    twoForm_matrixCoordinateMap]

/-- Congruence covariance of the Pfaffian. It holds for the alternating part
of any matrix, so no skew-symmetry hypothesis is needed here. -/
theorem pfaffian_congruence (m : ℕ)
    (P B : Matrix (Fin (2*m)) (Fin (2*m)) R) :
    pfaffian R m (P.transpose * B * P) = P.det * pfaffian R m B := by
  rw [pfaffian, ← pfaffianForm_matrixCoordinateMap, topCoefficient_map, pfaffian]

omit [Algebra ℚ R] in
theorem congruence_skew {I J : Type*} [Fintype I] [Fintype J]
    (P : Matrix I J R) (B : Matrix I I R) (hB : ∀ i j, B i j = -B j i) :
    ∀ i j, (P.transpose * B * P) i j = -(P.transpose * B * P) j i := by
  have ht : B.transpose = -B := by ext i j; exact hB j i
  have hc : (P.transpose * B * P).transpose = -(P.transpose * B * P) := by
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, ht, Matrix.mul_neg,
      Matrix.neg_mul, Matrix.mul_assoc]
  intro i j
  exact congrFun (congrFun hc j) i

omit [Algebra ℚ R] in
theorem map_multiplyVector {I J : Type*} [Fintype J] (n : ℕ)
    (P : Matrix I J R) (v : CoordinateSpace R I)
    (x : ⋀[R]^n (CoordinateSpace R I)) :
    exteriorPower.map (n+1) (matrixCoordinateMap R P) (multiplyVector R n v x) =
      multiplyVector R n (matrixCoordinateMap R P v)
        (exteriorPower.map n (matrixCoordinateMap R P) x) := by
  apply Subtype.ext
  simp only [exteriorMap_coe, multiplyVector_coe, map_mul, ExteriorAlgebra.map_apply_ι]

/-- Polynomial covariance of the odd Pfaffian vector, valid even for singular
changes of coordinates. Invertible congruence therefore preserves its ideal. -/
theorem maximalPfaffians_congruence (m : ℕ)
    (P B : Matrix (Fin (2*m+1)) (Fin (2*m+1)) R)
    (hB : ∀ i j, B i j = -B j i) :
    P.mulVec (signedMaximalPfaffians R m (P.transpose * B * P)) =
      P.det • signedMaximalPfaffians R m B := by
  funext i
  have h := congrArg (topCoefficient R (2*m+1))
    (map_multiplyVector R (2*m) P (coordinate R i) (pfaffianForm R m B))
  rw [topCoefficient_map, matrixCoordinateMap_coordinate,
    pfaffianForm_matrixCoordinateMap,
    topCoefficient_multiplyVector R m _ (congruence_skew R P B hB) (P i),
    multiplyVector_pfaffian_minor R m B hB i, topCoefficient_insertCoordinate] at h
  exact h.symm

omit [Algebra ℚ R] in
theorem span_range_mulVec_le {I J : Type*} [Fintype J]
    (P : Matrix I J R) (v : J → R) :
    Ideal.span (Set.range (P.mulVec v)) ≤ Ideal.span (Set.range v) := by
  apply Ideal.span_le.mpr
  rintro _ ⟨i, rfl⟩
  change (∑ j, P i j * v j) ∈ Ideal.span (Set.range v)
  exact Ideal.sum_mem _ (fun j _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨j,rfl⟩))

omit [Algebra ℚ R] in
theorem span_range_mulVec_eq_of_isUnit {I : Type*} [Fintype I] [DecidableEq I]
    (P : Matrix I I R) (hP : IsUnit P) (v : I → R) :
    Ideal.span (Set.range (P.mulVec v)) = Ideal.span (Set.range v) := by
  obtain ⟨u, rfl⟩ := hP
  apply le_antisymm (span_range_mulVec_le R _ v)
  have hv : (↑u⁻¹ : Matrix I I R).mulVec ((↑u : Matrix I I R).mulVec v) = v := by
    rw [Matrix.mulVec_mulVec]
    simp
  calc
    Ideal.span (Set.range v) =
        Ideal.span (Set.range ((↑u⁻¹ : Matrix I I R).mulVec ((↑u : Matrix I I R).mulVec v))) := by rw [hv]
    _ ≤ Ideal.span (Set.range ((↑u : Matrix I I R).mulVec v)) := span_range_mulVec_le R _ _

omit [Algebra ℚ R] in
theorem span_range_smul_eq_of_isUnit {I : Type*} (a : R) (ha : IsUnit a) (v : I → R) :
    Ideal.span (Set.range (a • v)) = Ideal.span (Set.range v) := by
  have hle (c : R) (w : I → R) :
      Ideal.span (Set.range (c • w)) ≤ Ideal.span (Set.range w) := by
    apply Ideal.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i,rfl⟩)
  obtain ⟨u, rfl⟩ := ha
  apply le_antisymm (hle _ _)
  have hv : (↑u⁻¹ : R) • ((↑u : R) • v) = v := by rw [smul_smul]; simp
  calc
    Ideal.span (Set.range v) = Ideal.span (Set.range ((↑u⁻¹ : R) • ((↑u : R) • v))) := by rw [hv]
    _ ≤ Ideal.span (Set.range ((↑u : R) • v)) := hle _ _

/-- Invertible congruence preserves the actual maximal-Pfaffian ideal. -/
theorem maximalPfaffianIdeal_congruence (m : ℕ)
    (P B : Matrix (Fin (2*m+1)) (Fin (2*m+1)) R)
    (hP : IsUnit P) (hB : ∀ i j, B i j = -B j i) :
    Ideal.span (Set.range (signedMaximalPfaffians R m (P.transpose * B * P))) =
      Ideal.span (Set.range (signedMaximalPfaffians R m B)) := by
  rw [← span_range_mulVec_eq_of_isUnit R P hP,
    maximalPfaffians_congruence R m P B hB]
  exact span_range_smul_eq_of_isUnit R P.det (hP.map Matrix.detMonoidHom) _

end FrobergFour.PfaffianCongruence

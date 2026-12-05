module

public import FrobergFour.Mixed.Statement
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# The actual cubic Toeplitz presentation

This is the matrix in equation (3.1) of the manuscript.  Its cokernel is
defined from the polynomial matrix itself.  The two triangular maximal minors
are computed without an assumed presentation or rank certificate.
-/

@[expose] public section

noncomputable section

namespace FrobergFour.Toeplitz

open MvPolynomial Matrix

variable (K : Type*) [Field K]

abbrev Ring := MvPolynomial (Fin 4) K

/-- The cubic Toeplitz matrix, including the zero entries outside its band. -/
def matrix (p : ℕ) : Matrix (Fin p) (Fin (p + 3)) (Ring K) :=
  fun i j =>
    if h : i.val ≤ j.val ∧ j.val - i.val < 4 then
      X ⟨j.val - i.val, h.2⟩
    else 0

/-- The map from the free module on the relation columns to the row module. -/
def presentation (p : ℕ) :
    (Fin (p + 3) → Ring K) →ₗ[Ring K] (Fin p → Ring K) :=
  (matrix K p).mulVecLin

/-- The manuscript's module `T_p`, as an actual polynomial-module cokernel. -/
abbrev Module (p : ℕ) :=
  (Fin p → Ring K) ⧸ LinearMap.range (presentation K p)

theorem matrix_entry_homogeneous (p : ℕ) (i : Fin p) (j : Fin (p + 3)) :
    (matrix K p i j).IsHomogeneous 1 := by
  unfold matrix
  split
  · exact MvPolynomial.isHomogeneous_X K _
  · exact (MvPolynomial.homogeneousSubmodule (Fin 4) K 1).zero_mem

/-- The genuine degree-`b` cofactor map, with image in degree `b+1`. -/
def homogeneousPresentation (p b : ℕ) :
    (Fin (p + 3) → FrobergFourMixed.Forms K 4 b) →ₗ[K]
      (Fin p → FrobergFourMixed.Forms K 4 (b + 1)) where
  toFun f i := ⟨∑ j, matrix K p i j * (f j).val, by
    apply Submodule.sum_mem
    intro j _
    change (matrix K p i j * (f j).val).IsHomogeneous (b + 1)
    simpa only [Nat.add_comm] using (matrix_entry_homogeneous K p i j).mul (f j).property⟩
  map_add' f g := by
    funext i
    apply Subtype.ext
    simp [mul_add, Finset.sum_add_distrib]
  map_smul' c f := by
    funext i
    apply Subtype.ext
    simp [Finset.smul_sum]

/-- The homogeneous relation image in the actual polynomial row space. -/
def homogeneousImage (p b : ℕ) : Submodule K (Fin p → FrobergFourMixed.Forms K 4 (b + 1)) :=
  LinearMap.range (homogeneousPresentation K p b)

@[simp] theorem homogeneousPresentation_val (p b : ℕ)
    (f : Fin (p + 3) → FrobergFourMixed.Forms K 4 b) (i : Fin p) :
    (homogeneousPresentation K p b f i).val =
      presentation K p (fun j => (f j).val) i := rfl

/-- Inclusion of the first `p` relation columns. -/
def firstColumns (p : ℕ) (j : Fin p) : Fin (p + 3) :=
  ⟨j.val, by omega⟩

/-- Inclusion of the last `p` relation columns. -/
def lastColumns (p : ℕ) (j : Fin p) : Fin (p + 3) :=
  ⟨j.val + 3, by omega⟩

def firstMinor (p : ℕ) : Matrix (Fin p) (Fin p) (Ring K) :=
  (matrix K p).submatrix id (firstColumns p)

def lastMinor (p : ℕ) : Matrix (Fin p) (Fin p) (Ring K) :=
  (matrix K p).submatrix id (lastColumns p)

@[simp] theorem firstMinor_diagonal (p : ℕ) (i : Fin p) :
    firstMinor K p i i = X (0 : Fin 4) := by
  simp [firstMinor, matrix, firstColumns, Matrix.submatrix]

@[simp] theorem lastMinor_diagonal (p : ℕ) (i : Fin p) :
    lastMinor K p i i = X (3 : Fin 4) := by
  simp [lastMinor, matrix, lastColumns, Matrix.submatrix]

theorem firstMinor_isUpperTriangular (p : ℕ) :
    (firstMinor K p).IsUpperTriangular := by
  intro i j hij
  have h : ¬ i.val ≤ j.val := by exact Nat.not_le.mpr hij
  simp [firstMinor, matrix, firstColumns, Matrix.submatrix, h]

theorem lastMinor_isLowerTriangular (p : ℕ) :
    (lastMinor K p).IsLowerTriangular := by
  intro i j hij
  have h : ¬ (i.val ≤ j.val + 3 ∧ j.val + 3 - i.val < 4) := by
    change i < j at hij
    omega
  simp [lastMinor, matrix, lastColumns, Matrix.submatrix, h]

/-- The leading maximal minor is the `p`-th power of `x₀`. -/
theorem det_firstMinor (p : ℕ) :
    (firstMinor K p).det = X (0 : Fin 4) ^ p := by
  rw [Matrix.det_of_isUpperTriangular (firstMinor_isUpperTriangular K p)]
  simp

/-- The trailing maximal minor is the `p`-th power of `x₃`. -/
theorem det_lastMinor (p : ℕ) :
    (lastMinor K p).det = X (3 : Fin 4) ^ p := by
  rw [Matrix.det_of_isLowerTriangular _ (lastMinor_isLowerTriangular K p)]
  simp

/-- Evaluation of the actual presentation at an affine point. -/
def evaluatedMatrix (p : ℕ) (a : Fin 4 → K) : Matrix (Fin p) (Fin (p + 3)) K :=
  (matrix K p).map (MvPolynomial.eval a)

theorem det_evaluated_firstMinor (p : ℕ) (a : Fin 4 → K) :
    ((evaluatedMatrix K p a).submatrix id (firstColumns p)).det = a 0 ^ p := by
  change ((firstMinor K p).map (MvPolynomial.eval a)).det = _
  simpa only [RingHom.mapMatrix_apply, det_firstMinor, map_pow, MvPolynomial.eval_X] using
    ((MvPolynomial.eval a).map_det (firstMinor K p)).symm

theorem det_evaluated_lastMinor (p : ℕ) (a : Fin 4 → K) :
    ((evaluatedMatrix K p a).submatrix id (lastColumns p)).det = a 3 ^ p := by
  change ((lastMinor K p).map (MvPolynomial.eval a)).det = _
  simpa only [RingHom.mapMatrix_apply, det_lastMinor, map_pow, MvPolynomial.eval_X] using
    ((MvPolynomial.eval a).map_det (lastMinor K p)).symm

theorem evaluated_firstMinor_ne_zero (p : ℕ) (a : Fin 4 → K) (ha : a 0 ≠ 0) :
    ((evaluatedMatrix K p a).submatrix id (firstColumns p)).det ≠ 0 := by
  rw [det_evaluated_firstMinor]
  exact pow_ne_zero _ ha

theorem evaluated_lastMinor_ne_zero (p : ℕ) (a : Fin 4 → K) (ha : a 3 ≠ 0) :
    ((evaluatedMatrix K p a).submatrix id (lastColumns p)).det ≠ 0 := by
  rw [det_evaluated_lastMinor]
  exact pow_ne_zero _ ha

/-- Any of the four consecutive-column maximal minors. -/
def shiftedColumns (p : ℕ) (k : Fin 4) (j : Fin p) : Fin (p + 3) :=
  ⟨j.val + k.val, by omega⟩

def evaluatedShiftedMinor (p : ℕ) (a : Fin 4 → K) (k : Fin 4) :
    Matrix (Fin p) (Fin p) K :=
  (evaluatedMatrix K p a).submatrix id (shiftedColumns p k)

@[simp] theorem evaluatedMatrix_apply (p : ℕ) (a : Fin 4 → K)
    (i : Fin p) (j : Fin (p + 3)) :
    evaluatedMatrix K p a i j =
      if h : i.val ≤ j.val ∧ j.val - i.val < 4 then
        a ⟨j.val - i.val, h.2⟩ else 0 := by
  change MvPolynomial.eval a (matrix K p i j) = _
  unfold matrix
  split <;> simp_all

@[simp] theorem evaluatedShiftedMinor_diagonal (p : ℕ) (a : Fin 4 → K)
    (k : Fin 4) (i : Fin p) : evaluatedShiftedMinor K p a k i i = a k := by
  simp [evaluatedShiftedMinor, shiftedColumns, Matrix.submatrix,
    evaluatedMatrix_apply, k.isLt]

theorem evaluatedShiftedMinor_isUpperTriangular (p : ℕ) (a : Fin 4 → K)
    (k : Fin 4) (ha : ∀ j : Fin 4, j < k → a j = 0) :
    (evaluatedShiftedMinor K p a k).IsUpperTriangular := by
  intro i j hij
  change i.val > j.val at hij
  change evaluatedMatrix K p a i (shiftedColumns p k j) = 0
  rw [evaluatedMatrix_apply]
  change (if h : i.val ≤ j.val + k.val ∧ j.val + k.val - i.val < 4 then
    a ⟨j.val + k.val - i.val, h.2⟩ else 0) = 0
  split
  · rename_i h
    apply ha
    change j.val + k.val - i.val < k.val
    omega
  · rfl

/-- The minor starting at the first nonzero coordinate has that coordinate
on its diagonal and zeros below the diagonal. -/
theorem det_evaluatedShiftedMinor (p : ℕ) (a : Fin 4 → K) (k : Fin 4)
    (ha : ∀ j : Fin 4, j < k → a j = 0) :
    (evaluatedShiftedMinor K p a k).det = a k ^ p := by
  rw [Matrix.det_of_isUpperTriangular
    (evaluatedShiftedMinor_isUpperTriangular K p a k ha)]
  simp

/-- A nonzero affine point supplies a nonzero maximal minor of the actual
Toeplitz presentation. -/
theorem exists_nonzero_minor (p : ℕ) (a : Fin 4 → K)
    (ha : ∃ k, a k ≠ 0) :
    ∃ c : Fin p → Fin (p + 3),
      ((evaluatedMatrix K p a).submatrix id c).det ≠ 0 := by
  classical
  let s : Finset (Fin 4) := Finset.univ.filter (fun k => a k ≠ 0)
  have hs : s.Nonempty := by
    obtain ⟨k, hk⟩ := ha
    exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩⟩
  let k := s.min' hs
  have hk : a k ≠ 0 := (Finset.mem_filter.mp (Finset.min'_mem s hs)).2
  have hprior : ∀ j : Fin 4, j < k → a j = 0 := by
    intro j hj
    by_contra h
    have hkj : k ≤ j :=
      Finset.min'_le s j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    exact (not_le_of_gt hj) hkj
  refine ⟨shiftedColumns p k, ?_⟩
  change (evaluatedShiftedMinor K p a k).det ≠ 0
  rw [det_evaluatedShiftedMinor K p a k hprior]
  exact pow_ne_zero _ hk

/-- The cubic Toeplitz matrix has full row rank away from the origin. -/
theorem rank_evaluatedMatrix (p : ℕ) (a : Fin 4 → K)
    (ha : ∃ k, a k ≠ 0) : (evaluatedMatrix K p a).rank = p := by
  obtain ⟨c, hc⟩ := exists_nonzero_minor K p a ha
  apply Nat.le_antisymm
  · simpa using Matrix.rank_le_card_height (evaluatedMatrix K p a)
  · have hminor := Matrix.rank_of_det_ne_zero hc
    have hle := Matrix.rank_submatrix_le (evaluatedMatrix K p a) id c
    simpa only [hminor, Fintype.card_fin] using hle

/-- Equivalently, the evaluated presentation is onto away from the origin. -/
theorem evaluatedMatrix_surjective (p : ℕ) (a : Fin 4 → K)
    (ha : ∃ k, a k ≠ 0) :
    Function.Surjective (evaluatedMatrix K p a).mulVecLin := by
  apply LinearMap.range_eq_top.mp
  apply Submodule.eq_top_of_finrank_eq
  change (evaluatedMatrix K p a).rank = _root_.Module.finrank K (Fin p → K)
  simpa using rank_evaluatedMatrix K p a ha

end FrobergFour.Toeplitz

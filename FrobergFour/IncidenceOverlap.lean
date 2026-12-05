module

public import FrobergFour.IncidenceChart
public import Mathlib.LinearAlgebra.Vandermonde

/- Reused from the earlier equal-degree Fröberg development by Vlado Vojdanovski. -/

@[expose] public section

/-!
A simultaneous rational witness for all top principal Schur charts.

Take a rectangular Vandermonde matrix `V` and an invertible alternating
matrix `J`. The matrix `V J Vᵀ` has rank at most the size of `J`, and every
principal minor of that size is nonzero. Thus every pair of principal
top-rank charts has a concrete common point; no orbit-irreducibility claim
is assumed.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace FrobergFour.Incidence

open Matrix

variable (k : Type*) [Field k]

def evenSplit (m : ℕ) : Fin (2*m) ≃ Fin m ⊕ Fin m :=
  (finCongr (by omega : 2*m = m+m)).trans finSumFinEquiv.symm

/-- The usual symplectic matrix, bundled with its explicit inverse. -/
def symplecticBlockUnit (m : ℕ) : (Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) k)ˣ where
  val := fromBlocks 0 1 (-1) 0
  inv := fromBlocks 0 (-1) 1 0
  val_inv := by simp [fromBlocks_multiply, ← fromBlocks_one]
  inv_val := by simp [fromBlocks_multiply, ← fromBlocks_one]

/-- The same invertible alternating matrix in `Fin (2*m)` coordinates. -/
def standardAlternating (m : ℕ) : Matrix (Fin (2*m)) (Fin (2*m)) k :=
  (symplecticBlockUnit k m : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) k).submatrix
    (evenSplit m) (evenSplit m)

theorem standardAlternating_isUnit (m : ℕ) : IsUnit (standardAlternating k m) := by
  exact (symplecticBlockUnit k m).isUnit.map
    (Matrix.reindexRingEquiv k (evenSplit m).symm)

theorem standardAlternating_transpose (m : ℕ) :
    (standardAlternating k m).transpose = -standardAlternating k m := by
  have h : (symplecticBlockUnit k m : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) k).transpose =
      -(symplecticBlockUnit k m : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) k) := by
    change (fromBlocks (0 : Matrix (Fin m) (Fin m) k) 1 (-1) 0).transpose =
      -fromBlocks (0 : Matrix (Fin m) (Fin m) k) 1 (-1) 0
    rw [fromBlocks_transpose]
    ext i j
    cases i <;> cases j <;> simp
  exact congrArg (fun M => M.submatrix (evenSplit m) (evenSplit m)) h

/-- A rectangular Vandermonde matrix, with arbitrary distinct nodes. -/
def chartVandermonde {ι : Type*} (m : ℕ) (nodes : ι → k) : Matrix ι (Fin (2*m)) k :=
  fun i j => nodes i ^ j.val

/-- A rank-bounded alternating matrix whose principal top minors are all
nonzero when the nodes are distinct. -/
def commonChartMatrix {ι : Type*} (m : ℕ) (nodes : ι → k) : Matrix ι ι k :=
  chartVandermonde k m nodes * standardAlternating k m * (chartVandermonde k m nodes).transpose

theorem commonChartMatrix_transpose {ι : Type*} (m : ℕ) (nodes : ι → k) :
    (commonChartMatrix k m nodes).transpose = -commonChartMatrix k m nodes := by
  simp only [commonChartMatrix, Matrix.transpose_mul, Matrix.transpose_transpose,
    standardAlternating_transpose, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]

theorem commonChartMatrix_rank_le {ι : Type*} [Fintype ι] (m : ℕ) (nodes : ι → k) :
    (commonChartMatrix k m nodes).rank ≤ 2*m := by
  exact (Matrix.rank_mul_le_left _ _).trans
    ((Matrix.rank_mul_le_left _ _).trans
      (by simpa only [Fintype.card_fin] using (chartVandermonde k m nodes).rank_le_card_width))

/-- Every principal minor of the permitted rank is nonzero, simultaneously. -/
theorem commonChartMatrix_principal_det_ne_zero {ι : Type*} (m : ℕ) (nodes : ι → k)
    (hnodes : Function.Injective nodes) (e : Fin (2*m) → ι) (he : Function.Injective e) :
    ((commonChartMatrix k m nodes).submatrix e e).det ≠ 0 := by
  let V : Matrix (Fin (2*m)) (Fin (2*m)) k := Matrix.vandermonde (nodes ∘ e)
  have hV : V.det ≠ 0 := Matrix.det_vandermonde_ne_zero_iff.mpr (hnodes.comp he)
  have hJ : (standardAlternating k m).det ≠ 0 :=
    ((Matrix.isUnit_iff_isUnit_det _).mp (standardAlternating_isUnit k m)).ne_zero
  have hblock : (commonChartMatrix k m nodes).submatrix e e =
      V * standardAlternating k m * V.transpose := by
    unfold commonChartMatrix
    rw [← Matrix.submatrix_mul_equiv _ _ e (Equiv.refl _) e,
      ← Matrix.submatrix_mul_equiv _ _ e (Equiv.refl _) (Equiv.refl _)]
    rfl
  rw [hblock, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
  exact mul_ne_zero (mul_ne_zero hV hJ) hV

/-- Over the rationals the node values can be chosen uniformly as the
distinct coordinate indices. -/
def rationalCommonChartMatrix (m n : ℕ) : Matrix (Fin n) (Fin n) ℚ :=
  commonChartMatrix ℚ m (fun i => (i.val : ℚ))

theorem rationalCommonChartMatrix_transpose (m n : ℕ) :
    (rationalCommonChartMatrix m n).transpose = -rationalCommonChartMatrix m n :=
  commonChartMatrix_transpose ℚ m _

theorem rationalCommonChartMatrix_rank_le (m n : ℕ) :
    (rationalCommonChartMatrix m n).rank ≤ 2*m :=
  commonChartMatrix_rank_le ℚ m _

theorem rationalCommonChartMatrix_principal_det_ne_zero (m n : ℕ)
    (e : Fin (2*m) → Fin n) (he : Function.Injective e) :
    ((rationalCommonChartMatrix m n).submatrix e e).det ≠ 0 := by
  apply commonChartMatrix_principal_det_ne_zero ℚ m _ _ e he
  intro i j hij
  apply Fin.ext
  change (i.val : ℚ) = (j.val : ℚ) at hij
  exact_mod_cast hij

end FrobergFour.Incidence

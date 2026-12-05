module

public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.Tactic

/-!
Concrete Schur charts for the alternating-rank incidence of Section 4.

The matrix statements are over an arbitrary commutative ring. Over a field,
the rank condition on a chart with an invertible `(n-3)`-square block is
equivalent to the vanishing of the three entries of the residual alternating
three-square block. No global primeness or generic reducedness assertion is
assumed here.
-/

@[expose] public section

noncomputable section

namespace FrobergFour.Incidence

open Matrix

variable {R m n : Type*} [CommRing R] [Fintype m] [Fintype n]
  [DecidableEq m] [DecidableEq n]

/-- The Schur complement of an alternating block matrix. -/
def skewSchur (A : Matrix m m R) [Invertible A]
    (B : Matrix m n R) (D : Matrix n n R) : Matrix n n R :=
  D + B.transpose * ⅟A * B

/-- The unipotent change of coordinates eliminating the off-diagonal block. -/
def schurEliminator (A : Matrix m m R) [Invertible A]
    (B : Matrix m n R) : Matrix (m ⊕ n) (m ⊕ n) R :=
  fromBlocks 1 (-(⅟A * B)) 0 1

theorem transpose_invOf_skew (A : Matrix m m R) [Invertible A]
    (hA : A.transpose = -A) : (⅟A).transpose = -(⅟A) := by
  rw [Matrix.transpose_invOf]
  apply invOf_eq_right_inv
  rw [hA, Matrix.neg_mul, Matrix.mul_neg, mul_invOf_self, neg_neg]

theorem schurEliminator_det (A : Matrix m m R) [Invertible A]
    (B : Matrix m n R) : (schurEliminator A B).det = 1 := by
  simp [schurEliminator]

/-- Congruence, rather than just row and column equivalence, eliminates an
invertible alternating block. -/
theorem skewSchur_congruence (A : Matrix m m R) [Invertible A]
    (B : Matrix m n R) (D : Matrix n n R) (hA : A.transpose = -A) :
    (schurEliminator A B).transpose * fromBlocks A B (-B.transpose) D *
        schurEliminator A B = fromBlocks A 0 0 (skewSchur A B D) := by
  have hi := transpose_invOf_skew A hA
  simp only [schurEliminator, skewSchur, fromBlocks_transpose, transpose_one,
    transpose_neg, transpose_mul, transpose_zero, hi, neg_neg, Matrix.mul_neg,
    fromBlocks_multiply, Matrix.one_mul, Matrix.zero_mul, add_zero,
    Matrix.mul_one, Matrix.mul_zero, Matrix.mul_assoc]
  simp [add_comm]

omit [Fintype n] [DecidableEq n] in
theorem skewSchur_transpose (A : Matrix m m R) [Invertible A]
    (B : Matrix m n R) (D : Matrix n n R) (hA : A.transpose = -A)
    (hD : D.transpose = -D) : (skewSchur A B D).transpose = -skewSchur A B D := by
  simp only [skewSchur, transpose_add, transpose_mul, transpose_transpose,
    transpose_invOf_skew A hA, hD, Matrix.mul_neg, Matrix.neg_mul, neg_add_rev]
  rw [Matrix.mul_assoc]
  abel

section Rank

variable {K : Type*} [Field K]

omit [DecidableEq m] [DecidableEq n] in
/-- The rank of a block diagonal matrix is the sum of its block ranks. -/
theorem rank_blockDiagonal (A : Matrix m m K) (D : Matrix n n K) :
    (fromBlocks A 0 0 D).rank = A.rank + D.rank := by
  let e := LinearEquiv.sumArrowLequivProdArrow m n K K
  have hr : (LinearMap.range (fromBlocks A 0 0 D).mulVecLin).map e.toLinearMap =
      (LinearMap.range A.mulVecLin).prod (LinearMap.range D.mulVecLin) := by
    ext y
    constructor
    · rintro ⟨x, ⟨v, rfl⟩, rfl⟩
      exact ⟨⟨v ∘ Sum.inl, by ext i; simp [e, fromBlocks_mulVec]⟩,
        ⟨v ∘ Sum.inr, by ext i; simp [e, fromBlocks_mulVec]⟩⟩
    · rintro ⟨⟨v, hv⟩, ⟨w, hw⟩⟩
      refine ⟨(fromBlocks A 0 0 D).mulVecLin (Sum.elim v w), ⟨_, rfl⟩, ?_⟩
      ext i <;> simp [e, fromBlocks_mulVec] <;>
        first | exact congrFun hv i | exact congrFun hw i
  rw [Matrix.rank, ← e.finrank_map_eq, hr]
  rw [(Submodule.prodEquiv _ _).finrank_eq, Module.finrank_prod]
  rfl

omit [Fintype m] [DecidableEq m] in
theorem rank_eq_zero_iff (A : Matrix m n K) : A.rank = 0 ↔ A = 0 := by
  rw [Matrix.rank, Submodule.finrank_eq_zero, LinearMap.range_eq_bot]
  constructor
  · intro h
    have hh : A.mulVecLin = (0 : Matrix m n K).mulVecLin := by simpa using h
    ext i j
    have hentry := congrArg (fun f => f (Pi.single j 1) i) hh
    simpa using hentry
  · rintro rfl
    exact Matrix.mulVecLin_zero

/-- An invertible alternating pivot contributes its full size to the rank. -/
theorem rank_skewSchur (A : Matrix m m K) [Invertible A]
    (B : Matrix m n K) (D : Matrix n n K) (hA : A.transpose = -A) :
    (fromBlocks A B (-B.transpose) D).rank =
      Fintype.card m + (skewSchur A B D).rank := by
  have hp : IsUnit (schurEliminator A B).det := by
    rw [schurEliminator_det]
    exact isUnit_one
  have hpt : IsUnit (schurEliminator A B).transpose.det := by
    simpa only [Matrix.det_transpose] using hp
  have hc := congrArg Matrix.rank (skewSchur_congruence A B D hA)
  rw [Matrix.rank_mul_eq_left_of_isUnit_det _ _ hp,
    Matrix.rank_mul_eq_right_of_isUnit_det _ _ hpt,
    rank_blockDiagonal, Matrix.rank_of_isUnit _ (isUnit_of_invertible A)] at hc
  exact hc

/-- On this chart the rank drops to the pivot size precisely when the
residual Schur block vanishes. -/
theorem rank_le_pivot_iff (A : Matrix m m K) [Invertible A]
    (B : Matrix m n K) (D : Matrix n n K) (hA : A.transpose = -A) :
    (fromBlocks A B (-B.transpose) D).rank ≤ Fintype.card m ↔
      skewSchur A B D = 0 := by
  rw [rank_skewSchur A B D hA]
  constructor
  · intro h
    exact (rank_eq_zero_iff _).mp (by omega)
  · intro h
    simp [h]

end Rank

/-- Three entries encode an alternating three-square matrix. -/
def alternatingThree (a b c : R) : Matrix (Fin 3) (Fin 3) R :=
  ![![0, a, b], ![-a, 0, c], ![-b, -c, 0]]

theorem alternatingThree_transpose (a b c : R) :
    (alternatingThree a b c).transpose = -alternatingThree a b c := by
  ext i j
  simp only [Matrix.transpose_apply, Matrix.neg_apply]
  fin_cases i <;> fin_cases j <;> simp [alternatingThree]

theorem alternatingThree_eq_zero_iff (a b c : R) :
    alternatingThree a b c = 0 ↔ a = 0 ∧ b = 0 ∧ c = 0 := by
  constructor
  · intro h
    exact ⟨congrArg (fun M => M 0 1) h, congrArg (fun M => M 0 2) h,
      congrArg (fun M => M 1 2) h⟩
  · rintro ⟨rfl, rfl, rfl⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [alternatingThree]

/-- A skew matrix with diagonal zero is determined by these three entries. -/
theorem threeMatrix_eq_alternatingThree (D : Matrix (Fin 3) (Fin 3) R)
    (hD : D.transpose = -D) (hdiag : ∀ i, D i i = 0) :
    D = alternatingThree (D 0 1) (D 0 2) (D 1 2) := by
  have hskew (i j : Fin 3) : D j i = -D i j := congrArg (fun M => M i j) hD
  ext i j
  fin_cases i <;> fin_cases j <;> simp [alternatingThree, hdiag] <;> apply hskew

/-- In characteristic zero, skewness already forces zero diagonal. -/
theorem skew_diag_zero [IsDomain R] [CharZero R] {ι : Type*}
    (D : Matrix ι ι R) (hD : D.transpose = -D) (i : ι) : D i i = 0 := by
  have h : D i i = -D i i := congrArg (fun M => M i i) hD
  have hh : (2 : R) * D i i = 0 := by
    linear_combination h
  exact (mul_eq_zero.mp hh).resolve_left two_ne_zero

theorem skewThree_eq_zero_iff [IsDomain R] [CharZero R]
    (D : Matrix (Fin 3) (Fin 3) R) (hD : D.transpose = -D) :
    D = 0 ↔ D 0 1 = 0 ∧ D 0 2 = 0 ∧ D 1 2 = 0 := by
  conv_lhs => rw [threeMatrix_eq_alternatingThree D hD (skew_diag_zero D hD)]
  exact alternatingThree_eq_zero_iff _ _ _

/-- Exactly the three independent residual equations govern rank on a
three-square Schur chart. -/
theorem rank_le_pivot_iff_threeEntries {K : Type*} [Field K] [CharZero K]
    (A : Matrix m m K) [Invertible A] (B : Matrix m (Fin 3) K)
    (D : Matrix (Fin 3) (Fin 3) K) (hA : A.transpose = -A)
    (hD : D.transpose = -D) :
    (fromBlocks A B (-B.transpose) D).rank ≤ Fintype.card m ↔
      skewSchur A B D 0 1 = 0 ∧ skewSchur A B D 0 2 = 0 ∧
        skewSchur A B D 1 2 = 0 := by
  rw [rank_le_pivot_iff A B D hA]
  exact skewThree_eq_zero_iff _ (skewSchur_transpose A B D hA hD)

end FrobergFour.Incidence

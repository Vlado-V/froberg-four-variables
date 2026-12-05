module

public import FrobergFour.Mixed.ShiftedMatrixCoefficients
public import FrobergFour.Mixed.PfaffianGeometryDeletion
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.Data.Fintype.Sum

/-! Separating the two sets of columns in a shifted augmentation and
transporting its rank to independently generic coefficient fields. -/

@[expose] public section

noncomputable section

namespace FrobergFourMixed

open Module Matrix MvPolynomial
open scoped BigOperators

variable {K I J J' : Type*} [Field K] [Fintype J] [Fintype J'] {n : ℕ}

omit [Fintype J] [Fintype J'] in
theorem matrixHasShifts_fromCols {A : Matrix I J (Poly K n)} {B : Matrix I J' (Poly K n)}
    {a : I → ℕ} {b : J → ℕ} {c : J' → ℕ}
    (hA : MatrixHasShifts A a b) (hB : MatrixHasShifts B a c) :
    MatrixHasShifts (Matrix.fromCols A B) a (Sum.elim b c) := by
  intro i j
  cases j with
  | inl j => exact hA i j
  | inr j => exact hB i j

private theorem shiftedMatrixMap_fromCols_apply
    {A : Matrix I J (Poly K n)} {B : Matrix I J' (Poly K n)}
    {a : I → ℕ} {b : J → ℕ} {c : J' → ℕ}
    (hA : MatrixHasShifts A a b) (hB : MatrixHasShifts B a c)
    (q : ℕ) (x : ShiftedForms K n (Sum.elim b c) q) :
    shiftedMatrixMap (Matrix.fromCols A B) a (Sum.elim b c) q x =
      shiftedMatrixMap A a b q (fun j => x (Sum.inl j)) +
      shiftedMatrixMap B a c q (fun k => x (Sum.inr k)) := by
  funext i
  apply Subtype.ext
  have h := congrFun (shiftedMatrixMap_val (matrixHasShifts_fromCols hA hB) q x) i
  rw [h]
  let xL : ShiftedForms K n b q := fun j => x (Sum.inl j)
  let xR : ShiftedForms K n c q := fun k => x (Sum.inr k)
  change _ = (shiftedMatrixMap A a b q xL i).val + (shiftedMatrixMap B a c q xR i).val
  rw [congrFun (shiftedMatrixMap_val hA q xL) i, congrFun (shiftedMatrixMap_val hB q xR) i]
  simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
    Matrix.fromCols_apply_inl, Matrix.fromCols_apply_inr, xL, xR]

/-- The range of an augmented homogeneous matrix is the sum of the two
projected shifted ranges, including in degrees below some column shifts. -/
theorem shiftedMatrixMap_fromCols_range
    {A : Matrix I J (Poly K n)} {B : Matrix I J' (Poly K n)}
    {a : I → ℕ} {b : J → ℕ} {c : J' → ℕ}
    (hA : MatrixHasShifts A a b) (hB : MatrixHasShifts B a c) (q : ℕ) :
    (shiftedMatrixMap (Matrix.fromCols A B) a (Sum.elim b c) q).range =
      (shiftedMatrixMap A a b q).range ⊔ (shiftedMatrixMap B a c q).range := by
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    rw [shiftedMatrixMap_fromCols_apply hA hB q x]
    apply Submodule.add_mem
    · exact Submodule.mem_sup_left (LinearMap.mem_range_self _ _)
    · exact Submodule.mem_sup_right (LinearMap.mem_range_self _ _)
  · intro hy
    obtain ⟨_, ⟨x, rfl⟩, _, ⟨z, rfl⟩, rfl⟩ := Submodule.mem_sup.mp hy
    let w : ShiftedForms K n (Sum.elim b c) q :=
      Sum.rec (motive := fun j => Multipliers K n (Sum.elim b c j) q) x z
    exact ⟨w, shiftedMatrixMap_fromCols_apply hA hB q w⟩

omit [Fintype J] [Fintype J'] in
theorem fromCols_submatrix_rows {I' R : Type*} {A : Matrix I J R} {B : Matrix I J' R}
    (i : I' → I) :
    (Matrix.fromCols A B).submatrix i id =
    Matrix.fromCols (A.submatrix i id) (B.submatrix i id) := by
  apply Matrix.ext
  intro i j
  cases j <;> rfl

omit [Fintype J'] in
theorem shiftedProjection_comp_shiftedMatrixMap [CharZero K] {d : ℕ}
    {A : Matrix (OddIndex d) J (Poly K n)} {a : OddIndex d → ℕ} {b : J → ℕ}
    (hA : MatrixHasShifts A a b) (q : ℕ) (T : Set (OddIndex d)) :
    (shiftedProjection a q T).comp (shiftedMatrixMap A a b q) =
      shiftedMatrixMap (A.submatrix Subtype.val id) (fun i : T => a i.val) b q := by
  apply LinearMap.ext
  intro x
  funext i
  apply Subtype.ext
  have hM : MatrixHasShifts (A.submatrix (Subtype.val : T → _) id)
      (fun i : T => a i.val) b := fun i j => hA i.val j
  rw [LinearMap.comp_apply, shiftedProjection_apply,
    congrFun (shiftedMatrixMap_val hA q x) i.val,
    congrFun (shiftedMatrixMap_val hM q x) i]
  rfl

variable [Fintype I]

/-- A rank witness on a polynomial family gives surjectivity over any
field containing its coefficient ring injectively. This allows the
coefficient field to be split into value and tail parameters. -/
theorem shiftedSurjective_of_injective_coefficient_map
    {σ L F : Type*} [Field L] [Infinite L] [Field F]
    (M : Matrix I J (MvPolynomial (Fin n) (MvPolynomial σ K)))
    (a : I → ℕ) (b : J → ℕ) (q : ℕ) (f : K →+* L) (x : σ → L)
    (φ : MvPolynomial σ K →+* F) (hφ : Function.Injective φ)
    (hs : MatrixHasShifts (M.map (MvPolynomial.map (eval₂Hom f x))) a b)
    (hg : MatrixHasShifts (M.map (MvPolynomial.map φ)) a b)
    (hS : Function.Surjective (shiftedMatrixMap
      (M.map (MvPolynomial.map (eval₂Hom f x))) a b q)) :
    Function.Surjective (shiftedMatrixMap (M.map (MvPolynomial.map φ)) a b q) := by
  classical
  let C := shiftedCoefficientMatrix M a b q
  let E := FractionRing (MvPolynomial σ K)
  have hle := specialization_rank_le_fraction_rank (F := E) C f x
  have he : eval₂Hom (φ.comp MvPolynomial.C) (φ ∘ MvPolynomial.X) = φ := by
    apply MvPolynomial.ringHom_ext
    · intro k
      simp
    · intro i
      simp
  obtain ⟨D, hD, hRank⟩ := matrix_rank_principal_open (F := E) C
  have hd : eval₂ (φ.comp MvPolynomial.C) (φ ∘ MvPolynomial.X) D ≠ 0 := by
    change eval₂Hom _ _ D ≠ 0
    rw [he]
    exact fun h => hD (hφ (h.trans (map_zero φ).symm))
  have heq := hRank (φ.comp MvPolynomial.C) (φ ∘ MvPolynomial.X) hd
  change (C.map (eval₂Hom (φ.comp MvPolynomial.C) (φ ∘ MvPolynomial.X))).rank = _ at heq
  rw [he] at heq
  rw [← heq] at hle
  change ((shiftedCoefficientMatrix M a b q).map (eval₂Hom f x)).rank ≤
    ((shiftedCoefficientMatrix M a b q).map φ).rank at hle
  rw [shiftedCoefficientMatrix_map, shiftedCoefficientMatrix_map,
    shiftedCoefficientMatrix_rank _ _ _ hs, shiftedCoefficientMatrix_rank _ _ _ hg,
    LinearMap.range_eq_top.mpr hS, finrank_top,
    Module.finrank_eq_card_basis (shiftedBasis L n a q),
    ← Module.finrank_eq_card_basis (shiftedBasis F n a q)] at hle
  exact LinearMap.range_eq_top.mp (Submodule.eq_top_of_finrank_eq
    (le_antisymm (Submodule.finrank_le _) hle))

end FrobergFourMixed

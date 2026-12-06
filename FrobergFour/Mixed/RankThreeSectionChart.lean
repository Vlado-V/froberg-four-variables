module

public import FrobergFour.IncidencePfaffianChart
public import FrobergFour.Mixed.RankThreeSectionCoordinates
public import FrobergFour.Mixed.RankThreeSection
public import FrobergFour.PfaffianBlock
public import FrobergFour.PfaffianResolution
public import FrobergFour.PfaffianDeterminant
public import Mathlib.Data.Matrix.ColumnRowPartitioned

/-! The residual skew form on the three-dimensional kernel of a
rectangular map. These identities describe the section on a chart where a
square submatrix of that map is invertible. -/

@[expose] public section

noncomputable section

open scoped BigOperators
open Matrix

namespace FrobergFour.Mixed.RankThree

open FrobergFour.Incidence

variable {R I J : Type*} [CommRing R] [Fintype I] [Fintype J]
variable [DecidableEq I] [DecidableEq J]

/-- Alternating pivot over an invertible square minor of the rectangular
map. -/
def sectionPivot (A U : Matrix I I R) : Matrix (I ⊕ I) (I ⊕ I) R :=
  fromBlocks U (-A.transpose) A 0

omit [Fintype I] [DecidableEq I] in
theorem sectionPivot_transpose (A U : Matrix I I R) (hU : U.transpose = -U) :
    (sectionPivot A U).transpose = -(sectionPivot A U) := by
  rw [sectionPivot, fromBlocks_transpose, fromBlocks_neg, hU, transpose_neg,
    transpose_transpose, transpose_zero, neg_neg, neg_zero]

/-- The inverse of the skew pivot has zero upper-left block. -/
def sectionPivotInverse (A U : Matrix I I R) [Invertible A] :
    Matrix (I ⊕ I) (I ⊕ I) R :=
  fromBlocks 0 (⅟A) (-(⅟A).transpose) ((⅟A).transpose * U * ⅟A)

@[instance_reducible]
def sectionPivotInvertible (A U : Matrix I I R) [Invertible A] :
    Invertible (sectionPivot A U) where
  invOf := sectionPivotInverse A U
  invOf_mul_self := by
    have ht : (⅟A).transpose * A.transpose = 1 := by
      rw [← transpose_mul, mul_invOf_self, transpose_one]
    simp only [sectionPivot, sectionPivotInverse, fromBlocks_multiply, Matrix.zero_mul,
      Matrix.mul_zero, zero_add, Matrix.mul_neg, Matrix.neg_mul, neg_neg, neg_zero,
      invOf_mul_self, Matrix.mul_assoc, Matrix.mul_one,
      add_zero, ht, neg_add_cancel, fromBlocks_one]
  mul_invOf_self := by
    have ht : A.transpose * (⅟A).transpose = 1 := by
      rw [← transpose_mul, invOf_mul_self, transpose_one]
    simp only [sectionPivot, sectionPivotInverse, fromBlocks_multiply, Matrix.zero_mul,
      Matrix.mul_zero, zero_add, Matrix.mul_neg, Matrix.neg_mul, neg_neg,
      mul_invOf_self, ← Matrix.mul_assoc,
      add_zero, ht, Matrix.one_mul, add_neg_cancel, fromBlocks_one]

/-- Restriction of the top alternating matrix to the graph of the kernel.
Its last summand is the free three-by-three skew block. -/
def sectionResidual (A U : Matrix I I R) [Invertible A] (D V : Matrix I J R)
    (W : Matrix J J R) : Matrix J J R :=
  let T := ⅟A * D
  W + V.transpose * T - T.transpose * V + T.transpose * U * T

omit [Fintype J] [DecidableEq J] in
/-- The Schur complement is linear in the alternating matrix, including
the unrestricted block (W) with coefficient one. -/
theorem skewSchur_sectionPivot (A U : Matrix I I R) [Invertible A] (D V : Matrix I J R)
    (W : Matrix J J R) :
    letI := sectionPivotInvertible A U
    skewSchur (sectionPivot A U) (fromRows V D) W = sectionResidual A U D V W := by
  let := sectionPivotInvertible A U
  change W + (fromRows V D).transpose * sectionPivotInverse A U * fromRows V D = _
  rw [sectionResidual, sectionPivotInverse]
  simp only [transpose_fromRows, Matrix.fromCols_mul_fromBlocks, Matrix.fromCols_mul_fromRows,
    Matrix.mul_zero, zero_add, Matrix.mul_neg, Matrix.neg_mul, Matrix.transpose_mul,
    Matrix.add_mul, Matrix.mul_assoc, sub_eq_add_neg]
  abel


section Rational

open FrobergFour.Pfaffian FrobergFour.PfaffianCongruence

variable [Algebra ℚ R] {b : ℕ}

/-- The pivot Pfaffian depends only on the invertible minor of the
rectangular map and is independent of the source skew entries. -/
theorem sectionPivot_pfaffian (A U : Matrix (Fin b) (Fin b) R)
    [Invertible A] (hU : U.transpose = -U) (e : Fin (2*b) ≃ Fin b ⊕ Fin b) :
    pfaffian R b ((sectionPivot A U).submatrix e e) =
      pfaffian R b ((sectionPivot A 0).submatrix e e) := by
  let q := invNat R 2
  let T := q • ((⅟A).transpose * U)
  let P : Matrix (Fin b ⊕ Fin b) (Fin b ⊕ Fin b) R := fromBlocks 1 0 T 1
  have hA : A.transpose * (⅟A).transpose = 1 := by
    rw [← transpose_mul, invOf_mul_self, transpose_one]
  have hAT : A.transpose * T = q • U := by
    dsimp only [T]
    rw [Matrix.mul_smul, ← Matrix.mul_assoc, hA, Matrix.one_mul]
  have hTA : T.transpose * A = -(q • U) := by
    calc
      _ = (A.transpose * T).transpose := by rw [Matrix.transpose_mul, Matrix.transpose_transpose]
      _ = _ := by rw [hAT, Matrix.transpose_smul, hU, smul_neg]
  have hz : U + -(A.transpose * T) + T.transpose * A = 0 := by
    rw [hAT, hTA]
    have ht : q • U + q • U = U := by
      rw [← add_smul, invNat_two_add, one_smul]
    calc
      _ = (q • U + q • U) + -(q • U) + -(q • U) :=
        congrArg (fun x => x + -(q • U) + -(q • U)) ht.symm
      _ = 0 := by abel
  have hP : P.transpose * sectionPivot A U * P = sectionPivot A 0 := by
    simp only [P, sectionPivot, fromBlocks_transpose, Matrix.transpose_one,
      Matrix.transpose_zero, Matrix.fromBlocks_multiply, Matrix.one_mul, Matrix.zero_mul,
      Matrix.mul_one, Matrix.mul_zero, neg_zero, add_zero, zero_add, Matrix.neg_mul, Matrix.mul_neg]
    rw [show U + T.transpose * A + -(A.transpose * T) = 0 by rw [add_right_comm]; exact hz]
  have hdet : (P.submatrix e e).det = 1 := by
    rw [Matrix.det_submatrix_equiv_self]
    simp [P]
  have he := pfaffian_congruence R b (P.submatrix e e) ((sectionPivot A U).submatrix e e)
  rw [hdet, one_mul] at he
  rw [Matrix.transpose_submatrix, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv,
    hP] at he
  exact he.symm

/-- On a pivot chart the ideal of the section is generated by the
three entries of the residual alternating form. -/
theorem sectionChart_ideal (A U : Matrix (Fin b) (Fin b) R)
    [Invertible A] (hU : U.transpose = -U) (D V : Matrix (Fin b) (Fin 3) R)
    (W : Matrix (Fin 3) (Fin 3) R) (hW : W.transpose = -W)
    (e : Fin (2*b) ≃ Fin b ⊕ Fin b) (f : Fin (2*b+3) ≃ Fin (2*b) ⊕ Fin 3) :
    FrobergFour.PfaffianResolution.maximalPfaffianIdeal R (b+1)
      (schurChartMatrix R b ((sectionPivot A U).submatrix e e) ((fromRows V D).submatrix e id) W f) =
        Ideal.span (Set.range (threeEntries (sectionResidual A U D V W))) := by
  let := sectionPivotInvertible A U
  let := Matrix.submatrixEquivInvertible (sectionPivot A U) e e
  have ht : ((sectionPivot A U).submatrix e e).transpose = -((sectionPivot A U).submatrix e e) := by
    rw [Matrix.transpose_submatrix, sectionPivot_transpose A U hU]
    rfl
  have hEq : skewSchur ((sectionPivot A U).submatrix e e) ((fromRows V D).submatrix e id) W =
      sectionResidual A U D V W := by
    rw [← skewSchur_sectionPivot A U D V W]
    change W + (((fromRows V D).submatrix e id).transpose *
      (sectionPivotInverse A U).submatrix e e * (fromRows V D).submatrix e id) = _
    rw [Matrix.transpose_submatrix, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv]
    rfl
  unfold FrobergFour.PfaffianResolution.maximalPfaffianIdeal
  rw [maximalPfaffianIdeal_schur R b _ _ W f ht hW, hEq, range_threeEntries]


omit [Algebra ℚ R] in
/-- Reindexing the Schur operation does not change its residual form. -/
theorem skewSchur_reindexed_sectionPivot (A U : Matrix (Fin b) (Fin b) R)
    [Invertible A] (D V : Matrix (Fin b) (Fin 3) R)
    (W : Matrix (Fin 3) (Fin 3) R) (e : Fin (2*b) ≃ Fin b ⊕ Fin b) :
    letI := sectionPivotInvertible A U
    letI := Matrix.submatrixEquivInvertible (sectionPivot A U) e e
    skewSchur ((sectionPivot A U).submatrix e e) ((fromRows V D).submatrix e id) W =
      sectionResidual A U D V W := by
  let := sectionPivotInvertible A U
  let := Matrix.submatrixEquivInvertible (sectionPivot A U) e e
  rw [← skewSchur_sectionPivot A U D V W]
  change W + (((fromRows V D).submatrix e id).transpose *
    (sectionPivotInverse A U).submatrix e e * (fromRows V D).submatrix e id) = _
  rw [Matrix.transpose_submatrix, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv]
  rfl

/-- In the three free coordinates, the section is the vector of signed
entries of the residual form, times a unit independent of the source skew
entries. -/
theorem sectionChart_freeCoordinates (A U : Matrix (Fin b) (Fin b) R)
    [Invertible A] (hU : U.transpose = -U) (D V : Matrix (Fin b) (Fin 3) R)
    (W : Matrix (Fin 3) (Fin 3) R) (hW : W.transpose = -W)
    (e : Fin (2*b) ≃ Fin b ⊕ Fin b) (f : Fin (2*b+3) ≃ Fin (2*b) ⊕ Fin 3)
    (i : Fin 3) :
    signedMaximalPfaffians R (b+1)
      (schurChartMatrix R b ((sectionPivot A U).submatrix e e)
        ((fromRows V D).submatrix e id) W f) (f.symm (.inr i)) =
      (PfaffianBlock.blockOrientation R b f * pfaffian R b ((sectionPivot A 0).submatrix e e)) *
        signedMaximalPfaffians R 1 (sectionResidual A U D V W) i := by
  let C := (sectionPivot A U).submatrix e e
  let B := (fromRows V D).submatrix e id
  let := sectionPivotInvertible A U
  let := Matrix.submatrixEquivInvertible (sectionPivot A U) e e
  have ht : C.transpose = -C := by
    dsimp only [C]
    rw [Matrix.transpose_submatrix, sectionPivot_transpose A U hU]
    rfl
  let M := schurChartMatrix R b C B W f
  let P := (schurEliminator C B).submatrix f f
  have hPD : P.det = 1 := by
    rw [Matrix.det_submatrix_equiv_self, schurEliminator_det]
  have hProw (z : Fin (2*b+3)) : P (f.symm (.inr i)) z =
      if z = f.symm (.inr i) then 1 else 0 := by
    have hiff : f z = Sum.inr i ↔ z = f.symm (.inr i) := f.eq_symm_apply.symm
    cases hz : f z with
    | inl j =>
      simp [P, schurEliminator, hz, ← hiff]
    | inr j =>
      simp [P, schurEliminator, hz, ← hiff, eq_comm, Matrix.one_apply]
  have hvec := congrFun (maximalPfaffians_congruence R (b+1) P M
    (schurChartMatrix_skew R b C B W f ht hW)) (f.symm (.inr i))
  rw [hPD, one_smul] at hvec
  have hdiag : P.transpose * M * P = PfaffianBlock.blockThree R b C (skewSchur C B W) f :=
    schurChartMatrix_congruence R b C B W f ht
  rw [hdiag] at hvec
  have hentry : signedMaximalPfaffians R (b+1) M (f.symm (.inr i)) =
      signedMaximalPfaffians R (b+1) (PfaffianBlock.blockThree R b C (skewSchur C B W) f)
        (f.symm (.inr i)) := by
    symm
    simpa [Matrix.mulVec, dotProduct, hProw, ite_mul] using hvec
  rw [show schurChartMatrix R b C B W f = M from rfl, hentry,
    PfaffianBlock.maximalPfaffians_blockThree_right R b C (skewSchur C B W)
      (fun j k => congrArg (fun N => N k j) ht)
      (fun j k => congrArg (fun N => N k j) (skewSchur_transpose C B W ht hW)),
    show skewSchur C B W = sectionResidual A U D V W from
      skewSchur_reindexed_sectionPivot A U D V W e,
    show pfaffian R b C = pfaffian R b ((sectionPivot A 0).submatrix e e) from
      sectionPivot_pfaffian A U hU e]


/-- An ordering of the doubled pivot rows, leaving the three free columns
in their specified order. -/
def sectionEvenIndex (b : ℕ) : Fin (2*b) ≃ Fin b ⊕ Fin b :=
  (Fintype.equivFinOfCardEq (by
    rw [Fintype.card_sum, Fintype.card_fin, two_mul])).symm

def sectionChartIndex (p : Fin (b+3) ≃ Fin b ⊕ Fin 3) :
    Fin (2*b+3) ≃ Fin (2*b) ⊕ Fin 3 :=
  (sectionIndex b).trans ((Equiv.sumCongr p (Equiv.refl _)).trans
    ((Equiv.sumAssoc _ _ _).trans ((Equiv.sumCongr (Equiv.refl _)
      (Equiv.sumComm _ _)).trans ((Equiv.sumAssoc _ _ _).symm.trans
        (Equiv.sumCongr (sectionEvenIndex b).symm (Equiv.refl _))))))

omit [Algebra ℚ R] in
/-- Place the square pivot and its paired row vertices first. -/
theorem sectionMatrix_chart (B : Matrix (Fin (b+3)) (Fin (b+3)) R)
    (A : Matrix (Fin b) (Fin (b+3)) R) (hB : B.transpose = -B)
    (p : Fin (b+3) ≃ Fin b ⊕ Fin 3) :
    let i := fun j => p.symm (Sum.inl j)
    let j := fun k => p.symm (Sum.inr k)
    sectionMatrix B A =
      schurChartMatrix R b
        ((sectionPivot (A.submatrix id i) (B.submatrix i i)).submatrix
          (sectionEvenIndex b) (sectionEvenIndex b))
        ((fromRows (B.submatrix i j) (A.submatrix id j)).submatrix (sectionEvenIndex b) id)
        (B.submatrix j j) (sectionChartIndex p) := by
  dsimp only
  ext i j
  have hSkew (k l : Fin (b+3)) : -B k l = B l k := by
    exact (congrArg (fun M : Matrix (Fin (b+3)) (Fin (b+3)) R => M k l) hB).symm
  cases hi : sectionIndex b i with
  | inl i' =>
    cases hip : p i' with
    | inl i0 =>
      cases hj : sectionIndex b j with
      | inl j' =>
        cases hjp : p j' <;>
          simp [sectionMatrix, sectionChartIndex, schurChartMatrix, sectionPivot, hi, hj, hip, hjp] <;> simp [← hip, ← hjp]
      | inr j' =>
        simp [sectionMatrix, sectionChartIndex, schurChartMatrix, sectionPivot, hi, hj, hip]
        simp [← hip]
    | inr i0 =>
      cases hj : sectionIndex b j with
      | inl j' =>
        cases hjp : p j' <;>
          simp [sectionMatrix, sectionChartIndex, schurChartMatrix, sectionPivot, hi, hj, hip, hjp] <;> simp [← hip, ← hjp, hSkew]
      | inr j' =>
        simp [sectionMatrix, sectionChartIndex, schurChartMatrix, sectionPivot, hi, hj, hip]
        simp [← hip]
  | inr i' =>
    cases hj : sectionIndex b j with
    | inl j' =>
      cases hjp : p j' <;>
        simp [sectionMatrix, sectionChartIndex, schurChartMatrix, sectionPivot, hi, hj, hjp] <;>
          simp [← hjp]
    | inr j' =>
      simp [sectionMatrix, sectionChartIndex, schurChartMatrix, sectionPivot, hi, hj]

theorem sectionChartIndex_free (p : Fin (b+3) ≃ Fin b ⊕ Fin 3) (i : Fin 3) :
    (sectionChartIndex p).symm (Sum.inr i) =
      (sectionIndex b).symm (Sum.inl (p.symm (.inr i))) := by
  apply (sectionChartIndex p).injective
  simp [sectionChartIndex]


/-- Unit factor between the three free evaluations and the residual form. -/
def sectionChartFactor (A : Matrix (Fin b) (Fin b) R)
    (p : Fin (b+3) ≃ Fin b ⊕ Fin 3) : R :=
  PfaffianBlock.blockOrientation R b (sectionChartIndex p) *
    pfaffian R b ((sectionPivot A 0).submatrix (sectionEvenIndex b) (sectionEvenIndex b))

theorem sectionChartFactor_isUnit (A : Matrix (Fin b) (Fin b) R) [Invertible A]
    (p : Fin (b+3) ≃ Fin b ⊕ Fin 3) : IsUnit (sectionChartFactor A p) := by
  let := sectionPivotInvertible A 0
  let := Matrix.submatrixEquivInvertible (sectionPivot A 0) (sectionEvenIndex b) (sectionEvenIndex b)
  have h := sectionPivot_transpose A 0 (by rw [Matrix.transpose_zero, neg_zero])
  have ht : ((sectionPivot A 0).submatrix (sectionEvenIndex b) (sectionEvenIndex b)).transpose =
      -((sectionPivot A 0).submatrix (sectionEvenIndex b) (sectionEvenIndex b)) := by
    rw [Matrix.transpose_submatrix, h]
    rfl
  exact (PfaffianBlock.blockOrientation_isUnit R b (sectionChartIndex p)).mul
    (PfaffianDeterminant.isUnit_pfaffian_of_invertible R b _ (fun i j =>
      congrArg (fun N => N j i) ht))

/-- The actual section coordinates on the free columns are obtained from
the three signed residual entries. -/
theorem sectionCoordinates_on_chart
    (B : Matrix (Fin (b+3)) (Fin (b+3)) R) (hB : B.transpose = -B)
    (A : Matrix (Fin b) (Fin (b+3)) R) (p : Fin (b+3) ≃ Fin b ⊕ Fin 3)
    [Invertible (A.submatrix id (fun k => p.symm (.inl k)))] (k : Fin 3) :
    let i := fun j => p.symm (.inl j)
    let j := fun m => p.symm (.inr m)
    sectionCoordinates B A (j k) =
      sectionChartFactor (A.submatrix id i) p *
        signedMaximalPfaffians R 1
          (sectionResidual (A.submatrix id i) (B.submatrix i i)
            (A.submatrix id j) (B.submatrix i j) (B.submatrix j j)) k := by
  dsimp only
  let i := fun j => p.symm (Sum.inl j)
  let j := fun m => p.symm (Sum.inr m)
  have htranspose {κ : Type} (a : κ → Fin (b+3)) :
      (B.submatrix a a).transpose = -(B.submatrix a a) := by
    rw [Matrix.transpose_submatrix, hB]
    rfl
  rw [sectionCoordinates, ← sectionChartIndex_free, sectionMatrix_chart B A hB p]
  exact sectionChart_freeCoordinates (A.submatrix id i) (B.submatrix i i) (htranspose i)
    (A.submatrix id j) (B.submatrix i j) (B.submatrix j j) (htranspose j)
    (sectionEvenIndex b) (sectionChartIndex p) k


omit [Algebra ℚ R] in
private theorem submatrix_add_apply {X Y : Type}
    (M N : Matrix (Fin (b+3)) (Fin (b+3)) R)
    (i : X → Fin (b+3)) (j : Y → Fin (b+3)) :
    (M + N).submatrix i j = M.submatrix i j + N.submatrix i j := rfl

omit [Algebra ℚ R] in
private theorem submatrix_smul_apply {X Y : Type} (c : R)
    (M : Matrix (Fin (b+3)) (Fin (b+3)) R)
    (i : X → Fin (b+3)) (j : Y → Fin (b+3)) :
    (c • M).submatrix i j = c • M.submatrix i j := rfl

/-- The residual matrices depend linearly on the source matrix. -/
def sectionResidualMap
    (A : Matrix (Fin b) (Fin (b+3)) R) (p : Fin (b+3) ≃ Fin b ⊕ Fin 3)
    [Invertible (A.submatrix id (fun k => p.symm (.inl k)))] :
    Matrix (Fin (b+3)) (Fin (b+3)) R →ₗ[R] Matrix (Fin 3) (Fin 3) R where
  toFun B :=
    let i := fun j => p.symm (.inl j)
    let j := fun k => p.symm (.inr k)
    sectionResidual (A.submatrix id i) (B.submatrix i i) (A.submatrix id j)
      (B.submatrix i j) (B.submatrix j j)
  map_add' B B' := by
    dsimp only [sectionResidual]
    simp only [submatrix_add_apply, Matrix.transpose_add, Matrix.add_mul, Matrix.mul_add]
    abel
  map_smul' c B := by
    dsimp only [sectionResidual]
    simp only [submatrix_smul_apply, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul,
      smul_add, smul_sub, RingHom.id_apply]

omit [Algebra ℚ R] in
theorem sectionResidualMap_skew
    (A : Matrix (Fin b) (Fin (b+3)) R) (p : Fin (b+3) ≃ Fin b ⊕ Fin 3)
    [Invertible (A.submatrix id (fun k => p.symm (.inl k)))]
    (B : Matrix (Fin (b+3)) (Fin (b+3)) R) (hB : B.transpose = -B) :
    (sectionResidualMap A p B).transpose = -(sectionResidualMap A p B) := by
  let i := fun j => p.symm (Sum.inl j)
  let j := fun k => p.symm (Sum.inr k)
  have htranspose {κ : Type} (a : κ → Fin (b+3)) :
      (B.submatrix a a).transpose = -(B.submatrix a a) := by
    rw [Matrix.transpose_submatrix, hB]
    rfl
  let := sectionPivotInvertible (A.submatrix id i) (B.submatrix i i)
  change (sectionResidual (A.submatrix id i) (B.submatrix i i) (A.submatrix id j)
      (B.submatrix i j) (B.submatrix j j)).transpose = _
  rw [← skewSchur_sectionPivot]
  change _ = -(sectionResidual _ _ _ _ _)
  rw [← skewSchur_sectionPivot]
  exact skewSchur_transpose _ _ _ (sectionPivot_transpose _ _ (htranspose i)) (htranspose j)

/-- The three signed entries in their kernel-coordinate order. -/
def signedResidualEntries : Matrix (Fin 3) (Fin 3) R →ₗ[R] (Fin 3 → R) where
  toFun S := ![S 1 2, -S 0 2, S 0 1]
  map_add' S T := by
    funext i
    fin_cases i <;> simp [add_comm]
  map_smul' c S := by
    funext i
    fin_cases i <;> simp [mul_neg]

/-- On the free coordinates the section construction is a composite of
linear maps in the skew source entries. -/
theorem sectionCoordinates_eq_linear_on_chart
    (B : Matrix (Fin (b+3)) (Fin (b+3)) R) (hB : B.transpose = -B)
    (A : Matrix (Fin b) (Fin (b+3)) R) (p : Fin (b+3) ≃ Fin b ⊕ Fin 3)
    [Invertible (A.submatrix id (fun k => p.symm (.inl k)))] (k : Fin 3) :
    sectionCoordinates B A (p.symm (.inr k)) =
      sectionChartFactor (A.submatrix id (fun j => p.symm (.inl j))) p *
        signedResidualEntries (sectionResidualMap A p B) k := by
  rw [sectionCoordinates_on_chart B hB A p k]
  change _ * signedMaximalPfaffians R 1 (sectionResidualMap A p B) k = _
  have hR (i j : Fin 3) :
      sectionResidualMap A p B i j = -sectionResidualMap A p B j i :=
    congrArg (fun S => S j i) (sectionResidualMap_skew A p B hB)
  rw [PfaffianBlock.maximalPfaffians_three R _ hR]
  rfl

theorem sectionCoordinates_add_of_pivot
    (B C : Matrix (Fin (b+3)) (Fin (b+3)) R) (hB : B.transpose = -B) (hC : C.transpose = -C)
    (A : Matrix (Fin b) (Fin (b+3)) R) (p : Fin (b+3) ≃ Fin b ⊕ Fin 3)
    [Invertible (A.submatrix id (fun k => p.symm (.inl k)))] :
    sectionCoordinates (B + C) A = sectionCoordinates B A + sectionCoordinates C A := by
  have hBC : (B+C).transpose = -(B+C) := by rw [transpose_add, hB, hC, neg_add]
  have hkernel (S : Matrix (Fin (b+3)) (Fin (b+3)) R) (hS : S.transpose = -S) :=
    sectionCoordinates_kernel S A (fun i j => congrArg (fun M => M j i) hS)
  apply eq_of_mulVec_zero_of_free_eq A p (hkernel _ hBC)
  · rw [mulVec_add, hkernel _ hB, hkernel _ hC, add_zero]
  · intro k
    rw [Pi.add_apply, sectionCoordinates_eq_linear_on_chart (B+C) hBC A p k,
      sectionCoordinates_eq_linear_on_chart B hB A p k,
      sectionCoordinates_eq_linear_on_chart C hC A p k, map_add, map_add, Pi.add_apply, mul_add]

theorem sectionCoordinates_smul_of_pivot (c : R)
    (B : Matrix (Fin (b+3)) (Fin (b+3)) R) (hB : B.transpose = -B)
    (A : Matrix (Fin b) (Fin (b+3)) R) (p : Fin (b+3) ≃ Fin b ⊕ Fin 3)
    [Invertible (A.submatrix id (fun k => p.symm (.inl k)))] :
    sectionCoordinates (c • B) A = c • sectionCoordinates B A := by
  have hCB : (c • B).transpose = -(c • B) := by rw [transpose_smul, hB, smul_neg]
  have hkernel (S : Matrix (Fin (b+3)) (Fin (b+3)) R) (hS : S.transpose = -S) :=
    sectionCoordinates_kernel S A (fun i j => congrArg (fun M => M j i) hS)
  apply eq_of_mulVec_zero_of_free_eq A p (hkernel _ hCB)
  · rw [mulVec_smul, hkernel _ hB, smul_zero]
  · intro k
    rw [Pi.smul_apply, sectionCoordinates_eq_linear_on_chart (c • B) hCB A p k,
      sectionCoordinates_eq_linear_on_chart B hB A p k, map_smul, map_smul, Pi.smul_apply]
    simp only [smul_eq_mul]
    ring

end Rational

end FrobergFour.Mixed.RankThree

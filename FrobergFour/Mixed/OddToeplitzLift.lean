module

public import FrobergFour.Mixed.OddToeplitzBase
public import FrobergFour.Pfaffian
import Lean.Elab.Tactic.Omega

/-! Extend the split Toeplitz matrix to a full alternating matrix, and
deduce generation by its first six maximal Pfaffians in the base degree. -/

@[expose] public section

noncomputable section

namespace FrobergFourMixed

open Matrix MvPolynomial Finset
open FrobergFour.Pfaffian
open scoped BigOperators

/-- The rows remaining after the first six rows have been discarded. -/
def baseTailIndex {n : ℕ} (i : Fin (n - 6)) : Fin n := ⟨6 + i.val, by omega⟩

def baseDeletedMatrix {R : Type*} {n : ℕ} (A : Matrix (Fin n) (Fin n) R) :
    Matrix (Fin (n - 6)) (Fin n) R := A.submatrix baseTailIndex id

section Extension

open FrobergFour.CommonDeletion

variable (K : Type*) [Field K]

private def sixExterior (p q : ℕ) :
    Matrix (Fin (p + q)) (Fin 6) (Poly K 4) :=
  (exteriorColumns K p q).submatrix (rowEquiv p q).symm id

private def fullOddBlock (p q : ℕ) :
    Matrix (Fin (6 + (p + q))) (Fin (6 + (p + q))) (Poly K 4) :=
  fun i j => match finSumFinEquiv.symm i, finSumFinEquiv.symm j with
    | Sum.inl _, Sum.inl _ => 0
    | Sum.inl u, Sum.inr v => -sixExterior K p q v u
    | Sum.inr u, Sum.inl v => sixExterior K p q u v
    | Sum.inr u, Sum.inr v => finiteAlternatingBlock K p q u v

private theorem fullOddBlock_skew (p q : ℕ) :
    ∀ i j, fullOddBlock K p q i j = -fullOddBlock K p q j i := by
  intro i j
  unfold fullOddBlock
  cases hi : finSumFinEquiv.symm i <;> cases hj : finSumFinEquiv.symm j <;>
    simp only [neg_zero, neg_neg]
  exact congrFun (congrFun (finiteAlternatingBlock_skew K p q) _) _

private theorem fullOddBlock_homogeneous (p q : ℕ) :
    ∀ i j, (fullOddBlock K p q i j).IsHomogeneous 1 := by
  intro i j
  unfold fullOddBlock
  cases hi : finSumFinEquiv.symm i <;> cases hj : finSumFinEquiv.symm j
  · exact isHomogeneous_zero _ _ _
  · exact (exteriorColumns_homogeneous K p q _ _).neg
  · exact exteriorColumns_homogeneous K p q _ _
  · exact alternatingBlock_homogeneous K p q _ _

private def survivingEquiv (p q : ℕ) : Fin (6 + (p + q) - 6) ≃ Fin (p + q) :=
  finCongr (by omega)

private theorem fullOddBlock_deleted (p q : ℕ) :
    baseDeletedMatrix (fullOddBlock K p q) =
      (finiteMatrix K p q).submatrix (survivingEquiv p q)
        (finAddFlip : Fin (6 + (p + q)) ≃ Fin ((p + q) + 6)) := by
  funext i j
  have hi : baseTailIndex i = Fin.natAdd 6 (survivingEquiv p q i) := by
    apply Fin.ext
    rfl
  change fullOddBlock K p q (baseTailIndex i) j = _
  rw [hi]
  refine Fin.addCases (fun u => ?_) (fun v => ?_) j
  · simp [fullOddBlock, sixExterior, finiteMatrix, columnEquiv, FrobergFour.CommonDeletion.matrix]
  · simp [fullOddBlock, finiteMatrix, finiteAlternatingBlock, columnEquiv,
      FrobergFour.CommonDeletion.matrix]

private def fullBaseIndexEquiv (d : ℕ) (hd : 3 ≤ d) :
    Fin (2 * d + 1) ≃ Fin (6 + ((d - 2) + (d - 3))) := finCongr (by omega)

private def baseSurvivingEquiv (d : ℕ) (hd : 3 ≤ d) :
    Fin (2 * d + 1 - 6) ≃ Fin ((d - 2) + (d - 3)) := finCongr (by omega)

private def fullBaseWitness (d : ℕ) (hd : 3 ≤ d) :
    Matrix (Fin (2 * d + 1)) (Fin (2 * d + 1)) (Poly K 4) :=
  (fullOddBlock K (d - 2) (d - 3)).submatrix (fullBaseIndexEquiv d hd) (fullBaseIndexEquiv d hd)

private theorem fullBaseWitness_deleted (d : ℕ) (hd : 3 ≤ d) :
    baseDeletedMatrix (fullBaseWitness K d hd) =
      (finiteMatrix K (d - 2) (d - 3)).submatrix
        (baseSurvivingEquiv d hd) ((fullBaseIndexEquiv d hd).trans finAddFlip) := by
  funext i j
  have hi : fullBaseIndexEquiv d hd (baseTailIndex i) =
      baseTailIndex ((survivingEquiv (d - 2) (d - 3)).symm (baseSurvivingEquiv d hd i)) := by
    apply Fin.ext
    rfl
  change fullOddBlock K (d - 2) (d - 3) (fullBaseIndexEquiv d hd (baseTailIndex i))
    (fullBaseIndexEquiv d hd j) = _
  rw [hi]
  have hh := congrFun (congrFun (fullOddBlock_deleted K (d - 2) (d - 3))
    ((survivingEquiv (d - 2) (d - 3)).symm (baseSurvivingEquiv d hd i)))
    (fullBaseIndexEquiv d hd j)
  simpa only [baseDeletedMatrix, Matrix.submatrix_apply, Equiv.apply_symm_apply,
    Equiv.trans_apply, id_eq] using hh

private theorem shiftedMatrixMap_submatrix_surjective {I J I' J' : Type*}
    [Fintype J] [Fintype J'] (M : Matrix I J (Poly K 4)) (e : I' ≃ I) (f : J' ≃ J)
    (hM : MatrixHasShifts M (fun _ => 0) (fun _ => 1)) (t : ℕ)
    (h : Function.Surjective (shiftedMatrixMap M (fun _ => 0) (fun _ => 1) t)) :
    Function.Surjective (shiftedMatrixMap (M.submatrix e f) (fun _ => 0) (fun _ => 1) t) := by
  intro y'
  let y (i : I) := y' (e.symm i)
  obtain ⟨x, hx⟩ := h y
  have hM' : MatrixHasShifts (M.submatrix e f) (fun _ => 0) (fun _ => 1) :=
    fun i j => hM (e i) (f j)
  refine ⟨fun j => x (f j), ?_⟩
  funext i
  apply Subtype.ext
  rw [congrFun (shiftedMatrixMap_val hM' t _) i, Matrix.mulVecLin_apply]
  change (∑ j, M (e i) (f j) * (x (f j)).val) = (y' i).val
  rw [Equiv.sum_comp f (fun j => M (e i) j * (x j).val)]
  change (M.mulVec (fun j => (x j).val) (e i)) = (y' i).val
  rw [← Matrix.mulVecLin_apply, ← congrFun (shiftedMatrixMap_val hM t x) (e i), hx]
  exact congrArg (fun j => (y' j).val) (e.symm_apply_apply i)

/-- There is a full odd skew matrix of linear forms in four variables for
which deleting the first six rows gives a surjective shifted degree map. -/
theorem exists_full_odd_base_witness (d : ℕ) (hd : 3 ≤ d) :
    ∃ A : Matrix (Fin (2 * d + 1)) (Fin (2 * d + 1)) (Poly K 4),
      (∀ i j, A i j = -A j i) ∧ (∀ i j, (A i j).IsHomogeneous 1) ∧
      Function.Surjective
        (shiftedMatrixMap (baseDeletedMatrix A) (fun _ => 0) (fun _ => 1) (d - 2)) := by
  let A := fullBaseWitness K d hd
  refine ⟨A, fun i j => fullOddBlock_skew K _ _ _ _,
    fun i j => fullOddBlock_homogeneous K _ _ _ _, ?_⟩
  rw [show A = fullBaseWitness K d hd from rfl, fullBaseWitness_deleted]
  apply shiftedMatrixMap_submatrix_surjective
  · intro i j
    simpa [Multipliers] using finiteMatrix_homogeneous K (d - 2) (d - 3) i j
  · exact odd_base_deleted_span K d hd

end Extension

section Generation

variable {K : Type*} [Field K] [CharZero K]

def baseFirstIndex (d : ℕ) (hd : 3 ≤ d) (i : Fin 6) : Fin (2 * d + 1) :=
  ⟨i.val, by omega⟩

/-- Surjectivity of the shifted deleted matrix suffices for the first six
Pfaffians to generate the required degree piece. This uses only the
Pfaffian syzygy, so the specialization need not have a regular triple. -/
theorem first_six_generate_base_degree (d : ℕ) (hd : 3 ≤ d)
    (A : Matrix (Fin (2 * d + 1)) (Fin (2 * d + 1)) (Poly K 4))
    (hA : ∀ i j, A i j = -A j i) (hlinear : ∀ i j, (A i j).IsHomogeneous 1)
    (hspan : Function.Surjective
      (shiftedMatrixMap (baseDeletedMatrix A) (fun _ => 0) (fun _ => 1) (d - 2)))
    (f : Forms K 4 (2 * d - 2))
    (hf : f.val ∈ Ideal.span (Set.range (signedMaximalPfaffians _ d A))) :
    f.val ∈ Ideal.span (Set.range (fun i => signedMaximalPfaffians _ d A (baseFirstIndex d hd i))) := by
  let P := signedMaximalPfaffians (Poly K 4) d A
  let p (i : Fin (2 * d + 1)) : Forms K 4 d := ⟨P i, signedMaximalPfaffians_linear d A hA hlinear i⟩
  have hf' : f ∈ (multiplication p (2 * d - 2)).range := by
    rw [range_multiplication_eq_ker]
    change Ideal.Quotient.mk (degreeIdeal K 4 (fun _ => d) p) f.val = 0
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hf
  obtain ⟨a, ha⟩ := hf'
  have hsum : (∑ i, P i * (a i).val) = f.val := by
    rw [← multiplication_val p (2 * d - 2) a]
    exact congrArg Subtype.val ha
  let y (i : Fin (2 * d + 1 - 6)) : Multipliers K 4 0 (d - 2) :=
    ⟨(a (baseTailIndex i)).val, by
      have hm := (a (baseTailIndex i)).property
      have h : d ≤ 2 * d - 2 := by omega
      have ht : 2 * d - 2 - d = d - 2 := by omega
      simpa [Multipliers, h, ht] using hm⟩
  obtain ⟨c, hc⟩ := hspan y
  let v (i : Fin (2 * d + 1)) := (c i).val
  have hD : MatrixHasShifts (baseDeletedMatrix A) (fun _ => 0) (fun _ => 1) := by
    intro i j
    simpa [baseDeletedMatrix, Multipliers] using hlinear (baseTailIndex i) j
  have hdel (i : Fin (2 * d + 1 - 6)) : (A.mulVec v) (baseTailIndex i) = (a (baseTailIndex i)).val := by
    have he := congrArg (fun x : ShiftedForms K 4 (fun _ : Fin (2 * d + 1 - 6) => 0) (d - 2) =>
      fun j => (x j).val) hc
    rw [shiftedMatrixMap_val hD, Matrix.mulVecLin_apply] at he
    exact congrFun he i
  have hrel : (∑ i, P i * A.mulVec v i) = 0 := by
    have h := signedMaximalPfaffians_vecMul (Poly K 4) d A hA
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, ← mul_assoc]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro j _
    rw [← Finset.sum_mul]
    have hj : (∑ i, P i * A i j) = 0 := congrFun h j
    rw [hj, zero_mul]
  let b (i : Fin (2 * d + 1)) := (a i).val - A.mulVec v i
  have hb : (∑ i, P i * b i) = f.val := by
    simp only [b, mul_sub, sum_sub_distrib, hsum, hrel, sub_zero]
  rw [← hb]
  apply Submodule.sum_mem
  intro i _
  by_cases hi : i.val < 6
  · apply Ideal.mul_mem_right
    exact Ideal.subset_span ⟨⟨i.val, hi⟩, rfl⟩
  · let j : Fin (2 * d + 1 - 6) := ⟨i.val - 6, by omega⟩
    have hj : baseTailIndex j = i := by
      apply Fin.ext
      change 6 + (i.val - 6) = i.val
      omega
    have hj' := hdel j
    rw [hj] at hj'
    simp [b, hj']

end Generation

end FrobergFourMixed

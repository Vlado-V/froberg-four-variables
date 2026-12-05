module

public import FrobergFour.Mixed.SignedPfaffianValue
public import FrobergFour.PfaffianCongruence
public import FrobergFour.PfaffianHomotopy

/-! A point of the signed Pfaffian locus where every allowed principal pivot
is invertible. Its positive square block is zero and its cross block is
rectangular Vandermonde. -/

@[expose] public section

noncomputable section

namespace FrobergFourMixed

open Matrix FrobergFour.Incidence FrobergFour.Pfaffian
  FrobergFour.PfaffianCongruence FrobergFour.PfaffianHomotopy

variable (K : Type*) [Field K] [CharZero K]

def signedChartWitness (h : ℕ) : SignedValueIndex h → K
  | .inl _ => 0
  | .inr (i,j) => (i.val : K) ^ j.val

theorem signedChartWitness_pivotCross_det_ne_zero (h : ℕ) (e : SignedPfaffianPivot h) :
    (signedPivotCross h e (signedChartWitness K h)).det ≠ 0 := by
  change (vandermonde (fun i => ((e.symm (.inl i)).val : K))).det ≠ 0
  apply det_vandermonde_ne_zero_iff.mpr
  intro i j hij
  change ((e.symm (.inl i)).val : K) = ((e.symm (.inl j)).val : K) at hij
  have hv : (e.symm (.inl i)).val = (e.symm (.inl j)).val := by exact_mod_cast hij
  exact Sum.inl.inj (e.symm.injective (Fin.ext hv))

theorem signedChartWitness_pivot_det_ne_zero (h : ℕ) (e : SignedPfaffianPivot h) :
    ((signedMatrix h (signedChartWitness K h)).submatrix
      (fun i => (signedPivotOrdering h e).symm (.inl i))
      (fun i => (signedPivotOrdering h e).symm (.inl i))).det ≠ 0 :=
  signedMatrix_pivot_det_ne_zero h e _ (signedChartWitness_pivotCross_det_ne_zero K h e)

theorem signedChartWitness_maximalPfaffians_zero (h : ℕ) :
    ∀ i, signedMaximalPfaffians K (h+1) (signedMatrix h (signedChartWitness K h)) i = 0 := by
  classical
  let C := signedCross h (signedChartWitness K h)
  let W : Matrix (Fin (h+3) ⊕ Fin h) (Fin h ⊕ Fin h) K :=
    fromBlocks C 0 0 1
  let V := W.submatrix (signedOrdering h) (evenSplit h)
  let B := signedMatrix h (signedChartWitness K h)
  have hfact : V * standardAlternating K h * V.transpose = B := by
    unfold V standardAlternating
    rw [transpose_submatrix, submatrix_mul_equiv, submatrix_mul_equiv]
    change (W * (fromBlocks (0 : Matrix (Fin h) (Fin h) K) 1 (-1) 0) * W.transpose).submatrix
      (signedOrdering h) (signedOrdering h) = B
    have hmul : W * (fromBlocks (0 : Matrix (Fin h) (Fin h) K) 1 (-1) 0) * W.transpose =
        fromBlocks 0 C (-C.transpose) 0 := by
      simp [W, fromBlocks_transpose, fromBlocks_multiply]
    have hpos : GenericRank.alternatingFromUpper (h+3) (signedChartWitness K h ∘ Sum.inl) = 0 := by
      ext i j
      simp [GenericRank.alternatingFromUpper, signedChartWitness]
    simpa [B, signedMatrix, C, hpos] using congrArg
      (fun M : Matrix (Fin (h+3) ⊕ Fin h) (Fin (h+3) ⊕ Fin h) K =>
        M.submatrix (signedOrdering h) (signedOrdering h)) hmul
  have hz : pfaffianForm K (h+1) (standardAlternating K h) = 0 :=
    exterior_above_dimension K (2*h) (2*(h+1)) (by omega) _
  have hmap := pfaffianForm_matrixCoordinateMap K (h+1) V.transpose (standardAlternating K h)
  rw [hz, map_zero, transpose_transpose, hfact] at hmap
  have hB : ∀ i j, B i j = -B j i := fun i j =>
    congrArg (fun M => M j i) (signedMatrix_skew h (signedChartWitness K h))
  intro i
  change signedMaximalPfaffians K (h+1) B i = 0
  rw [signedMaximalPfaffians_eq_top K (h+1) B hB i, ← hmap, map_zero, map_zero]

/-- The signed locus meets all allowed principal pivot charts simultaneously. -/
theorem exists_signed_common_chart_witness (h : ℕ) :
    ∃ v : SignedValueIndex h → K,
      (∀ i, signedMaximalPfaffians K (h+1) (signedMatrix h v) i = 0) ∧
      (∀ e : SignedPfaffianPivot h,
        ((signedMatrix h v).submatrix (fun i => (signedPivotOrdering h e).symm (.inl i))
          (fun i => (signedPivotOrdering h e).symm (.inl i))).det ≠ 0) :=
  ⟨signedChartWitness K h, signedChartWitness_maximalPfaffians_zero K h,
    signedChartWitness_pivot_det_ne_zero K h⟩

end FrobergFourMixed

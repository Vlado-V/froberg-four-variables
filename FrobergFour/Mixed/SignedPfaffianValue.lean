module

public import FrobergFour.Mixed.FullPfaffianValueCharts

/-! The signed alternating value matrix on the balanced blocks of sizes
(h+3) and (h), with the negative-negative block identically zero. -/

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace FrobergFourMixed

open Matrix MvPolynomial
open FrobergFour.Incidence FrobergFour.Incidence.GenericRank

abbrev SignedCross (h : ℕ) := Fin (h+3) × Fin h
abbrev SignedValueIndex (h : ℕ) := Upper (h+3) ⊕ SignedCross h
abbrev SignedPfaffianPivot (h : ℕ) := Fin (h+3) ≃ Fin h ⊕ Fin 3

def signedOrdering (h : ℕ) : Fin (2*h+3) ≃ Fin (h+3) ⊕ Fin h :=
  (finCongr (by omega : 2*h+3 = h+3+h)).trans finSumFinEquiv.symm

def signedResidualOrdering (h : ℕ) :
    (Fin h ⊕ Fin 3) ⊕ Fin h ≃ Fin (2*h) ⊕ Fin 3 where
  toFun
    | .inl (.inl i) => .inl ((evenSplit h).symm (.inl i))
    | .inl (.inr i) => .inr i
    | .inr i => .inl ((evenSplit h).symm (.inr i))
  invFun
    | .inl i => (evenSplit h i).elim (fun a => .inl (.inl a)) .inr
    | .inr i => .inl (.inr i)
  left_inv := by
    intro x
    rcases x with (i|i)|i <;> simp
  right_inv := by
    intro x
    rcases x with i|i
    · cases hi : evenSplit h i <;> simpa [hi] using congrArg (Sum.inl : Fin (2*h) → Fin (2*h) ⊕ Fin 3)
        ((evenSplit h).symm_apply_apply i)
    · rfl

def signedPivotOrdering (h : ℕ) (e : SignedPfaffianPivot h) : FullPfaffianPivot h :=
  (signedOrdering h).trans ((Equiv.sumCongr e (Equiv.refl _)).trans (signedResidualOrdering h))

@[simp] theorem signedOrdering_pivot_symm_inl (h : ℕ) (e : SignedPfaffianPivot h)
    (i : Fin (2*h)) :
    signedOrdering h ((signedPivotOrdering h e).symm (.inl i)) =
      (evenSplit h i).elim (fun j => .inl (e.symm (.inl j))) .inr := by
  cases hi : evenSplit h i <;> simp [signedPivotOrdering, signedResidualOrdering, hi]

@[simp] theorem signedOrdering_pivot_symm_inr (h : ℕ) (e : SignedPfaffianPivot h)
    (i : Fin 3) :
    signedOrdering h ((signedPivotOrdering h e).symm (.inr i)) = .inl (e.symm (.inr i)) := by
  simp [signedPivotOrdering, signedResidualOrdering]

def signedCross {A : Type*} (h : ℕ) (v : SignedValueIndex h → A) :
    Matrix (Fin (h+3)) (Fin h) A := fun i j => v (.inr (i,j))

def signedMatrix {A : Type*} [CommRing A] (h : ℕ) (v : SignedValueIndex h → A) :
    Matrix (Fin (2*h+3)) (Fin (2*h+3)) A :=
  (Matrix.fromBlocks (alternatingFromUpper (h+3) (v ∘ Sum.inl))
    (signedCross h v) (-(signedCross h v).transpose) (0 : Matrix (Fin h) (Fin h) A)).submatrix
      (signedOrdering h) (signedOrdering h)

theorem signedMatrix_skew {A : Type*} [CommRing A] (h : ℕ) (v : SignedValueIndex h → A) :
    (signedMatrix h v).transpose = -(signedMatrix h v) := by
  have hsk := alternatingFromUpper_transpose (h+3) (v ∘ Sum.inl)
  funext i j
  have hab (a b : Fin (h+3)) :=
    congrArg (fun M => M a b) hsk
  cases hi : signedOrdering h i <;> cases hj : signedOrdering h j <;>
    simp [signedMatrix, hi, hj]
  exact hab _ _

theorem map_signedMatrix {A B : Type*} [CommRing A] [CommRing B]
    (f : A →+* B) (h : ℕ) (v : SignedValueIndex h → A) :
    (signedMatrix h v).map f = signedMatrix h (f ∘ v) := by
  have hA := map_alternatingFromUpper f (h+3) (v ∘ Sum.inl)
  funext i j
  cases hi : signedOrdering h i <;> cases hj : signedOrdering h j <;>
    simp [signedMatrix, hi, hj, signedCross]
  rename_i a b
  change f (alternatingFromUpper (h+3) (v ∘ Sum.inl) a b) =
    alternatingFromUpper (h+3) (fun i => f ((v ∘ Sum.inl) i)) a b
  exact congrArg (fun M : Matrix (Fin (h+3)) (Fin (h+3)) B => M a b) hA

def signedValueMatrix (R : Type*) [CommRing R] (h : ℕ) :
    Matrix (Fin (2*h+3)) (Fin (2*h+3)) (MvPolynomial (SignedValueIndex h) R) :=
  signedMatrix h X

abbrev signedValueIdeal (R : Type*) [CommRing R] [Algebra ℚ R] (h : ℕ) :=
  weightedValueIdeal (d := h+1) (signedValueMatrix R h)

def signedValuePivot (R : Type*) [CommRing R] (h : ℕ) (e : SignedPfaffianPivot h) :
    MvPolynomial (SignedValueIndex h) R :=
  ((signedValueMatrix R h).submatrix (fun i => (signedPivotOrdering h e).symm (.inl i))
    (fun i => (signedPivotOrdering h e).symm (.inl i))).det

/-- The determinant of an alternating balanced block is nonzero whenever
its square cross block is nonsingular. -/
theorem det_balancedSignedBlock_ne_zero {A : Type*} [CommRing A] [IsDomain A]
    {h : ℕ} (B C : Matrix (Fin h) (Fin h) A) (hC : C.det ≠ 0) :
    (Matrix.fromBlocks B C (-C.transpose) (0 : Matrix (Fin h) (Fin h) A)).det ≠ 0 := by
  intro hz
  let swap : Equiv.Perm (Fin h ⊕ Fin h) := Equiv.sumComm _ _
  have hz' : ((Matrix.fromBlocks B C (-C.transpose) (0 : Matrix (Fin h) (Fin h) A)).submatrix id swap).det = 0 := by
    rw [Matrix.det_permute', hz, mul_zero]
  change ((Matrix.fromBlocks B C (-C.transpose) (0 : Matrix (Fin h) (Fin h) A)).submatrix id Sum.swap).det = 0 at hz'
  rw [Matrix.fromBlocks_submatrix_sum_swap_right, Matrix.submatrix_id_id,
    Matrix.det_fromBlocks_zero₂₁, Matrix.det_neg, Matrix.det_transpose] at hz'
  exact mul_ne_zero hC (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) hC) hz'

def signedPivotCross {A : Type*} (h : ℕ) (e : SignedPfaffianPivot h)
    (v : SignedValueIndex h → A) : Matrix (Fin h) (Fin h) A :=
  (signedCross h v).submatrix (fun i => e.symm (.inl i)) id

theorem signedMatrix_pivot_reindex {A : Type*} [CommRing A] (h : ℕ)
    (e : SignedPfaffianPivot h) (v : SignedValueIndex h → A) :
    (signedMatrix h v).submatrix (fun i => (signedPivotOrdering h e).symm (.inl i))
        (fun i => (signedPivotOrdering h e).symm (.inl i)) =
      (Matrix.fromBlocks
        ((alternatingFromUpper (h+3) (v ∘ Sum.inl)).submatrix
          (fun i => e.symm (.inl i)) (fun i => e.symm (.inl i)))
        (signedPivotCross h e v) (-(signedPivotCross h e v).transpose)
        (0 : Matrix (Fin h) (Fin h) A)).submatrix (evenSplit h) (evenSplit h) := by
  funext i j
  cases hi : evenSplit h i <;> cases hj : evenSplit h j <;>
    simp [signedMatrix, signedPivotCross, hi, hj]

theorem signedMatrix_pivot_det_ne_zero {A : Type*} [CommRing A] [IsDomain A] (h : ℕ)
    (e : SignedPfaffianPivot h) (v : SignedValueIndex h → A)
    (hC : (signedPivotCross h e v).det ≠ 0) :
    ((signedMatrix h v).submatrix (fun i => (signedPivotOrdering h e).symm (.inl i))
      (fun i => (signedPivotOrdering h e).symm (.inl i))).det ≠ 0 := by
  rw [signedMatrix_pivot_reindex, Matrix.det_submatrix_equiv_self]
  exact det_balancedSignedBlock_ne_zero _ _ hC

end FrobergFourMixed

module

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! A choice of invertible pivot columns identifies the remaining
coordinates of a vector in the rectangular kernel. -/

@[expose] public section

open scoped Matrix BigOperators

namespace FrobergFour.Mixed.RankThree

open Matrix

/-- Two vectors in a rectangular matrix kernel that agree away from an
invertible pivot agree everywhere. -/
theorem eq_of_mulVec_zero_of_free_eq {R : Type*} [CommRing R] {b : ℕ}
    (A : Matrix (Fin b) (Fin (b + 3)) R) (p : Fin (b + 3) ≃ Fin b ⊕ Fin 3)
    [Invertible (A.submatrix id (fun j => p.symm (Sum.inl j)))]
    {x y : Fin (b + 3) → R}
    (hx : A.mulVec x = 0) (hy : A.mulVec y = 0)
    (hfree : ∀ i : Fin 3, x (p.symm (Sum.inr i)) = y (p.symm (Sum.inr i))) : x = y := by
  classical
  let B := A.submatrix id (fun j => p.symm (Sum.inl j))
  let z := x - y
  let pivot : Fin b → R := fun j => z (p.symm (Sum.inl j))
  have hz : A.mulVec z = 0 := by
    rw [show z = x - y from rfl, mulVec_sub, hx, hy, sub_zero]
  have hpivot : B.mulVec pivot = 0 := by
    funext i
    have h := congrFun hz i
    change (∑ j, A i j * z j) = 0 at h
    rw [← Fintype.sum_equiv p.symm (fun v => A i (p.symm v) * z (p.symm v)) _
      (fun _ => rfl), Fintype.sum_sum_type] at h
    simpa [B, z, pivot, Matrix.mulVec, dotProduct, hfree] using h
  have hnull : pivot = 0 := by
    calc
      pivot = (⅟ B * B).mulVec pivot := by rw [invOf_mul_self, Matrix.one_mulVec]
      _ = (⅟ B).mulVec (B.mulVec pivot) := by rw [Matrix.mulVec_mulVec]
      _ = 0 := by rw [hpivot, Matrix.mulVec_zero]
  funext i
  cases hi : p i with
  | inl j =>
    have h := congrFun hnull j
    change x (p.symm (.inl j)) - y (p.symm (.inl j)) = 0 at h
    have hi' : p.symm (.inl j) = i := p.symm_apply_eq.mpr hi.symm
    rw [hi'] at h
    exact sub_eq_zero.mp h
  | inr j =>
    have hi' : p.symm (.inr j) = i := p.symm_apply_eq.mpr hi.symm
    simpa only [hi'] using hfree j

end FrobergFour.Mixed.RankThree

module

public import FrobergFour.PfaffianCongruence
public import FrobergFour.PfaffianResolution
public import Mathlib.LinearAlgebra.Matrix.Permutation

/-! The maximal Pfaffian ideal is independent of the ordering of the vertices. -/

@[expose] public section
noncomputable section

namespace FrobergFourMixed

open Matrix
open FrobergFour.Pfaffian FrobergFour.PfaffianCongruence FrobergFour.PfaffianResolution

theorem maximalPfaffianIdeal_submatrix_equiv {R : Type*} [CommRing R] [Algebra ℚ R]
    {m : ℕ} (B : Matrix (Fin (2*m+1)) (Fin (2*m+1)) R)
    (hB : ∀ i j, B i j = -B j i) (e : Equiv.Perm (Fin (2*m+1))) :
    maximalPfaffianIdeal R m (B.submatrix e e) = maximalPfaffianIdeal R m B := by
  let P := (e⁻¹).permMatrix R
  have hP : IsUnit P := by
    refine ⟨⟨P,e.permMatrix R,?_,?_⟩,rfl⟩
    · change ((e⁻¹).permMatrix R) * e.permMatrix R = _
      rw [← Matrix.permMatrix_mul]
      simp
    · change e.permMatrix R * ((e⁻¹).permMatrix R) = _
      rw [← Matrix.permMatrix_mul]
      simp
  have hcong : P.transpose * B * P = B.submatrix e e := by
    have hT : P.transpose = e.permMatrix R := by
      change ((e⁻¹).permMatrix R).transpose = _
      rw [Matrix.transpose_permMatrix, inv_inv]
    rw [hT]
    change e.toPEquiv.toMatrix * B * e.symm.toPEquiv.toMatrix = _
    rw [PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv]
    rfl
  rw [← hcong]
  exact maximalPfaffianIdeal_congruence R m P B hP hB

end FrobergFourMixed

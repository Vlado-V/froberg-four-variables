module

public import FrobergFour.PfaffianDeterminant
public import FrobergFour.PfaffianCongruence
public import FrobergFour.IncidencePrincipalPivot

/- Reused from the earlier equal-degree Fröberg development by Vlado Vojdanovski. -/

@[expose] public section

/-!
# Actual rank bound from vanishing maximal Pfaffians

Vanishing of all signed maximal Pfaffians kills the actual normalized exterior
power. Restriction to a selected principal pivot then rules out rank `2*d`.
The proved parity of skew-matrix rank supplies the corank-three conclusion.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace FrobergFour.PfaffianRank

open FrobergFour.Pfaffian FrobergFour.PfaffianHomotopy
open FrobergFour.PfaffianDeterminant FrobergFour.PfaffianCongruence
open Matrix

variable (K : Type*) [Field K] [CharZero K]

/-- All maximal coefficients vanishing forces the actual divided exterior
power to vanish, by the exterior Euler operator below ambient top degree. -/
theorem pfaffianForm_eq_zero_of_maximal_eq_zero (d : ℕ)
    (B : Matrix (Fin (2*d+1)) (Fin (2*d+1)) K)
    (hB : ∀ i j, B i j = -B j i)
    (hp : ∀ i, signedMaximalPfaffians K d B i = 0) : pfaffianForm K d B = 0 := by
  apply Subtype.ext
  apply eq_zero_of_coordinate_wedge_eq_zero K (2*d+1) (2*d) (by omega)
    (pfaffianForm K d B).val (pfaffianForm K d B).property
  intro i
  have htop : topCoefficient K (2*d+1)
      (multiplyVector K (2*d) (coordinate K i) (pfaffianForm K d B)) = 0 :=
    (signedMaximalPfaffians_eq_top K d B hB i).symm.trans (hp i)
  have hscalar := top_scalar K (2*d+1)
    (multiplyVector K (2*d) (coordinate K i) (pfaffianForm K d B))
  rw [htop, zero_smul] at hscalar
  simpa only [multiplyVector_coe, ZeroMemClass.coe_zero] using congrArg Subtype.val hscalar

omit [CharZero K] in
/-- The rectangular coordinate-selection matrix, with no chosen complement. -/
def selection {m n : ℕ} (e : Fin m → Fin n) : Matrix (Fin n) (Fin m) K :=
  fun i j => if i = e j then 1 else 0

omit [CharZero K] in
theorem selection_congruence {m n : ℕ} (e : Fin m → Fin n)
    (B : Matrix (Fin n) (Fin n) K) :
    (selection K e).transpose * B * selection K e = B.submatrix e e := by
  ext i j
  simp [selection, Matrix.mul_apply, Matrix.transpose_apply, mul_ite, ite_mul]

/-- Restricting the zero exterior Pfaffian form to any actual coordinate
selection kills its even principal Pfaffian. -/
theorem principal_pfaffian_eq_zero_of_form_eq_zero (d n : ℕ)
    (B : Matrix (Fin n) (Fin n) K) (e : Fin (2*d) → Fin n)
    (hform : pfaffianForm K d B = 0) :
    pfaffian K d (B.submatrix e e) = 0 := by
  have hmap := pfaffianForm_matrixCoordinateMap K d (selection K e) B
  rw [selection_congruence] at hmap
  have hminor : pfaffianForm K d (B.submatrix e e) = 0 := by
    rw [← hmap, hform, map_zero]
  rw [pfaffian, hminor, map_zero]

/-- The actual rank `2*d` is impossible when every signed maximal Pfaffian
vanishes. The pivot exists by the proved principal-minor theorem. -/
theorem rank_ne_two_mul_of_maximal_eq_zero (d : ℕ)
    (B : Matrix (Fin (2*d+1)) (Fin (2*d+1)) K)
    (hB : ∀ i j, B i j = -B j i)
    (hp : ∀ i, signedMaximalPfaffians K d B i = 0) : B.rank ≠ 2*d := by
  have hT : B.transpose = -B := by ext i j; exact hB j i
  have hform := pfaffianForm_eq_zero_of_maximal_eq_zero K d B hB hp
  intro hr
  obtain ⟨e₀, _, hdet₀⟩ := IncidencePrincipalPivot.exists_principal_minor_rank B hT
  let ec : Fin (2*d) ≃ Fin B.rank := (finCongr hr).symm
  let e : Fin (2*d) → Fin (2*d+1) := e₀ ∘ ec
  have hdet : (B.submatrix e e).det ≠ 0 := by
    change ((B.submatrix e₀ e₀).submatrix ec ec).det ≠ 0
    rw [Matrix.det_submatrix_equiv_self]
    exact hdet₀
  have hminor := principal_pfaffian_eq_zero_of_form_eq_zero K d (2*d+1) B e hform
  exact (pfaffian_ne_zero_of_isUnit_det K d (B.submatrix e e)
    (fun i j => hB (e i) (e j)) (isUnit_iff_ne_zero.mpr hdet)) hminor

/-- Vanishing signed maximal Pfaffians forces the actual odd skew matrix to
have rank at most `2*d-2`. -/
theorem rank_le_of_maximal_eq_zero (d : ℕ)
    (B : Matrix (Fin (2*d+1)) (Fin (2*d+1)) K)
    (hB : ∀ i j, B i j = -B j i)
    (hp : ∀ i, signedMaximalPfaffians K d B i = 0) : B.rank ≤ 2*d-2 := by
  have hT : B.transpose = -B := by ext i j; exact hB j i
  have hw : B.rank ≤ 2*d+1 := B.rank_le_width
  have hne := rank_ne_two_mul_of_maximal_eq_zero K d B hB hp
  have he := IncidencePrincipalPivot.even_rank B hT
  obtain ⟨r, hr⟩ := he
  omega

theorem rank_le_of_maximal_eq_zero_transpose (d : ℕ)
    (B : Matrix (Fin (2*d+1)) (Fin (2*d+1)) K) (hB : B.transpose = -B)
    (hp : ∀ i, signedMaximalPfaffians K d B i = 0) : B.rank ≤ 2*d-2 :=
  rank_le_of_maximal_eq_zero K d B
    (fun i j => congrArg (fun M : Matrix (Fin (2*d+1)) (Fin (2*d+1)) K => M j i) hB) hp

/-- In the positive-degree range this is exactly the corank-three statement. -/
theorem rank_add_three_le_of_maximal_eq_zero (d : ℕ) (hd : 0 < d)
    (B : Matrix (Fin (2*d+1)) (Fin (2*d+1)) K)
    (hB : ∀ i j, B i j = -B j i)
    (hp : ∀ i, signedMaximalPfaffians K d B i = 0) : B.rank + 3 ≤ 2*d+1 := by
  have h := rank_le_of_maximal_eq_zero K d B hB hp
  omega

/-- At degree zero the sole maximal Pfaffian is one, so its vanishing is
impossible in the coefficient field. -/
theorem not_all_maximal_eq_zero_degree_zero
    (B : Matrix (Fin (2*0+1)) (Fin (2*0+1)) K) :
    ¬ ∀ i, signedMaximalPfaffians K 0 B i = 0 := by
  intro h
  have h0 := h 0
  exact one_ne_zero (by
    simpa only [signedMaximalPfaffians, Fin.val_zero, pow_zero, pfaffian_zero, one_mul] using h0)

end FrobergFour.PfaffianRank

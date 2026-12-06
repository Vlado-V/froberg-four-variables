module

public import FrobergFour.Mixed.RankThreeSectionChart
public import Mathlib.RingTheory.Localization.FractionRing

/-! Linearity of the homogeneous kernel section, including before inverting
the pivot minor. -/

@[expose] public section

noncomputable section

open Matrix

namespace FrobergFour.Mixed.RankThree

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra ℚ R] [Algebra ℚ S]
variable {b : ℕ}

def sectionSkewSubmodule (b : ℕ) (R : Type*) [CommRing R] :
    Submodule R (Matrix (Fin (b+3)) (Fin (b+3)) R) where
  carrier := { M | M.transpose = -M }
  zero_mem' := by simp
  add_mem' {M N} hM hN := by
    change (M+N).transpose = -(M+N)
    change M.transpose = -M at hM
    change N.transpose = -N at hN
    rw [Matrix.transpose_add, hM, hN, neg_add]
  smul_mem' c M hM := by
    change (c • M).transpose = -(c • M)
    change M.transpose = -M at hM
    rw [Matrix.transpose_smul, hM, smul_neg]

omit [Algebra ℚ R] in
private theorem skew_entry (M : sectionSkewSubmodule b R) (i j : Fin (b+3)) :
    (M : Matrix (Fin (b+3)) (Fin (b+3)) R) i j =
      -(M : Matrix (Fin (b+3)) (Fin (b+3)) R) j i :=
  congrArg (fun N : Matrix (Fin (b+3)) (Fin (b+3)) R => N j i)
    (show M.val.transpose = -M.val from M.property)

omit [Algebra ℚ R] [Algebra ℚ S] in
private theorem map_skew (φ : R →+* S) (B : sectionSkewSubmodule b R) :
    (B.val.map φ).transpose = -(B.val.map φ) := by
  ext i j
  change φ (B.val j i) = -φ (B.val i j)
  rw [skew_entry B j i, map_neg]

/-- Inverting one nonzero pivot suffices to prove linearity of the section
over the original coefficient ring. -/
def sectionCoordinatesLinearMap
    (A : Matrix (Fin b) (Fin (b+3)) R) (φ : R →+* S)
    (hφ : Function.Injective φ) (p : Fin (b+3) ≃ Fin b ⊕ Fin 3)
    [Invertible ((A.map φ).submatrix id (fun k => p.symm (.inl k)))] :
    sectionSkewSubmodule b R →ₗ[R] (Fin (b+3) → R) where
  toFun B := sectionCoordinates B.val A
  map_add' B C := by
    funext i
    apply hφ
    change φ (sectionCoordinates (B + C).val A i) =
      φ (sectionCoordinates B.val A i + sectionCoordinates C.val A i)
    rw [map_add, map_sectionCoordinates φ _ A (skew_entry (B+C)),
      map_sectionCoordinates φ _ A (skew_entry B), map_sectionCoordinates φ _ A (skew_entry C)]
    have h : (B+C).val.map φ = B.val.map φ + C.val.map φ := by
      ext k l
      exact map_add φ (B.val k l) (C.val k l)
    rw [h]
    exact congrFun (sectionCoordinates_add_of_pivot _ _ (map_skew φ B) (map_skew φ C)
      (A.map φ) p) i
  map_smul' c B := by
    funext i
    apply hφ
    change φ (sectionCoordinates (c • B).val A i) = φ (c * sectionCoordinates B.val A i)
    rw [map_mul, map_sectionCoordinates φ _ A (skew_entry (c • B)),
      map_sectionCoordinates φ _ A (skew_entry B)]
    have h : (c • B).val.map φ = φ c • B.val.map φ := by
      ext k l
      exact map_mul φ c (B.val k l)
    rw [h]
    exact congrFun (sectionCoordinates_smul_of_pivot (φ c) _ (map_skew φ B) (A.map φ) p) i

/-- A nonzero pivot determinant gives a linear section on any rational
integral coefficient ring. -/
def sectionCoordinatesLinearMapOfDet [IsDomain R]
    (A : Matrix (Fin b) (Fin (b+3)) R) (p : Fin (b+3) ≃ Fin b ⊕ Fin 3)
    (hp : (A.submatrix id (fun k => p.symm (.inl k))).det ≠ 0) :
    sectionSkewSubmodule b R →ₗ[R] (Fin (b+3) → R) := by
  let K := FractionRing R
  let φ := algebraMap R K
  letI : Algebra ℚ K := ((algebraMap R K).comp (algebraMap ℚ R)).toAlgebra
  let W := (A.map φ).submatrix id (fun k => p.symm (.inl k))
  have hφ := IsFractionRing.injective R K
  have hdet : W.det ≠ 0 := by
    change (φ.mapMatrix (A.submatrix id (fun k => p.symm (.inl k)))).det ≠ 0
    rw [← RingHom.map_det]
    exact fun h => hp (hφ (h.trans (map_zero φ).symm))
  let := Matrix.invertibleOfIsUnitDet W (isUnit_iff_ne_zero.mpr hdet)
  exact sectionCoordinatesLinearMap A φ hφ p

@[simp]
theorem sectionCoordinatesLinearMapOfDet_apply [IsDomain R]
    (A : Matrix (Fin b) (Fin (b+3)) R) (p : Fin (b+3) ≃ Fin b ⊕ Fin 3)
    (hp : (A.submatrix id (fun k => p.symm (.inl k))).det ≠ 0)
    (B : sectionSkewSubmodule b R) :
    sectionCoordinatesLinearMapOfDet A p hp B = sectionCoordinates B.val A := rfl

end FrobergFour.Mixed.RankThree

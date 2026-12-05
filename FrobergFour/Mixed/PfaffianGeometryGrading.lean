module

public import FrobergFour.Mixed.Multiplication
public import Mathlib.Algebra.Exact.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin

/-! Weighted polynomial matrices and their exact homogeneous strands. -/

@[expose] public section

noncomputable section

open scoped BigOperators

namespace FrobergFourMixed

open Matrix MvPolynomial Function

variable {K : Type*} [Field K] {n : ℕ}

/-- The degree-`q` part of a graded free module with basis shifts `s`. -/
abbrev ShiftedForms {I : Type*} (K : Type*) [Field K] (n : ℕ) (s : I → ℕ)
    (q : ℕ) := (i : I) → Multipliers K n (s i) q

/-- Every entry has the prescribed difference of source and target shifts.
An entry with a negative prescribed degree must be zero. -/
def MatrixHasShifts {I J : Type*} (M : Matrix I J (Poly K n))
    (a : I → ℕ) (b : J → ℕ) : Prop :=
  ∀ i j, M i j ∈ Multipliers K n (a i) (b j)

theorem projectMultiplier_val_eq_self {s q : ℕ} (x : Multipliers K n s q) :
    (projectMultiplier s q x.val).val = x.val := by
  by_cases h : s ≤ q
  · have hx : x.val.IsHomogeneous (q - s) := by
      simpa [Multipliers, h] using x.property
    exact (ite_eq_left h).trans (homogeneousComponent_eq_self hx)
  · have hx : x.val = 0 := by simpa [Multipliers, h] using x.property
    change (if s ≤ q then homogeneousComponent (q - s) x.val else 0) = x.val
    rw [ite_eq_right h, hx]

private theorem projectMultiplier_mul_shift {a b q : ℕ} {p : Poly K n}
    (hp : p ∈ Multipliers K n a b) (x : Poly K n) :
    (projectMultiplier a q (p * x)).val = p * (projectMultiplier b q x).val := by
  by_cases hab : a ≤ b
  · have hp' : p.IsHomogeneous (b - a) := by simpa [Multipliers, hab] using hp
    by_cases haq : a ≤ q
    · have he : b - a ≤ q - a ↔ b ≤ q := by omega
      have hs : (q - a) - (b - a) = q - b := by omega
      have h := homogeneousComponent_mul_project
        (t := q - a) (f := (⟨p, hp'⟩ : Forms K n (b - a))) x
      simpa only [projectMultiplier, Subtype.coe_mk, ite_eq_left haq, he, hs] using h
    · have hbq : ¬ b ≤ q := fun hbq => haq (hab.trans hbq)
      simp [projectMultiplier, haq, hbq]
  · have hp' : p = 0 := by simpa [Multipliers, hab] using hp
    rw [hp', zero_mul, zero_mul]
    by_cases h : a ≤ q <;> simp [projectMultiplier, h]

def projectMultiplierLinear (s q : ℕ) :
    Poly K n →ₗ[K] Multipliers K n s q where
  toFun := projectMultiplier s q
  map_add' x y := by
    apply Subtype.ext
    change (if s ≤ q then homogeneousComponent (q - s) (x + y) else 0) =
      (if s ≤ q then homogeneousComponent (q - s) x else 0) +
        (if s ≤ q then homogeneousComponent (q - s) y else 0)
    by_cases h : s ≤ q <;> simp [h]
  map_smul' c x := by
    apply Subtype.ext
    change (if s ≤ q then homogeneousComponent (q - s) (c • x) else 0) =
      c • (if s ≤ q then homogeneousComponent (q - s) x else 0)
    by_cases h : s ≤ q <;> simp [h]

variable {I J L : Type*} [Fintype J]

theorem projectMultiplier_mulVec {a : I → ℕ} {b : J → ℕ}
    {M : Matrix I J (Poly K n)} (hM : MatrixHasShifts M a b) (q : ℕ)
    (x : J → Poly K n) (i : I) :
    (projectMultiplier (a i) q (M.mulVec x i)).val =
      M.mulVec (fun j => (projectMultiplier (b j) q (x j)).val) i := by
  change ((projectMultiplierLinear (a i) q)
      (∑ j, M i j * x j)).val = ∑ j, M i j * (projectMultiplier (b j) q (x j)).val
  rw [map_sum]
  change (Multipliers K n (a i) q).subtype
      (∑ j, projectMultiplierLinear (a i) q (M i j * x j)) = _
  rw [map_sum]
  exact Finset.sum_congr rfl (fun j _ => projectMultiplier_mul_shift (hM i j) (x j))

/-- The action of a polynomial matrix on an entire fixed shifted degree. -/
def shiftedMatrixMap (M : Matrix I J (Poly K n)) (a : I → ℕ) (b : J → ℕ) (q : ℕ) :
    ShiftedForms K n b q →ₗ[K] ShiftedForms K n a q :=
  LinearMap.pi fun i => (projectMultiplierLinear (a i) q).comp
    ((LinearMap.proj i).comp ((M.mulVecLin.restrictScalars K).comp
      (LinearMap.pi fun j => (Multipliers K n (b j) q).subtype.comp (LinearMap.proj j))))

/-- Forgetting the shifted form subtype recovers ordinary matrix multiplication. -/
theorem shiftedMatrixMap_val {a : I → ℕ} {b : J → ℕ}
    {M : Matrix I J (Poly K n)} (hM : MatrixHasShifts M a b) (q : ℕ)
    (x : ShiftedForms K n b q) :
    (fun i => (shiftedMatrixMap M a b q x i).val) = M.mulVecLin (fun j => (x j).val) := by
  funext i
  change (projectMultiplier (a i) q (M.mulVec (fun j => (x j).val) i)).val = _
  rw [projectMultiplier_mulVec hM]
  simp only [projectMultiplier_val_eq_self, Matrix.mulVecLin_apply]

theorem shiftedMatrixMap_injective {a : I → ℕ} {b : J → ℕ}
    {M : Matrix I J (Poly K n)} (hM : MatrixHasShifts M a b) (q : ℕ)
    (hinj : Function.Injective M.mulVecLin) :
    Function.Injective (shiftedMatrixMap M a b q) := by
  intro x y hxy
  have h := congrArg (fun z : ShiftedForms K n a q => fun i => (z i).val) hxy
  rw [shiftedMatrixMap_val hM, shiftedMatrixMap_val hM] at h
  funext j
  exact Subtype.ext (congrFun (hinj h) j)

/-- Exactness of polynomial matrix multiplication descends to each graded
piece for independent shifts on all coordinates. -/
theorem shiftedMatrixMap_exact [Fintype I]
    {a : I → ℕ} {b : J → ℕ} {c : L → ℕ}
    {M : Matrix I J (Poly K n)} {N : Matrix L I (Poly K n)}
    (hM : MatrixHasShifts M a b) (hN : MatrixHasShifts N c a)
    (hex : Function.Exact M.mulVecLin N.mulVecLin) (q : ℕ) :
    Function.Exact (shiftedMatrixMap M a b q) (shiftedMatrixMap N c a q) := by
  intro y
  constructor
  · intro hy
    have h0 := congrArg (fun z : ShiftedForms K n c q => fun l => (z l).val) hy
    rw [shiftedMatrixMap_val hN] at h0
    obtain ⟨x, hx⟩ := (hex _).mp h0
    refine ⟨fun j => projectMultiplier (b j) q (x j), ?_⟩
    funext i
    apply Subtype.ext
    rw [congrFun (shiftedMatrixMap_val hM q _) i]
    rw [Matrix.mulVecLin_apply, ← projectMultiplier_mulVec hM, ← Matrix.mulVecLin_apply]
    rw [congrFun hx i, projectMultiplier_val_eq_self]
  · rintro ⟨x, rfl⟩
    funext l
    apply Subtype.ext
    rw [congrFun (shiftedMatrixMap_val hN q _) l, shiftedMatrixMap_val hM]
    exact congrFun (hex.apply_apply_eq_zero (fun j => (x j).val)) l

end FrobergFourMixed

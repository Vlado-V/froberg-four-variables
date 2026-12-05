module

public import FrobergFour.Mixed.ShiftedMatrixCoefficients
public import FrobergFour.Mixed.CoordinateSection

/-! Raising one column of the rectangular cross block in Appendix B.2. -/

@[expose] public section

noncomputable section

namespace FrobergFourMixed.CrossBlock

open FrobergFourMixed MvPolynomial Matrix
open scoped BigOperators

variable {K : Type*} [Field K] {I J : Type*} [Fintype J] [DecidableEq J] {n : ℕ}

def raiseShift (b : J → ℕ) (j₀ : J) (j : J) : ℕ := if j = j₀ then b j+1 else b j

def raiseColumn (M : Matrix I J (Poly K (n+1))) (j₀ : J) :
    Matrix I J (Poly K (n+1)) := fun i j => if j = j₀ then X 0 * M i j else M i j

def sectionWithout (M : Matrix I J (Poly K (n+1))) (j₀ : J) :
    Matrix I {j : J // j ≠ j₀} (Poly K n) := fun i j => coordinateSection n (M i j.val)

theorem section_multiplier {u v : ℕ} {p : Poly K (n+1)} (hp : p ∈ Multipliers K (n+1) u v) :
    coordinateSection n p ∈ Multipliers K n u v := by
  by_cases h : u ≤ v
  · simp only [Multipliers, ite_eq_left h] at hp ⊢
    exact coordinateSection_isHomogeneous n hp
  · have hz : p = 0 := by simpa [Multipliers, h] using hp
    simp [hz]

omit [Fintype J] [DecidableEq J] in
theorem sectionWithout_hasShifts {M : Matrix I J (Poly K (n+1))} {a : I → ℕ} {b : J → ℕ}
    (hM : MatrixHasShifts M a b) (j₀ : J) :
    MatrixHasShifts (sectionWithout M j₀) a (fun j => b j.val) :=
  fun i j => section_multiplier (hM i j.val)

omit [Fintype J] in
theorem raiseColumn_hasShifts {M : Matrix I J (Poly K (n+1))} {a : I → ℕ} {b : J → ℕ}
    (hM : MatrixHasShifts M a b) (j₀ : J) :
    MatrixHasShifts (raiseColumn M j₀) a (raiseShift b j₀) := by
  intro i j
  by_cases h : j = j₀
  · simp only [raiseColumn, raiseShift, ite_eq_left h]
    by_cases hab : a i ≤ b j
    · have hf : (M i j).IsHomogeneous (b j-a i) := by simpa [Multipliers, hab] using hM i j
      have hh := (isHomogeneous_X K (0 : Fin (n+1))).mul hf
      simpa [Multipliers, show a i ≤ b j+1 by omega, show b j+1-a i=1+(b j-a i) by omega] using hh
    · have hz : M i j = 0 := by simpa [Multipliers, hab] using hM i j
      simp [hz]
  · simpa only [raiseColumn, raiseShift, ite_eq_right h] using hM i j

omit [DecidableEq J] in
theorem exists_shifted_preimage {n : ℕ} {M : Matrix I J (Poly K n)} {a : I → ℕ} {b : J → ℕ}
    (hM : MatrixHasShifts M a b) {t : ℕ} (y : ShiftedForms K n a t)
    (x : J → Poly K n) (hx : ∀ i, M.mulVec x i = (y i).val) :
    ∃ z, shiftedMatrixMap M a b t z = y := by
  refine ⟨fun j => projectMultiplier (b j) t (x j), ?_⟩
  funext i
  apply Subtype.ext
  rw [congrFun (shiftedMatrixMap_val hM _ _) i, Matrix.mulVecLin_apply,
    ← projectMultiplier_mulVec hM, hx, projectMultiplier_val_eq_self]

private theorem residual_division {a t : ℕ} (ha : a ≤ t)
    {p : Poly K (n+1)} (hp : p ∈ Multipliers K (n+1) a (t+1))
    (hzero : coordinateSection n p = 0) :
    ∃ y : Multipliers K (n+1) a t, p = X 0 * y.val := by
  obtain ⟨z, hz⟩ := (coordinateSection_eq_zero_iff n).mp hzero
  refine ⟨projectMultiplier a t z, ?_⟩
  have hhom : p.IsHomogeneous (t+1-a) := by
    simpa [Multipliers, show a ≤ t+1 by omega] using hp
  let f : Forms K (n+1) 1 := ⟨X 0, isHomogeneous_X K 0⟩
  have hmul := homogeneousComponent_mul_project (t := t+1-a) f z
  rw [show f.val = X 0 from rfl, ← hz, homogeneousComponent_eq_self hhom] at hmul
  simpa [projectMultiplier, ha, show 1 ≤ t+1-a by omega, show t+1-a-1=t-a by omega] using hmul

/-- Multiplying one column by the plane equation gains one degree of
surjectivity when the other columns span the restricted target. -/
theorem raiseColumn_surjective {M : Matrix I J (Poly K (n+1))} {a : I → ℕ} {b : J → ℕ}
    (hM : MatrixHasShifts M a b) (j₀ : J) (t : ℕ) (ha : ∀ i, a i ≤ t)
    (hOld : Function.Surjective (shiftedMatrixMap M a b t))
    (hSection : Function.Surjective
      (shiftedMatrixMap (sectionWithout M j₀) a (fun j => b j.val) (t+1))) :
    Function.Surjective (shiftedMatrixMap (raiseColumn M j₀) a (raiseShift b j₀) (t+1)) := by
  classical
  intro y
  let π := coordinateSection (K := K) n
  let yP : ShiftedForms K n a (t+1) := fun i => ⟨π (y i).val, section_multiplier (y i).property⟩
  obtain ⟨xP, hxP⟩ := hSection yP
  let x : J → Poly K (n+1) := fun j =>
    if hj : j ≠ j₀ then rename Fin.succ (xP ⟨j,hj⟩).val else 0
  have hxmem (j : J) : x j ∈ Multipliers K (n+1) (b j) (t+1) := by
    by_cases hj : j ≠ j₀
    · have hxx : x j = rename Fin.succ (xP ⟨j,hj⟩).val := dite_eq_left hj
      rw [hxx]
      by_cases hb : b j ≤ t+1
      · have hhom : (xP ⟨j,hj⟩).val.IsHomogeneous (t+1-b j) := by
          simpa [Multipliers, hb] using (xP ⟨j,hj⟩).property
        simp only [Multipliers, ite_eq_left hb]
        exact hhom.rename_isHomogeneous
      · have hz : (xP ⟨j,hj⟩).val = 0 := by simpa [Multipliers, hb] using (xP ⟨j,hj⟩).property
        simp [hz]
    · have hxx : x j = 0 := dite_eq_right hj
      rw [hxx]
      exact Submodule.zero_mem _
  let x' : ShiftedForms K (n+1) b (t+1) := fun j => ⟨x j, hxmem j⟩
  let residual := y - shiftedMatrixMap M a b (t+1) x'
  have hres (i : I) : (residual i).val = (y i).val - M.mulVec x i := by
    change (y i).val - (shiftedMatrixMap M a b _ x' i).val = _
    rw [congrFun (shiftedMatrixMap_val hM _ _) i]
    rfl
  have hzero (i : I) : π (residual i).val = 0 := by
    rw [hres, map_sub, sub_eq_zero]
    have hrow := congrFun (shiftedMatrixMap_val (sectionWithout_hasShifts hM j₀) (t+1) xP) i
    rw [hxP] at hrow
    change π (y i).val = ∑ j : {j : J // j ≠ j₀}, π (M i j.val) * (xP j).val at hrow
    rw [hrow]
    change _ = π (∑ j : J, M i j * x j)
    rw [map_sum]
    have he : (∑ j : {j : J // j ≠ j₀}, π (M i j.val) * (xP j).val) =
        ∑ j : {j : J // j ≠ j₀}, π (M i j.val * x j.val) := by
      apply Finset.sum_congr rfl
      intro j _
      simp [π, x, j.property, coordinateSection_rename]
    rw [he, ← Finset.sum_subtype (Finset.univ.filter (fun j : J => j ≠ j₀))
      (fun j => Finset.mem_filter_univ j) (fun j => π (M i j * x j)), Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : j ≠ j₀
    · rw [ite_eq_left hj]
    · have hxx : x j = 0 := dite_eq_right hj
      rw [ite_eq_right hj, hxx, mul_zero, map_zero]
  choose z hz using fun i => residual_division (ha i) (residual i).property (hzero i)
  obtain ⟨c,hc⟩ := hOld z
  let l (j : J) := if j = j₀ then (c j).val else x j + X 0 * (c j).val
  apply exists_shifted_preimage (raiseColumn_hasShifts hM j₀) y l
  intro i
  have hz' := congrFun (shiftedMatrixMap_val hM t c) i
  rw [hc] at hz'
  have hsum : (raiseColumn M j₀).mulVec l i =
      M.mulVec x i + X 0 * M.mulVec (fun j => (c j).val) i := by
    change (∑ j, _ * _) = (∑ j, M i j * x j) + X 0 * (∑ j, M i j * (c j).val)
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : j = j₀
    · subst j
      simp [raiseColumn, l, x, mul_assoc]
    · simp [raiseColumn, l, hj, mul_add, mul_left_comm]
  rw [hsum, ← show (z i).val = M.mulVec (fun j => (c j).val) i from hz', ← hz i, hres]
  abel

end FrobergFourMixed.CrossBlock

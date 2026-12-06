module

public import FrobergFour.Mixed.RankThreeSectionChart
public import FrobergFour.Mixed.SignedCrossRank

/-! Free coordinates of the rank-three kernel can be attained by varying the
alternating section entries. -/

@[expose] public section

noncomputable section

namespace FrobergFour.Mixed.RankThree

open Matrix

variable {K : Type*} [Field K] [Algebra ℚ K] {b : ℕ}

/-- At an invertible pivot the alternating section coordinates span the
whole rectangular kernel. The three free coordinates are supplied by
the three upper entries on the complementary block. -/
theorem exists_sectionCoordinates_of_mulVec_zero
    (A : Matrix (Fin b) (Fin (b+3)) K) (p : Fin (b+3) ≃ Fin b ⊕ Fin 3)
    [Invertible (A.submatrix id (fun k => p.symm (.inl k)))]
    (v : Fin (b+3) → K) (hv : A.mulVec v = 0) :
    ∃ B : Matrix (Fin (b+3)) (Fin (b+3)) K, B.transpose = -B ∧ sectionCoordinates B A = v := by
  let i : Fin b → Fin (b+3) := fun k => p.symm (.inl k)
  let j : Fin 3 → Fin (b+3) := fun k => p.symm (.inr k)
  let β := sectionChartFactor (A.submatrix id i) p
  have hβ : β ≠ 0 := (sectionChartFactor_isUnit (A.submatrix id i) p).ne_zero
  let w : Fin 3 → K := fun k => v (j k) / β
  let S : Matrix (Fin 3) (Fin 3) K :=
    !![0, w 2, -w 1; -w 2, 0, w 0; w 1, -w 0, 0]
  have hS : S.transpose = -S := by
    ext k l
    fin_cases k <;> fin_cases l <;> simp [S]
  let B := (Matrix.fromBlocks (0 : Matrix (Fin b) (Fin b) K)
    (0 : Matrix (Fin b) (Fin 3) K) (0 : Matrix (Fin 3) (Fin b) K) S).submatrix p p
  have hB : B.transpose = -B := by
    ext k l
    have hsk (a c : Fin 3) : S c a = -S a c := congrFun (congrFun hS a) c
    unfold B
    simp only [Matrix.transpose_apply, Matrix.neg_apply, Matrix.submatrix_apply]
    rcases p k with k' | k' <;> rcases p l with l' | l'
    · simp
    · simp
    · simp
    · exact hsk k' l'
  have hBii : B.submatrix i i = 0 := by
    ext k l
    simp [B, i]
  have hBij : B.submatrix i j = 0 := by
    ext k l
    simp [B, i, j]
  have hBjj : B.submatrix j j = S := by
    ext k l
    simp [B, j]
  refine ⟨B, hB, eq_of_mulVec_zero_of_free_eq A p
    (sectionCoordinates_kernel B A (fun k l => congrArg (fun T => T l k) hB)) hv ?_⟩
  intro k
  rw [sectionCoordinates_eq_linear_on_chart B hB A p k]
  change β * signedResidualEntries
    (sectionResidual (A.submatrix id i) (B.submatrix i i) (A.submatrix id j)
      (B.submatrix i j) (B.submatrix j j)) k = v (j k)
  rw [hBii, hBij, hBjj]
  have hres : sectionResidual (A.submatrix id i) 0 (A.submatrix id j) 0 S = S := by
    simp [sectionResidual]
  rw [hres]
  have hw : signedResidualEntries S k = w k := by
    fin_cases k <;> simp [signedResidualEntries, S]
  rw [hw]
  dsimp [w]
  field_simp

omit [Algebra ℚ K] in
/-- A linear family covering the rank-three kernel has at least three
independent coordinate combinations. -/
theorem rank_ge_three_of_covers_kernel {ι : Type*} [Fintype ι]
    (A : Matrix (Fin b) (Fin (b+3)) K) (hA : A.rank = b)
    (M : Matrix (Fin (b+3)) ι K)
    (hspan : ∀ v : Fin (b+3) → K, A.mulVec v = 0 → ∃ a : ι → K, M.mulVec a = v) :
    3 ≤ M.rank := by
  classical
  have hsub : A.mulVecLin.ker ≤ M.mulVecLin.range := by
    intro v hv
    change A.mulVec v = 0 at hv
    exact hspan v hv
  have hsum := A.mulVecLin.finrank_range_add_finrank_ker
  change A.rank + Module.finrank K A.mulVecLin.ker = Module.finrank K (Fin (b+3) → K) at hsum
  rw [hA, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hsum
  have hle := Submodule.finrank_mono hsub
  change Module.finrank K A.mulVecLin.ker ≤ M.rank at hle
  omega

omit [Algebra ℚ K] in
/-- A full rank rectangular matrix admits an invertible pivot, with three
complementary columns. -/
theorem exists_sectionPivot_of_rank
    (A : Matrix (Fin b) (Fin (b+3)) K) (hA : A.rank = b) :
    ∃ p : Fin (b+3) ≃ Fin b ⊕ Fin 3,
      (A.submatrix id (fun k => p.symm (.inl k))).det ≠ 0 := by
  classical
  have h := A.transpose.mulVecLin.finrank_range_add_finrank_ker
  change A.transpose.rank + Module.finrank K A.transpose.mulVecLin.ker =
    Module.finrank K (Fin b → K) at h
  rw [Matrix.rank_transpose, hA, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at h
  have hn : Module.finrank K A.transpose.mulVecLin.ker = 0 := by omega
  have hnull : A.transpose.mulVecLin.ker = ⊥ := Submodule.finrank_eq_zero.mp hn
  obtain ⟨p, hp⟩ := FrobergFourMixed.signedCrossPivot_of_kernel_zero A.transpose
    (fun y hy => (LinearMap.ker_eq_bot'.mp hnull) y hy)
  refine ⟨p, ?_⟩
  simpa only [← Matrix.transpose_submatrix, Matrix.det_transpose] using hp

end FrobergFour.Mixed.RankThree

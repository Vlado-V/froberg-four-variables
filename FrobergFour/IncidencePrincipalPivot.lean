module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
public import Mathlib.Tactic

/-!
# Actual principal pivots of skew matrices

An actual basis selected from the columns of a skew matrix also selects a
nonsingular principal submatrix.  The proof factors the full matrix through
its selected columns and uses skewness to identify the selected row rank.
No generic-rank, parity, or principal-minor existence hypothesis is used.
-/

@[expose] public section

noncomputable section

namespace FrobergFour.IncidencePrincipalPivot

open Matrix Module Submodule

variable {K ι : Type*} [Field K] [Fintype ι]

theorem rank_neg {a b : Type*} [Fintype b] (M : Matrix a b K) : (-M).rank = M.rank := by
  simpa only [neg_one_smul] using
    (Matrix.rank_smul_of_mem_nonZeroDivisors M
      (mem_nonZeroDivisors_of_ne_zero (neg_ne_zero.mpr (one_ne_zero : (1 : K) ≠ 0))))

/-- Selecting an independent spanning family of columns of a skew matrix
gives an actual nonsingular principal submatrix on those same indices. -/
theorem principal_det_ne_zero_of_column_basis {κ : Type*} [Fintype κ] [DecidableEq κ]
    (M : Matrix ι ι K) (hM : Mᵀ = -M) (a : κ → ι)
    (hspan : Submodule.span K (Set.range (M.col ∘ a)) =
      Submodule.span K (Set.range M.col))
    (hli : LinearIndependent K (M.col ∘ a)) :
    (M.submatrix a a).det ≠ 0 := by
  classical
  let N : Matrix ι κ K := M.submatrix id a
  let Piv : Matrix κ κ K := M.submatrix a a
  have hNcols : N.col = M.col ∘ a := rfl
  have hNrank : N.rank = M.rank := by
    rw [Matrix.rank_eq_finrank_span_cols, Matrix.rank_eq_finrank_span_cols, hNcols, hspan]
  have hcard : Fintype.card κ = M.rank := by
    rw [Matrix.rank_eq_finrank_span_cols, ← hspan, finrank_span_eq_card hli]
  have hNrange : LinearMap.range N.mulVecLin = LinearMap.range M.mulVecLin := by
    rw [Matrix.range_mulVecLin, Matrix.range_mulVecLin, hNcols, hspan]
  have hcol (j : ι) : ∃ v : κ → K, N.mulVecLin v = M.col j := by
    have hj : M.col j ∈ LinearMap.range M.mulVecLin := by
      rw [Matrix.range_mulVecLin]
      exact Submodule.subset_span ⟨j, rfl⟩
    rwa [← hNrange] at hj
  choose v hv using hcol
  let P : Matrix κ ι K := fun i j => v j i
  have hfactor : M = N * P := by
    ext i j
    change M i j = ∑ k, N i k * v j k
    simpa only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.col_apply]
      using (congrFun (hv j) i).symm
  have hrows : M.submatrix a id = Piv * P := by
    ext i j
    simpa only [Matrix.submatrix_apply, Matrix.mul_apply, N, Piv, id_eq] using
      congrArg (fun A : Matrix ι ι K => A (a i) j) hfactor
  have htranspose : M.submatrix a id = -Nᵀ := by
    ext i j
    exact congrArg (fun A : Matrix ι ι K => A j (a i)) hM
  have hRrank : (M.submatrix a id).rank = M.rank := by
    rw [htranspose, rank_neg, Matrix.rank_transpose, hNrank]
  have hPlower : M.rank ≤ Piv.rank := by
    rw [← hRrank, hrows]
    exact Matrix.rank_mul_le_left Piv P
  have hfull : Piv.rank = Fintype.card κ := by
    apply le_antisymm Piv.rank_le_card_width
    rw [hcard]
    exact hPlower
  have hliP : LinearIndependent K Piv.col := by
    apply linearIndependent_iff_card_eq_finrank_span.mpr
    change Fintype.card κ = finrank K (Submodule.span K (Set.range Piv.col))
    rw [← Matrix.rank_eq_finrank_span_cols, hfull]
  have hunit : IsUnit Piv := Matrix.linearIndependent_cols_iff_isUnit.mp hliP
  exact (Piv.isUnit_iff_isUnit_det.mp hunit).ne_zero

/-- Every skew matrix has a nonsingular principal minor of size equal to its
actual rank, with an actual injective selection of the original indices. -/
theorem exists_principal_minor_rank (M : Matrix ι ι K) (hM : Mᵀ = -M) :
    ∃ e : Fin M.rank → ι, Function.Injective e ∧ (M.submatrix e e).det ≠ 0 := by
  classical
  obtain ⟨κ, a, ha, hspan, hli⟩ := exists_linearIndependent' K M.col
  have : Finite κ := Finite.of_injective a ha
  let : Fintype κ := Fintype.ofFinite κ
  have hcard : Fintype.card κ = M.rank := by
    rw [Matrix.rank_eq_finrank_span_cols, ← hspan, finrank_span_eq_card hli]
  let eκ : Fin M.rank ≃ κ := (finCongr hcard).symm.trans (Fintype.equivFin κ).symm
  refine ⟨a ∘ eκ, ha.comp eκ.injective, ?_⟩
  change ((M.submatrix a a).submatrix eκ eκ).det ≠ 0
  rw [Matrix.det_submatrix_equiv_self]
  exact principal_det_ne_zero_of_column_basis M hM a hspan hli

/-- The determinant sign identity on the proved principal pivot forces the
actual rank of a skew matrix to be even in characteristic zero. -/
theorem even_rank [CharZero K] (M : Matrix ι ι K) (hM : Mᵀ = -M) : Even M.rank := by
  classical
  obtain ⟨e, _, hdet⟩ := exists_principal_minor_rank M hM
  let P := M.submatrix e e
  have hP : Pᵀ = -P := by
    ext i j
    exact congrArg (fun A : Matrix ι ι K => A (e i) (e j)) hM
  have hd : P.det = (-1 : K) ^ M.rank * P.det := by
    calc
      P.det = Pᵀ.det := (Matrix.det_transpose P).symm
      _ = (-P).det := congrArg Matrix.det hP
      _ = (-1 : K) ^ M.rank * P.det := by rw [Matrix.det_neg, Fintype.card_fin]
  by_contra he
  have ho : Odd M.rank := Nat.not_even_iff_odd.mp he
  rw [ho.neg_one_pow] at hd
  have hh : (2 : K) * P.det = 0 := by linear_combination hd
  exact hdet ((mul_eq_zero.mp hh).resolve_left two_ne_zero)

end FrobergFour.IncidencePrincipalPivot

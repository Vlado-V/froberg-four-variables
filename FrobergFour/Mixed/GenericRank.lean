module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.RingTheory.Localization.Integer
public import Mathlib.RingTheory.Localization.FractionRing

/-! Polynomial matrix rank on a rational principal open. The compression and
common-denominator lemmas come from `Froberg/MatrixRankSpecialization.lean` in
the previous equal-degree Fröberg formalization by Vlado Vojdanovski. -/

@[expose] public section

noncomputable section

namespace FrobergFourMixed

open Matrix Module

variable {K m n : Type*} [Field K]
  [Fintype m] [Fintype n]

/-- A matrix of rank `r` admits a square compression equal to the identity
of size `r`.  The witnesses are obtained from a basis of its actual image. -/
theorem exists_rank_compression (M : Matrix m n K) :
    ∃ X : Matrix n (Fin M.rank) K, ∃ Y : Matrix (Fin M.rank) m K,
      Y * M * X = 1 := by
  classical
  let f := M.mulVecLin
  change ∃ X : Matrix n (Fin (finrank K f.range)) K,
    ∃ Y : Matrix (Fin (finrank K f.range)) m K, Y * M * X = 1
  let b := Module.finBasis K f.range
  obtain ⟨s, hs⟩ := f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict
  obtain ⟨p, hp⟩ := f.range.subtype.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr f.range.injective_subtype)
  let x := s.comp b.equivFun.symm.toLinearMap
  let y := b.equivFun.toLinearMap.comp p
  refine ⟨LinearMap.toMatrix' x, LinearMap.toMatrix' y, ?_⟩
  apply Matrix.toLin'.injective
  rw [Matrix.toLin'_mul, Matrix.toLin'_mul, Matrix.toLin'_toMatrix' x,
    Matrix.toLin'_toMatrix' y, Matrix.toLin'_one]
  apply LinearMap.ext
  intro v
  change b.equivFun (p (f (s (b.equivFun.symm v)))) = v
  have hfs : f (s (b.equivFun.symm v)) = (b.equivFun.symm v).val :=
    congrArg Subtype.val (LinearMap.congr_fun hs (b.equivFun.symm v))
  have hpv : p (b.equivFun.symm v).val = b.equivFun.symm v :=
    LinearMap.congr_fun hp (b.equivFun.symm v)
  rw [hfs, hpv]
  exact b.equivFun.apply_symm_apply v

/-- Any nonsingular square compression gives a lower bound for rank. -/
theorem rank_ge_of_compression_det_ne_zero
    {r : ℕ} (M : Matrix m n K) (X : Matrix n (Fin r) K) (Y : Matrix (Fin r) m K)
    (hdet : (Y * M * X).det ≠ 0) : r ≤ M.rank := by
  have hle := (Matrix.rank_mul_le_left (Y * M) X).trans (Matrix.rank_mul_le_right Y M)
  rwa [Matrix.rank_of_det_ne_zero hdet, Fintype.card_fin] at hle

omit [Fintype m] in
/-- Writing the image in a basis factors a matrix through its rank. -/
theorem exists_rank_factorization (M : Matrix m n K) :
    ∃ X : Matrix m (Fin M.rank) K, ∃ Y : Matrix (Fin M.rank) n K, M = X * Y := by
  classical
  let f := M.mulVecLin
  change ∃ X : Matrix m (Fin (finrank K f.range)) K,
    ∃ Y : Matrix (Fin (finrank K f.range)) n K, M = X * Y
  let b := Module.finBasis K f.range
  let x := f.range.subtype.comp b.equivFun.symm.toLinearMap
  let y := b.equivFun.toLinearMap.comp f.rangeRestrict
  refine ⟨LinearMap.toMatrix' x, LinearMap.toMatrix' y, ?_⟩
  apply Matrix.toLin'.injective
  rw [Matrix.toLin'_mul, Matrix.toLin'_toMatrix', Matrix.toLin'_toMatrix']
  apply LinearMap.ext
  intro v
  change f v = (b.equivFun.symm (b.equivFun (f.rangeRestrict v))).val
  rw [b.equivFun.symm_apply_apply]
  rfl

/-- Extending the coefficient field preserves the rank of a finite matrix. -/
theorem matrix_rank_map_fieldHom {L : Type*} [Field L] (φ : K →+* L)
    (M : Matrix m n K) : (M.map φ).rank = M.rank := by
  classical
  apply le_antisymm
  · obtain ⟨X, Y, h⟩ := exists_rank_factorization M
    have h' : M.map φ = X.map φ * Y.map φ := by
      simpa only [Matrix.map_mul] using congrArg (fun A : Matrix m n K => A.map φ) h
    rw [h']
    exact ((Matrix.rank_mul_le_left _ _).trans (Matrix.rank_le_card_width _)).trans_eq
      (Fintype.card_fin _)
  · obtain ⟨X, Y, h⟩ := exists_rank_compression M
    apply rank_ge_of_compression_det_ne_zero (M.map φ) (X.map φ) (Y.map φ)
    rw [← Matrix.map_mul, ← Matrix.map_mul, h, Matrix.map_one φ (map_zero φ) (map_one φ), Matrix.det_one]
    exact one_ne_zero

section Denominators

variable {R F : Type*} [CommRing R] [IsDomain R] [Field F]
  [Algebra R F] [IsFractionRing R F]

/-- A single nonzero scalar clears all entries of a finite matrix. -/
theorem exists_matrix_integer_multiple (A : Matrix m n F) :
    ∃ s : R, s ≠ 0 ∧ ∃ A₀ : Matrix m n R,
      A₀.map (algebraMap R F) = algebraMap R F s • A := by
  classical
  obtain ⟨s, hs⟩ := IsLocalization.exist_integer_multiples_of_finite
    (nonZeroDivisors R) (fun ij : m × n => A ij.1 ij.2)
  choose U hU using hs
  refine ⟨s, nonZeroDivisors.ne_zero s.property, (fun i j => U (i, j)), ?_⟩
  ext i j
  change algebraMap R F (U (i, j)) = algebraMap R F (s : R) * A i j
  simpa only [Algebra.smul_def] using hU (i, j)

end Denominators

omit [Fintype m] [Fintype n] in
private theorem map_matrix_smul {R L : Type*} [Semiring R] [Semiring L]
    (g : R →+* L) (c : R) (A : Matrix m n R) : (c • A).map g = g c • A.map g := by
  ext i j
  exact map_mul g c (A i j)

section Polynomial

variable {σ F : Type*} [Field F]
  [Algebra (MvPolynomial σ K) F] [IsFractionRing (MvPolynomial σ K) F]

/-- A polynomial matrix has its fraction-field rank on one principal open,
uniformly over fields admitting a map from its coefficient field. -/
theorem matrix_rank_principal_open (M : Matrix m n (MvPolynomial σ K)) :
    ∃ D : MvPolynomial σ K, D ≠ 0 ∧
      ∀ {L : Type*} [Field L] (f : K →+* L) (a : σ → L),
        MvPolynomial.eval₂ f a D ≠ 0 →
        (M.map (MvPolynomial.eval₂ f a)).rank =
          (M.map (algebraMap (MvPolynomial σ K) F)).rank := by
  classical
  let R := MvPolynomial σ K
  let φ : R →+* F := algebraMap R F
  let r := (M.map φ).rank
  obtain ⟨X, Y, hXY⟩ := exists_rank_factorization (M.map φ)
  obtain ⟨s, hs, X₀, hX⟩ := exists_matrix_integer_multiple (R := R) X
  obtain ⟨t, ht, Y₀, hY⟩ := exists_matrix_integer_multiple (R := R) Y
  change X₀.map φ = φ s • X at hX
  change Y₀.map φ = φ t • Y at hY
  have hinj : Function.Injective φ := IsFractionRing.injective R F
  have hprod : X₀ * Y₀ = (s * t) • M := by
    apply Matrix.map_injective hinj
    simp only [Matrix.map_mul, hX, hY, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      map_matrix_smul, map_mul, ← hXY]
    rw [mul_comm (φ t) (φ s)]
  obtain ⟨U, V, hVU⟩ := exists_rank_compression (M.map φ)
  obtain ⟨p, hp, U₀, hU⟩ := exists_matrix_integer_multiple (R := R) U
  obtain ⟨q, hq, V₀, hV⟩ := exists_matrix_integer_multiple (R := R) V
  change U₀.map φ = φ p • U at hU
  change V₀.map φ = φ q • V at hV
  let E := (V₀ * M * U₀).det
  have hE : E ≠ 0 := by
    have hcomp : (V₀ * M * U₀).map φ = (φ q * φ p) • (1 : Matrix (Fin r) (Fin r) F) := by
      rw [Matrix.map_mul, Matrix.map_mul, hU, hV, Matrix.smul_mul,
        Matrix.smul_mul, Matrix.mul_smul, smul_smul, hVU]
    have hEF : φ E ≠ 0 := by
      rw [show E = (V₀ * M * U₀).det from rfl, RingHom.map_det,
        RingHom.mapMatrix_apply, hcomp, Matrix.det_smul, Matrix.det_one, mul_one]
      exact pow_ne_zero _ (mul_ne_zero ((map_ne_zero_iff _ hinj).mpr hq)
        ((map_ne_zero_iff _ hinj).mpr hp))
    exact fun h => hEF (by rw [h, map_zero])
  refine ⟨s * t * E, mul_ne_zero (mul_ne_zero hs ht) hE, ?_⟩
  intro L _ f a ha
  let ev : R →+* L := MvPolynomial.eval₂Hom f a
  change ev (s * t * E) ≠ 0 at ha
  rw [map_mul, mul_ne_zero_iff] at ha
  change (M.map ev).rank = r
  apply le_antisymm
  · have hprod_eval : X₀.map ev * Y₀.map ev = ev (s * t) • M.map ev := by
      simpa only [Matrix.map_mul, map_matrix_smul] using congrArg (fun M => M.map ev) hprod
    rw [← Matrix.rank_smul_of_mem_nonZeroDivisors (M.map ev) (mem_nonZeroDivisors_of_ne_zero ha.1),
      ← hprod_eval]
    exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_le_card_width _)
      |>.trans_eq (Fintype.card_fin r)
  · apply rank_ge_of_compression_det_ne_zero (M.map ev) (U₀.map ev) (V₀.map ev)
    simpa only [E, RingHom.map_det, RingHom.mapMatrix_apply, Matrix.map_mul] using ha.2

/-- A specialization over any infinite coefficient extension gives a lower
bound for the fraction-field rank over the original coefficients. -/
theorem specialization_rank_le_fraction_rank {L : Type*} [Field L] [Infinite L]
    (M : Matrix m n (MvPolynomial σ K)) (f : K →+* L) (a : σ → L) :
    (M.map (MvPolynomial.eval₂ f a)).rank ≤
      (M.map (algebraMap (MvPolynomial σ K) F)).rank := by
  classical
  obtain ⟨D, hD, hRank⟩ := matrix_rank_principal_open (F := F) M
  obtain ⟨X, Y, hYX⟩ := exists_rank_compression (M.map (MvPolynomial.eval₂ f a))
  let N := M.map (MvPolynomial.map f)
  let X₀ := X.map (MvPolynomial.C : L →+* MvPolynomial σ L)
  let Y₀ := Y.map (MvPolynomial.C : L →+* MvPolynomial σ L)
  let E := (Y₀ * N * X₀).det
  have eval_E (b : σ → L) : MvPolynomial.eval b E =
      (Y * M.map (MvPolynomial.eval₂ f b) * X).det := by
    rw [show E = (Y₀ * N * X₀).det from rfl, RingHom.map_det]
    simp only [RingHom.mapMatrix_apply, Matrix.map_mul, X₀, Y₀, N, Matrix.map_map,
      Function.comp_def, MvPolynomial.eval_C, MvPolynomial.eval_map]
    rfl
  have hEa : MvPolynomial.eval a E ≠ 0 := by
    rw [eval_E, hYX, Matrix.det_one]
    exact one_ne_zero
  have hE : E ≠ 0 := fun h => hEa (by rw [h, map_zero])
  have hD' : MvPolynomial.map f D ≠ 0 :=
    (map_ne_zero_iff _ (MvPolynomial.map_injective f f.injective)).mpr hD
  have hex : ∃ b : σ → L, MvPolynomial.eval b (MvPolynomial.map f D * E) ≠ 0 := by
    by_contra! h
    apply mul_ne_zero hD' hE
    apply MvPolynomial.funext
    intro b
    simpa only [map_zero] using h b
  obtain ⟨b, hb⟩ := hex
  rw [map_mul, MvPolynomial.eval_map, mul_ne_zero_iff, eval_E] at hb
  exact (rank_ge_of_compression_det_ne_zero _ X Y hb.2).trans_eq (hRank f b hb.1)

end Polynomial

end FrobergFourMixed

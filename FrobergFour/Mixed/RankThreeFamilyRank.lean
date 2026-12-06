module

public import FrobergFour.Mixed.RankThreeFamilyCoordinates
public import FrobergFour.Mixed.RankThreeGeometryRank

/-! A normalized chart point sees the whole rank-three kernel among the
coefficient directions of the universal polynomial section. -/

@[expose] public section

noncomputable section
open scoped BigOperators

namespace FrobergFour.Mixed.RankThree

open FrobergFourMixed FrobergFour.Incidence FrobergFour.Incidence.GenericRank MvPolynomial Matrix

variable {b n : ℕ} {K E : Type*} [Field K] [Field E] [CharZero K] [CharZero E]

omit [CharZero K] [CharZero E] in
private theorem map_sectionCoefficientBivector_skew (N : ℕ)
    (e : Fin (b+3) → ℕ) (φ : Poly K (n+1) →+* E) (a : KernelSectionCoefficients (n+1) N e) :
    ((sectionCoefficientBivector (K := K) (n+1) N e a).val.map φ).transpose =
      -((sectionCoefficientBivector (K := K) (n+1) N e a).val.map φ) := by
  unfold sectionCoefficientBivector
  rw [map_alternatingFromUpper]
  exact alternatingFromUpper_transpose _ _

private def evaluatedCoefficientBivector (N : ℕ) (e : Fin (b+3) → ℕ)
    (φ : Poly K (n+1) →+* E) (a : KernelSectionCoefficients (n+1) N e) :
    sectionSkewSubmodule b E :=
  ⟨(sectionCoefficientBivector (K := K) (n+1) N e a).val.map φ,
    map_sectionCoefficientBivector_skew N e φ a⟩

omit [CharZero K] [CharZero E] in
private theorem evaluatedCoefficientBivector_pivot (N : ℕ) (e : Fin (b+3) → ℕ)
    (φ : Poly K (n+1) →+* E) (x : Fin (n+1)) (hx : φ (X x) = 1) (ij : Upper (b+3)) :
    (evaluatedCoefficientBivector N e φ (pivotCoefficientIndex (sectionEntryDegree N e) x ij)).val =
      alternatingFromUpper (b+3) (fun kl => if kl = ij then (1 : E) else 0) := by
  classical
  change ((alternatingFromUpper (b+3) fun kl =>
    if kl = ij then monomial (monomialExponent (n+1) (sectionEntryDegree N e ij)
      (pivotPower x (sectionEntryDegree N e ij))) (1 : K) else 0).map φ) = _
  rw [map_alternatingFromUpper]
  congr 1
  funext kl
  by_cases h : kl = ij
  · subst kl
    simp [← X_pow_eq_monomial, hx]
  · simp [h]

omit [CharZero K] in
private theorem exists_evaluatedCoefficientBivector_sum (N : ℕ) (e : Fin (b+3) → ℕ)
    (φ : Poly K (n+1) →+* E) (x : Fin (n+1)) (hx : φ (X x) = 1)
    (B : sectionSkewSubmodule b E) :
    ∃ a : KernelSectionCoefficients (n+1) N e → E,
      ∑ ψ, a ψ • evaluatedCoefficientBivector N e φ ψ = B := by
  classical
  let d := sectionEntryDegree N e
  let a : KernelSectionCoefficients (n+1) N e → E := fun ψ =>
    if ψ.2 = pivotPower x (d ψ.1) then B.val ψ.1.val.1 ψ.1.val.2 else 0
  refine ⟨a, Subtype.ext ?_⟩
  rw [Submodule.coe_sum]
  simp only [Submodule.coe_smul]
  rw [Fintype.sum_sigma]
  have hs (ij : Upper (b+3)) :
      (∑ k : Sym (Fin (n+1)) (d ij), a ⟨ij,k⟩ • (evaluatedCoefficientBivector N e φ ⟨ij,k⟩).val) =
        B.val ij.val.1 ij.val.2 • alternatingFromUpper (b+3) (fun kl => if kl = ij then (1 : E) else 0) := by
    rw [Finset.sum_eq_single (pivotPower x (d ij))]
    · rw [show a ⟨ij, pivotPower x (d ij)⟩ = B.val ij.val.1 ij.val.2 by simp [a]]
      exact congrArg (B.val ij.val.1 ij.val.2 • ·)
        (evaluatedCoefficientBivector_pivot N e φ x hx ij)
    · intro k _ hk
      simp [a, hk]
    · simp
  change (∑ ij : Upper (b+3), ∑ k : Sym (Fin (n+1)) (d ij),
    a ⟨ij,k⟩ • (evaluatedCoefficientBivector N e φ ⟨ij,k⟩).val) = B.val
  rw [Finset.sum_congr rfl (fun ij _ => hs ij)]
  have hB : B.val.transpose = -B.val := B.property
  ext i j
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  rcases lt_trichotomy i j with hij | rfl | hji
  · simp [alternatingFromUpper, hij, Finset.sum_ite_eq]
  · simp [alternatingFromUpper, skew_diag_zero _ hB]
  · have h := congrArg (fun T : Matrix (Fin (b+3)) (Fin (b+3)) E => T i j) hB
    simp only [Matrix.transpose_apply, Matrix.neg_apply] at h
    simp [alternatingFromUpper, hji, not_lt_of_gt hji, mul_neg, Finset.sum_neg_distrib, h]

/-- One coordinate equal to one realizes every allowed scalar skew entry by
a pure power of that coordinate. The resulting coefficient map has rank
at least three whenever the evaluated rectangular map is of full row rank. -/
theorem bundleSectionCoefficientMatrix_map_rank
    (N : ℕ) (e : Fin (b+3) → ℕ) (s : Fin b → ℕ) (σ : Type*)
    (φ : Poly (BundleBaseField (n+1) N e s σ) (n+1) →+* E)
    (x : Fin (n+1)) (hx : φ (X x) = 1)
    (hA : ((baseBundleMap (n+1) N e s σ).map φ).rank = b) :
    3 ≤ ((bundleSectionCoefficientMatrix (n+1) N e s σ).map φ).rank := by
  classical
  let A := (baseBundleMap (n+1) N e s σ).map φ
  apply rank_ge_three_of_covers_kernel A hA
  intro v hv
  obtain ⟨p, hp⟩ := exists_sectionPivot_of_rank A hA
  let := Matrix.invertibleOfIsUnitDet (A.submatrix id (fun k => p.symm (.inl k)))
    (isUnit_iff_ne_zero.mpr hp)
  obtain ⟨B,hB,hv'⟩ := exists_sectionCoordinates_of_mulVec_zero A p v hv
  obtain ⟨a,ha⟩ := exists_evaluatedCoefficientBivector_sum N e φ x hx ⟨B,hB⟩
  have hsum := congrArg (sectionCoordinatesLinearMapOfDet A p hp) ha
  rw [map_sum] at hsum
  simp_rw [map_smul, sectionCoordinatesLinearMapOfDet_apply] at hsum
  have hS (ψ : KernelSectionCoefficients (n+1) N e) (i j : Fin (b+3)) :
      (sectionCoefficientBivector (K := BundleBaseField (n+1) N e s σ) (n+1) N e ψ).val i j =
        -(sectionCoefficientBivector (K := BundleBaseField (n+1) N e s σ) (n+1) N e ψ).val j i :=
    congrArg (fun T : Matrix (Fin (b+3)) (Fin (b+3))
      (Poly (BundleBaseField (n+1) N e s σ) (n+1)) => T j i)
      (sectionCoefficientBivector (K := BundleBaseField (n+1) N e s σ) (n+1) N e ψ).property
  refine ⟨a, ?_⟩
  funext i
  rw [← hv', ← congrFun hsum i]
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, bundleSectionCoefficientMatrix,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro ψ _
  rw [map_sectionCoordinates φ _ _ (hS ψ), mul_comm]
  rfl

end FrobergFour.Mixed.RankThree

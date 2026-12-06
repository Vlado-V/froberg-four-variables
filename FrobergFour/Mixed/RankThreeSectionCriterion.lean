module

public import FrobergFour.Mixed.RankThreeSectionCriterionConormal
public import FrobergFour.Mixed.RankThreeSectionCriterionRange
public import FrobergFour.Mixed.RankThreeSectionCriterionAffine

/-! The first syzygy presentation from the alternating resolution identifies
the kernel of the section's conormal map on its affine point chart. -/

@[expose] public section

noncomputable section

open scoped BigOperators Matrix

namespace FrobergFour.Mixed.RankThree

open FrobergFour.Pfaffian FrobergFour.PfaffianHomotopy FrobergFour.PfaffianResolution
open FrobergFour.Mixed FrobergFourMixed MvPolynomial Matrix

private theorem sectionSource_mem_conormal_iff_full
    {R E : Type*} [CommRing R] [CommRing E] {b : ℕ}
    (Q : Ideal R) (e : R ⧸ Q ≃+* E) (p : OddIndex (b + 1) → Q)
    (u : Fin (b + 3) → E) :
    u ∈ chartConormalSubmodule Q e (fun i => p ((sectionIndex b).symm (Sum.inl i))) ↔
      (fun i => Sum.elim u 0 (sectionIndex b i)) ∈ chartConormalSubmodule Q e p := by
  change (∑ i, e.symm (u i) • Q.toCotangent (p ((sectionIndex b).symm (Sum.inl i)))) = 0 ↔
    (∑ i, e.symm (Sum.elim u 0 (sectionIndex b i)) • Q.toCotangent (p i)) = 0
  let z (i : Fin (b + 3) ⊕ Fin b) :=
    e.symm (Sum.elim u 0 i) • Q.toCotangent (p ((sectionIndex b).symm i))
  have hz := Fintype.sum_equiv (sectionIndex b)
    (fun i => e.symm (Sum.elim u 0 (sectionIndex b i)) • Q.toCotangent (p i)) z
    (fun i => by simp [z])
  rw [hz, Fintype.sum_sum_type]
  simp [z]

/-- In the fibre of a full-row-rank rectangular matrix, every conormal
relation on the source Pfaffians is an evaluated row. The syzygy
presentation is taken over the affine ring before passing to the field. -/
theorem sectionConormal_eq_rowRange
    {R E : Type*} [CommRing R] [Algebra ℚ R] [Field E] [CharZero E] {b : ℕ}
    (B : Matrix (Fin (b + 3)) (Fin (b + 3)) R)
    (A : Matrix (Fin b) (Fin (b + 3)) R)
    (hSkew : ∀ i j, B i j = -B j i)
    (Q : Ideal R) (hQ : Q = maximalPfaffianIdeal R (b + 1) (sectionMatrix B A))
    (e : R ⧸ Q ≃+* E)
    (hRank : (A.map (e.toRingHom.comp (Ideal.Quotient.mk Q))).rank = b)
    (hex : Function.Exact (sectionMatrix B A).mulVecLin
      (rowMap R (signedMaximalPfaffians R (b + 1) (sectionMatrix B A)))) :
    chartConormalSubmodule Q e (fun i => ⟨sectionCoordinates B A i,
      hQ ▸ Ideal.subset_span ⟨(sectionIndex b).symm (Sum.inl i), rfl⟩⟩) =
      (A.map (e.toRingHom.comp (Ideal.Quotient.mk Q))).transpose.mulVecLin.range := by
  let φ := e.toRingHom.comp (Ideal.Quotient.mk Q)
  let M := sectionMatrix B A
  let p := signedMaximalPfaffians R (b + 1) M
  have hp (i) : p i ∈ Q := hQ ▸ Ideal.subset_span ⟨i, rfl⟩
  let P (i) : Q := ⟨p i, hp i⟩
  have hzero (i) : signedMaximalPfaffians E (b + 1) (sectionMatrix (B.map φ) (A.map φ)) i = 0 := by
    rw [← sectionMatrix_map]
    refine (map_signedMaximalPfaffians R φ (b + 1) M (sectionMatrix_skew B A hSkew) i).symm.trans ?_
    change e (Ideal.Quotient.mk Q (p i)) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr (hp i), map_zero]
  have hFull : chartConormalSubmodule Q e P = (M.map φ).mulVecLin.range :=
    chartConormal_eq_presentation_range p M Q hQ e hex
  have hskew' (i j) : B.map φ i j = -B.map φ j i :=
    (congrArg φ (hSkew i j)).trans (map_neg φ _)
  ext u
  refine (sectionSource_mem_conormal_iff_full Q e P u).trans ?_
  rw [hFull]
  change _ ∈ ((sectionMatrix B A).map φ).mulVecLin.range ↔ _
  rw [sectionMatrix_map]
  exact sectionSource_mem_range_iff (B.map φ) (A.map φ) hskew' hRank hzero u

/-- On the affine chart of the homogeneous section, its conormal kernel
consists of the evaluated rows of the rectangular matrix. The vanishing graded piece on the
coordinate hyperplane gives the polynomial syzygy resolution. -/
theorem kernelSection_chartConormal_eq_rowRange
    {K E : Type*} [Field K] [CharZero K] [Field E] [Algebra K E] {b : ℕ}
    (N : ℕ) (e : Fin (b + 3) → ℕ) (s : Fin b → ℕ)
    (B : Matrix (Fin (b + 3)) (Fin (b + 3)) (Poly K 4))
    (A : Matrix (Fin b) (Fin (b + 3)) (Poly K 4))
    (hB : ∀ i j, PfaffianHomogeneity.WeightedDegree 1 (B i j)
      (((N : ℤ) - e i) + ((N : ℤ) - e j)))
    (hSkew : ∀ i j, B i j = -B j i) (hA : MatrixHasShifts A.transpose e s)
    (hs : ∀ j, s j ≤ 2 * N) (hdet : (∑ i, e i) = (∑ j, s j) + 2 * N)
    {u : ℕ} (hu : 0 < u) (hSection : hilbertFunction K 3
      (maximalPfaffianIdeal (Poly K 3) (b + 1)
        ((sectionMatrix B A).map (coordinateSection 3))) u = 0)
    (J : Ideal (Poly K 3)) (hJ : J =
      (maximalPfaffianIdeal (Poly K 4) (b + 1) (sectionMatrix B A)).map
        (coordinateAtOne 3).toRingHom)
    (g : (Poly K 3 ⧸ J) ≃ₐ[K] E)
    (hRank : (A.map (polynomialChartEvaluation (coordinateAtOne 3) J g)).rank = b) :
    polynomialChartConormal (coordinateAtOne 3) J g (kernelSection N e s B A hB hSkew hA hs hdet)
      (fun i => hJ ▸ Ideal.mem_map_of_mem _ (Ideal.subset_span
        ⟨(sectionIndex b).symm (Sum.inl i), rfl⟩)) =
      (A.map (polynomialChartEvaluation (coordinateAtOne 3) J g)).transpose.mulVecLin.range := by
  let : CharZero E := charZero_of_injective_algebraMap (algebraMap K E).injective
  let δ := (coordinateAtOne (K := K) 3).toRingHom
  let M := sectionMatrix B A
  let M' := sectionMatrix (B.map δ) (A.map δ)
  have hM : M.map δ = M' := sectionMatrix_map δ B A
  have hSkew' (i j) : B.map δ i j = - B.map δ j i :=
    (congrArg δ (hSkew i j)).trans (map_neg δ _)
  have hp (i) : δ (signedMaximalPfaffians (Poly K 4) (b + 1) M i) =
      signedMaximalPfaffians (Poly K 3) (b + 1) M' i := by
    rw [← hM]
    exact map_signedMaximalPfaffians _ δ _ M (sectionMatrix_skew B A hSkew) i
  have hJ' : J = maximalPfaffianIdeal (Poly K 3) (b + 1) M' := by
    rw [hJ, maximalPfaffianIdeal, Ideal.map_span, ← Set.range_comp]
    exact congrArg (fun p => Ideal.span (Set.range p)) (funext hp)
  have hx := coordinateAtOne_pfaffian_syzygies_exact M (sectionMatrix_skew B A hSkew) _
    (sectionMaximalPfaffians_homogeneous N e s B A hB hSkew hA hs hdet) hu hSection
  change Function.Exact (M.map δ).mulVecLin
    (rowMap (Poly K 3) (signedMaximalPfaffians (Poly K 3) (b + 1) (M.map δ))) at hx
  rw [hM] at hx
  have hChart := sectionConormal_eq_rowRange (B.map δ) (A.map δ) hSkew' J hJ'
    g.toRingEquiv hRank hx
  refine Eq.trans ?_ hChart
  unfold polynomialChartConormal
  congr 1
  funext i
  exact Subtype.ext (hp ((sectionIndex b).symm (Sum.inl i)))

end FrobergFour.Mixed.RankThree

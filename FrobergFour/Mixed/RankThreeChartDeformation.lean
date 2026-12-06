module

public import FrobergFour.Mixed.RankThreeConormal
public import FrobergFour.Mixed.RankThreeCohomologyResidue
public import FrobergFour.Mixed.RankThreeSectionCriterionSubstitution
public import FrobergFour.Mixed.RankThreeGlobalSurjectivity
public import FrobergFour.Mixed.RankThreePrescription
public import FrobergFour.Mixed.PfaffianGeometryRelationKernel

/-! The first variation of the prescribed system is computed on the
affine chart of the rank-three section. -/

@[expose] public section

noncomputable section
open scoped BigOperators

namespace FrobergFour.Mixed.RankThree

open FrobergFourMixed FrobergFourMixed.PfaffianHomogeneity
open FrobergFour.Pfaffian FrobergFour.PfaffianResolution Matrix MvPolynomial

attribute [local instance] MvPolynomial.gradedAlgebra

variable {K : Type*} [Field K] [CharZero K]

/-- The complementary cofactor degrees are small enough that membership in
the point ideal only involves the retained low-degree coordinates. -/
theorem lowDegree_mem_retainedSection {b m c : ℕ}
    (part : Fin (b+3) ≃ Fin m ⊕ Fin c) (p v : ℕ)
    (hp : v < p) (e : Fin (b+3) → ℕ) (s : Fin b → ℕ)
    (hAux : ∀ j, e (part.symm (.inr j)) = p) (hs : ∀ j, s j ≤ p+1)
    (B : Matrix (Fin (b+3)) (Fin (b+3)) (Poly K 4))
    (A : Matrix (Fin b) (Fin (b+3)) (Poly K 4))
    (hB : ∀ i j, WeightedDegree 1 (B i j) ((((p+1 : ℕ) : ℤ)-e i) + (((p+1 : ℕ) : ℤ)-e j)))
    (hSkew : ∀ i j, B i j = -B j i) (hA : MatrixHasShifts A.transpose e s)
    (hdet : (∑ i, e i) = (∑ j, s j) + 2*(p+1))
    (f : Forms K 4 v)
    (hf : f.val ∈ maximalPfaffianIdeal (Poly K 4) (b+1) (sectionMatrix B A)) :
    f.val ∈ Ideal.span (Set.range (fun i : Fin m =>
      sectionCoordinates B A (part.symm (.inl i)))) := by
  classical
  let w (i : OddIndex (b+1)) := sectionGeneratorDegree (p+1) e s (sectionIndex b i)
  have hsθ (j : Fin b) : s j ≤ 2*(p+1) := by have := hs j; omega
  let g := pfaffianForms (sectionMatrix B A) w
    (sectionMaximalPfaffians_homogeneous (p+1) e s B A hB hSkew hA hsθ hdet)
  let R : Set (OddIndex (b+1)) := Set.range (fun i : Fin m =>
    (sectionIndex b).symm (.inl (part.symm (.inl i))))
  have hw (i : OddIndex (b+1)) (hi : i ∉ R) : v < w i := by
    cases h : sectionIndex b i with
    | inr j =>
      have hj := hs j
      change v < sectionGeneratorDegree (p+1) e s (sectionIndex b i)
      rw [h]
      change v < 2*(p+1)-s j
      omega
    | inl j =>
      have hj : i = (sectionIndex b).symm (.inl j) := (Equiv.eq_symm_apply _).mpr h
      obtain ⟨q, rfl⟩ := part.symm.surjective j
      cases q with
      | inl k => exact False.elim (hi ⟨k, hj.symm⟩)
      | inr k =>
        change v < sectionGeneratorDegree (p+1) e s (sectionIndex b i)
        rw [h]
        change v < e (part.symm (.inr k))
        rwa [hAux k]
  have h := mem_retainedIdeal_of_low_degree g R hw f hf
  apply (show retainedIdeal g R ≤ _ by
    apply Ideal.span_le.mpr
    rintro _ ⟨⟨i, ⟨a, rfl⟩⟩, rfl⟩
    exact Ideal.subset_span ⟨a, rfl⟩) h

set_option maxHeartbeats 1600000 in
/-- The conormal row lifting argument in Section 4 applied to an actual
rank-three kernel section over the generic coefficient field. -/
theorem generic_vanish_of_kernelChartDeformation {b m c k r : ℕ}
    (p t : ℕ) (hp : 2 ≤ p) (ht : 2*(p+1)-4 < t)
    (part : Fin (b+3) ≃ Fin m ⊕ Fin c) (pres : Fin r ≃ Fin m ⊕ Fin k)
    (e : Fin (b+3) → ℕ) (s : Fin b → ℕ) (d : Fin r → ℕ)
    (he : ∀ i, e i ≤ p) (hs : ∀ j, s j ≤ p+1)
    (hAux : ∀ a, e (part.symm (.inr a)) = p)
    (hKeep : ∀ a, d (pres.symm (.inl a)) = e (part.symm (.inl a)))
    (hpTail : ∀ a, p ≤ d (pres.symm (.inr a)))
    (hdet : (∑ i, e i) = (∑ j, s j) + 2*(p+1))
    (B : Matrix (Fin (b+3)) (Fin (b+3)) (Poly K 4))
    (A : Matrix (Fin b) (Fin (b+3)) (Poly K 4))
    (C : Matrix (Fin c) (Fin k) (Poly K 4))
    (hB : ∀ i j, WeightedDegree 1 (B i j) ((((p+1 : ℕ) : ℤ)-e i) + (((p+1 : ℕ) : ℤ)-e j)))
    (hSkew : ∀ i j, B i j = -B j i) (hA : MatrixHasShifts A.transpose e s)
    (hC : MatrixHasShifts C (fun _ => 0) (fun j => d (pres.symm (.inr j))-p))
    (hNormalized : MatrixHasShifts A (fun j => p+1-s j) (fun j => p+1-e j))
    (hSections : Function.Surjective (shiftedMatrixMap A
      (fun j => p+1-s j) (fun i => p+1-e i) (p+1)))
    (hsθ : ∀ j, s j ≤ 2*(p+1))
    (hSection : ∃ u : ℕ, 0 < u ∧ hilbertFunction K 3
      (maximalPfaffianIdeal (Poly K 3) (b+1) ((sectionMatrix B A).map (coordinateSection 3))) u = 0)
    (hField : IsField (Poly K 3 ⧸
      (maximalPfaffianIdeal (Poly K 4) (b+1) (sectionMatrix B A)).map (coordinateAtOne 3).toRingHom)) :
    let F := rankThreePrescribedForms p part pres
      (kernelSection (p+1) e s B A hB hSkew hA hsθ hdet) C hKeep hAux hpTail hC
    let Q := maximalPfaffianIdeal (Poly K 4) (b+1) (sectionMatrix B A)
    (∀ i, (F i).val ∈ Q) →
    (∀ f : Forms K 4 t, f.val ∈ Q ↔ f.val ∈ degreeIdeal K 4 d F) →
    (∀ x : (i : Fin r) → Multipliers K 4 (d i) t, multiplication F t x = 0 →
      (∀ i, (x i).val ∈ Q) → x ∈ (koszulBoundary F t).range) →
    genericHilbertFunction 4 d t = 0 ∨ genericFirstKoszulHomology 4 d t = 0 := by
  classical
  intro F Q hF hDegree hBoundary
  let N := p+1
  let τ := 2*N-4
  let J := Q.map (coordinateAtOne 3).toRingHom
  let E := Poly K 3 ⧸ J
  let _ : Field E := hField.toField
  let g : (Poly K 3 ⧸ J) ≃ₐ[K] E := AlgEquiv.refl
  let φ := polynomialChartEvaluation (coordinateAtOne 3) J g
  let X0 : Forms K 4 1 := ⟨X 0, isHomogeneous_X K 0⟩
  obtain ⟨hQ, hOne, hMap, hFull, ρ, hρ, hDual⟩ :=
    section_chart_properties N (by omega) e s B A hB hSkew hA
      (fun i => by have := he i; omega) hsθ hdet hSection g
  let S := kernelSection N e s B A hB hSkew hA hsθ hdet
  let a (j : Fin m) := e (part.symm (.inl j))
  let dTail (j : Fin k) := d (pres.symm (.inr j))
  let f (j : Fin m) : Forms K 4 (a j) := S (part.symm (.inl j))
  let aux (j : Fin c) := (S (part.symm (.inr j))).val
  have hSF (i : Fin (b+3)) : (S i).val ∈ Q :=
    degreeIdeal_kernelSection_le_maximalPfaffianIdeal N e s B A hB hSkew hA hsθ hdet
      (Ideal.subset_span ⟨i, rfl⟩)
  have hFormF (i : Fin r) : (F i).val =
      Sum.elim (fun j => (f j).val) (fun l => ∑ j, C j l * aux j) (pres i) := rfl
  have hFormS (i : Fin (b+3)) : (S i).val =
      Sum.elim (fun j => (f j).val) aux (part i) := by
    obtain ⟨i, rfl⟩ := part.symm.surjective i
    rw [Equiv.apply_symm_apply]
    cases i <;> rfl
  have hDC : MatrixHasShifts C (fun _ => p) dTail := by
    have h := matrixHasShifts_add_common hC p
    intro i j
    simpa [dTail, Nat.sub_add_cancel (hpTail j)] using h i j
  have hRank : (A.map φ).rank = b := by
    obtain ⟨I, hI⟩ := FrobergFourMixed.RankThree.presentation_chart_split hNormalized hSections
      (fun _ => Nat.sub_le _ _) X0 φ.toRingHom hOne
    have honto : Function.Surjective (A.map φ).mulVecLin := by
      intro v
      refine ⟨I *ᵥ v, ?_⟩
      change (A.map φ.toRingHom) *ᵥ (I *ᵥ v) = v
      rw [Matrix.mulVec_mulVec, hI, Matrix.one_mulVec]
    change Module.finrank E (A.map φ).mulVecLin.range = b
    rw [LinearMap.range_eq_top.mpr honto, finrank_top, Module.finrank_fintype_fun_eq_card,
      Fintype.card_fin]
  obtain ⟨u, hu, hSection'⟩ := hSection
  let hSJ (i : Fin (b+3)) : coordinateAtOne 3 (S i).val ∈ J :=
    Ideal.mem_map_of_mem _ (hSF i)
  let hFJ (i : Fin r) : coordinateAtOne 3 (F i).val ∈ J :=
    Ideal.mem_map_of_mem _ (hF i)
  let H := polynomialChartConormal (coordinateAtOne 3) J g F hFJ
  have hConormalRows :
      polynomialChartConormal (coordinateAtOne 3) J g S hSJ = (A.map φ).transpose.mulVecLin.range :=
    kernelSection_chartConormal_eq_rowRange N e s B A hB hSkew hA hsθ hdet hu hSection' J rfl g hRank
  have hConormal := prescribedConormal_has_rowCoefficients (coordinateAtOne 3) J g
    pres part F S hFJ hSJ (fun i => (f i).val) aux C hFormF hFormS A hConormalRows
  have hRows (j : Fin b) : (∑ i, (S i).val * A j i) = 0 := by
    have eq := congrFun (sectionCoordinates_kernel B A hSkew) j
    change (∑ i, A j i * (S i).val) = 0 at eq
    simpa only [mul_comm (A j _)] using eq
  have hGlobal (z : (j : Fin b) → Forms K 4 (s j)) :
      ∃ v : (i : Fin (b+3)) → Forms K 4 (e i), ∀ j, ∑ i, A j i * (v i).val = (z j).val := by
    let Z (j : Fin b) : Multipliers K 4 (N-s j) N := ⟨(z j).val, by
      rw [Multipliers, ite_eq_left (Nat.sub_le _ _), Nat.sub_sub_self (hs j)]
      exact (z j).property⟩
    obtain ⟨V, hV⟩ := hSections Z
    let v (i : Fin (b+3)) : Forms K 4 (e i) := ⟨(V i).val, by
      have h := (V i).property
      change (V i).val ∈ Multipliers K 4 (N-e i) N at h
      have hi : e i ≤ N := (he i).trans (Nat.le_succ p)
      simpa only [Multipliers, ite_eq_left (Nat.sub_le N (e i)), Nat.sub_sub_self hi] using h⟩
    refine ⟨v, fun j => ?_⟩
    have h := congrFun (shiftedMatrixMap_val hNormalized N V) j
    rw [hV] at h
    exact h.symm
  have hLow (z : Multipliers K 4 p τ) (hz : φ z.val = 0) :
      z.val ∈ Ideal.span (Set.range (fun i => (f i).val)) := by
    by_cases h : p ≤ τ
    · let z' : Forms K 4 (τ-p) := ⟨z.val, by simpa only [Multipliers, ite_eq_left h] using z.property⟩
      exact lowDegree_mem_retainedSection part p (τ-p) (by dsimp [τ, N]; omega)
        e s hAux hs B A hB hSkew hA hdet z' ((hMap _ z').mp hz)
    · have hz0 : z.val = 0 := by simpa only [Multipliers, ite_eq_right h, Submodule.mem_bot] using z.property
      rw [hz0]
      exact Ideal.zero_mem _
  have hdEq : d = fun i => Sum.elim a dTail (pres i) := by
    funext i
    obtain ⟨j, rfl⟩ := pres.symm.surjective i
    rw [Equiv.apply_symm_apply]
    cases j with
    | inl j => exact hKeep j
    | inr j => rfl
  have heEq : e = fun i => Sum.elim a (fun _ => p) (part i) := by
    funext i
    obtain ⟨j, rfl⟩ := part.symm.surjective i
    rw [Equiv.apply_symm_apply]
    cases j with
    | inl j => rfl
    | inr j => exact hAux j
  have hLift := conormal_residue_le_chartRelationImage_of_rows_reindexed φ ρ pres part τ p
    a dTail d e hdEq heEq f aux C hDC hpTail F hFormF S hFormS s A hA hRows hGlobal hDual Q hQ
    (fun q hq => by
      change g (Ideal.Quotient.mk J (coordinateAtOne 3 q)) = 0
      have hm : coordinateAtOne 3 q ∈ J := Ideal.mem_map_of_mem _ hq
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr hm, map_zero])
    (fun j => hSF _) hLow H hConormal
  exact generic_vanish_of_rankThreeLift φ X0 hOne F τ t ht (hFull t ht)
    (chartFormEvaluation_ker_eq_range φ F t (fun f => (hMap t f).trans (hDegree f)))
    (chartRelationEvaluation_ker_le_of_polynomial_membership φ F t Q
      (fun v f => (hMap v f).mp) hBoundary)
    H ρ hρ (chartRelationImage_le_polynomialChartConormal (coordinateAtOne 3) J g F hFJ t) hLift

end FrobergFour.Mixed.RankThree

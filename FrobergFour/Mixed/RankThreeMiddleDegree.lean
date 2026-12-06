module

public import FrobergFour.Mixed.RankThreeCutoffPresentation
public import FrobergFour.Mixed.RankThreeCutoffShifts
public import FrobergFour.Mixed.RankThreePrescription
public import FrobergFour.Mixed.RankThreeRelationsEndpoint
public import FrobergFour.Mixed.RankThreeRelationsSaturation
public import FrobergFour.Mixed.RankThreeGenerationColumns
public import FrobergFour.Mixed.RankThreeChartDeformation
public import FrobergFour.Mixed.RankThreeCutoffGeometry

/-! Proposition 4.1. The graded kernel section realizes the required
middle-degree specialization for the prescribed degrees. -/

@[expose] public section

noncomputable section
open scoped BigOperators

namespace FrobergFour.Mixed.RankThree

open FrobergFourMixed FrobergFour.Pfaffian FrobergFour.PfaffianResolution
open FrobergFourMixed.PfaffianHomogeneity Matrix MvPolynomial

set_option maxHeartbeats 1500000 in
theorem middleDegree_vanish {r h t : ℕ}
    (D : Fin r → ℕ) (hr : 6 ≤ r) (hh : h ≤ r) (ht : 3 ≤ t)
    (hmin : ∀ i < r, 2 ≤ degreeAt D i)
    (hord : ∀ ⦃i j⦄, i ≤ j → j < r → degreeAt D i ≤ degreeAt D j)
    (hlo : ∀ i < h, degreeAt D i ≤ pfaffianHalf t)
    (hhi : ∀ i < r, h ≤ i → pfaffianHalf t < degreeAt D i)
    (hsix : (∑ i ∈ Finset.range 6, degreeAt D i) ≤ 3*t+4)
    (layout : FrobergFourMixed.RankThree.Shifts (degreeAt D) h t) :
    genericHilbertFunction 4 D t = 0 ∨ genericFirstKoszulHomology 4 D t = 0 := by
  classical
  let p := pfaffianHalf t
  let N := p+1
  let c := N - FrobergFourMixed.RankThree.lowWeight (degreeAt D) h N
  let b := h+c-3
  let e : Fin (b+3) → ℕ := fun i => FrobergFourMixed.RankThree.augmentedDegree (degreeAt D) h p i.val
  have hp : 2 ≤ p := by dsimp [p, pfaffianHalf]; omega
  have hwindow : t = 2*p-1 ∨ t = 2*p := by
    obtain ⟨hl, hu⟩ := pfaffianHalf_bounds t
    change t ≤ 2*p at hl
    change 2*p ≤ t+1 at hu
    omega
  obtain ⟨hpart, he, heMonotone, s, hs, hsum, hwidth, hunif, hspread⟩ :
      b+3 = h+c ∧ (∀ i, 2 ≤ e i ∧ e i ≤ p) ∧ Monotone e ∧
      ∃ s : Fin b → ℕ,
        (∀ j, e ⟨j.val+3, by omega⟩ ≤ s j ∧ s j ≤ N) ∧
        (∑ i, e i) = (∑ j, s j) + 2*N ∧
        (∀ i j, t-s j < 2*N-s i) ∧
        (0 < c → ∀ j, s j = N) ∧
        (∀ i j, s i ≤ s j+1) :=
    layout.finite_presentation ht (fun i hi => hmin i (hi.trans_le hh)) hlo
      (fun {_ _} hij hj => hord hij (hj.trans_le hh))
  let part : Fin (b+3) ≃ Fin h ⊕ Fin c := (finCongr hpart).trans finSumFinEquiv.symm
  let pres : Fin r ≃ Fin h ⊕ Fin (r-h) :=
    (finCongr (by omega : r = h+(r-h))).trans finSumFinEquiv.symm
  have hpresL (i : Fin h) : (pres.symm (.inl i)).val = i.val := by
    simp [pres, finSumFinEquiv_apply_left]
  have hpresR (i : Fin (r-h)) : (pres.symm (.inr i)).val = h + i.val := by
    simp [pres, finSumFinEquiv_apply_right]
  have hpartL (i : Fin h) : (part.symm (.inl i)).val = i.val := by
    simp [part, finSumFinEquiv_apply_left]
  have hpartR (i : Fin c) : (part.symm (.inr i)).val = h + i.val := by
    simp [part, finSumFinEquiv_apply_right]
  let w (i : Fin (r-h)) := D (pres.symm (.inr i)) - p
  let σ := ReplacementCoefficients (Fin c) w
  let A := universalBundleMap 4 N e s σ
  let B := universalSectionBivector 4 N e s σ
  let C := bundleReplacementMatrix N e s (Fin c) w
  have heN (i : Fin (b+3)) : e i ≤ N := (he i).2.trans (Nat.le_succ _)
  have hsN (j : Fin b) : s j ≤ N := (hs j).2
  have hB := universalSectionBivector_weighted 4 N e s σ heN
  have hSkew (i j : Fin (b+3)) : B i j = -B j i :=
    congrArg (fun M : Matrix (Fin (b+3)) (Fin (b+3)) _ => M j i)
      (universalSectionBivector_skew 4 N e s σ)
  have hA := universalBundleMap_hasShifts 4 N e s σ heN hsN
  have hsθ (j : Fin b) : s j ≤ 2*N := by have := hsN j; omega
  let S := kernelSection N e s B A hB hSkew hA hsθ hsum
  have hS : A.mulVec (fun i => (S i).val) = 0 := sectionCoordinates_kernel B A hSkew
  have hKeep (i : Fin h) : D (pres.symm (.inl i)) = e (part.symm (.inl i)) := by
    rw [← degreeAt_fin D]
    simp [e, hpresL, hpartL, FrobergFourMixed.RankThree.augmentedDegree, i.isLt]
  have hAux (i : Fin c) : e (part.symm (.inr i)) = p := by
    simp [e, hpartR, FrobergFourMixed.RankThree.augmentedDegree]
  have hExtra (i : Fin (r-h)) : p < D (pres.symm (.inr i)) := by
    rw [← degreeAt_fin D]
    have hi := (pres.symm (.inr i)).isLt
    rw [hpresR] at hi ⊢
    exact hhi _ hi (Nat.le_add_right ..)
  have hC : MatrixHasShifts C (fun _ => 0) w := bundleReplacementMatrix_hasShifts N e s (Fin c) w
  let F := rankThreePrescribedForms p part pres S C hKeep hAux (fun i => (hExtra i).le) hC
  obtain ⟨hSection, hField⟩ := bundleFamily_chart_geometry N e s σ (by omega) heMonotone
    (fun i => by have := (he i).1; omega) heN hsN hspread (fun j => (hs j).1) hsum
  let ret : Fin h ↪ Fin (b+3) := Function.Embedding.inl.trans part.symm.toEmbedding
  let toPrescribed : Fin h ↪ Fin r := Function.Embedding.inl.trans pres.symm.toEmbedding
  have hAux' (i : Fin (b+3)) (hi : i ∉ Set.range ret) : e i = p ∧ ∀ j, s j = N := by
    obtain ⟨q, rfl⟩ := part.symm.surjective i
    cases q with
    | inl i => exact False.elim (hi ⟨i, rfl⟩)
    | inr i => exact ⟨hAux i, hunif (Nat.zero_lt_of_lt i.isLt)⟩
  have hExtra' (i : Fin r) (hi : i ∉ Set.range toPrescribed) : p < D i := by
    obtain ⟨q, rfl⟩ := pres.symm.surjective i
    cases q with
    | inl i => exact False.elim (hi ⟨i, rfl⟩)
    | inr i => exact hExtra i
  have hDeg : ∀ i, D (toPrescribed i) = e (ret i) := hKeep
  have hForms : ∀ i, (F (toPrescribed i)).val = sectionCoordinates B A (ret i) :=
    rankThreePrescribedForms_inl p part pres S C hKeep hAux (fun i => (hExtra i).le) hC
  have hF (i : Fin r) : (F i).val ∈ maximalPfaffianIdeal _ (b+1) (sectionMatrix B A) :=
    degreeIdeal_kernelSection_le_maximalPfaffianIdeal N e s B A hB hSkew hA hsθ hsum
      (rankThreePrescribedForms_ideal_le p part pres S C hKeep hAux (fun i => (hExtra i).le) hC
        (Ideal.subset_span ⟨i, rfl⟩))
  have hSurjRows : Function.Surjective (shiftedMatrixMap A
      (fun i => 2*N-s i) (fun j => 2*N-e j) t) := by
    have htN : N ≤ t := by rcases hwindow with h | h <;> omega
    have hsat := universalBundleMap_surjective N (t-N) e s σ (by
      rcases hwindow with h | h <;> omega) heMonotone heN hsN hspread (fun j => (hs j).1) hsum
    have hShift := CrossBlock.embeddedUniversalCross_hasShifts
      (fun x : BundleMapCoefficients 4 N e s => (Sum.inr (Sum.inl x) : BundleParameters 4 N e s σ))
      (bundleCoefficientMap 4 N e s σ)
    have h := FrobergFourMixed.RankThree.presentation_surjective_add_shift (k := N) hShift hsat
    rw [Nat.sub_add_cancel htN] at h
    have hrow : (fun j => N - s j + N) = (fun j => 2*N - s j) := funext fun j => by
      have := hsN j
      omega
    have hcol : (fun i => N - e i + N) = (fun i => 2*N - e i) := funext fun i => by
      have := heN i
      omega
    have transport (a a' : Fin b → ℕ) (d d' : Fin (b+3) → ℕ)
        (ha : a = a') (hd : d = d')
        (hf : Function.Surjective (shiftedMatrixMap A a d t)) :
        Function.Surjective (shiftedMatrixMap A a' d' t) := by
      subst a'
      subst d'
      exact hf
    exact transport _ _ _ _ hrow hcol h
  have hPrescribed (v : Forms (BundleParameterField 4 N e s σ) 4 t) :
      v.val ∈ degreeIdeal _ 4 D F ↔ v.val ∈ degreeIdeal _ 4 e S := by
    by_cases hc : 0 < c
    · let _ : Nonempty (Fin c) := ⟨⟨0, hc⟩⟩
      have hweight : (∑ i ∈ Finset.range h, (p+1-degreeAt D i)) + c = p+1 := by
        have hbound : FrobergFourMixed.RankThree.lowWeight (degreeAt D) h N ≤ N := by
          dsimp [c] at hc
          omega
        exact Nat.add_sub_of_le hbound
      obtain ⟨select, hselect, htotal⟩ := FrobergFourMixed.RankThree.exists_auxiliary_columns
        r h c p (t-p) (degreeAt D) hr hh (by omega)
        (by rcases hwindow with h | h <;> omega) (by rcases hwindow with h | h <;> omega)
        hlo (fun i hi hir => hhi i hir hi) hweight (by
          rw [Nat.add_sub_of_le (by rcases hwindow with h | h <;> omega : p ≤ t)]
          exact hsix)
      have hColumnDegree :
          FrobergFourMixed.RankThree.auxiliaryColumnDegree r h c p (degreeAt D) =
            Sum.elim (fun _ : Fin b => 1) w := by
        funext i
        cases i with
        | inl i => rfl
        | inr j =>
          change degreeAt D (h+j.val) - p = D (pres.symm (.inr j)) - p
          simp only [← degreeAt_fin D (pres.symm (.inr j)), hpresR]
      rw [hColumnDegree] at hselect htotal
      let aux : Fin c ↪ Fin (b+3) := Function.Embedding.inr.trans part.symm.toEmbedding
      obtain ⟨hM, hgen⟩ := bundleProjectedMatrix_surjective N e s w aux (hunif hc)
        (fun i => by change N - e (part.symm (.inr i)) = 1; rw [hAux]; dsimp [N]; omega)
        select (t-p) (by simp) hselect htotal
      exact rankThreePrescribedForms_mem_iff p t part pres S C hKeep hAux
        (fun i => (hExtra i).le) hC A hS select _ hM hgen v
    · let select : Fin 0 → Fin b ⊕ Fin (r-h) := Fin.elim0
      apply rankThreePrescribedForms_mem_iff p t part pres S C hKeep hAux
        (fun i => (hExtra i).le) hC A hS select (fun _ => 0) _ _ v
      · intro a j
        exact Fin.elim0 j
      · intro y
        refine ⟨0, ?_⟩
        funext i
        have := i.isLt
        omega
  have hDegree (v : Forms (BundleParameterField 4 N e s σ) 4 t) :
      v.val ∈ maximalPfaffianIdeal _ (b+1) (sectionMatrix B A) ↔
        v.val ∈ degreeIdeal _ 4 D F :=
    (mem_degreeIdeal_kernelSection_iff N t e s B A hB hSkew hA
      (fun i => (heN i).trans (by omega)) hsθ hsum hSurjRows v).trans (hPrescribed v).symm
  have hWidth (i j : Fin b) : t + s i < 2*N + s j := by
    have hij := hwidth i j
    have hi := hsN i
    have hj := hsN j
    omega
  have hBoundary := kernelChart_prescribedBoundary p t hwindow (by omega)
    e s (fun i => (he i).2) hsN hWidth hsum B A hB hSkew hA ret toPrescribed
    hAux' F hDeg hForms hExtra' hF hSection
  have hNormalized := CrossBlock.embeddedUniversalCross_hasShifts
    (fun x : BundleMapCoefficients 4 N e s => (Sum.inr (Sum.inl x) : BundleParameters 4 N e s σ))
    (bundleCoefficientMap 4 N e s σ)
  have hSections := universalBundleMap_surjective N N e s σ (by omega)
    heMonotone heN hsN hspread (fun j => (hs j).1) hsum
  exact generic_vanish_of_kernelChartDeformation p t hp
    (by rcases hwindow with h | h <;> omega)
    part pres e s D (fun i => (he i).2) hsN hAux hKeep (fun i => (hExtra i).le) hsum
    B A C hB hSkew hA hC hNormalized hSections hsθ hSection hField hF hDegree hBoundary

/-- The degree test applies the construction only when the quotient is
nonzero, forcing the vanishing alternative for first Koszul homology. -/
theorem middleDegree_homology_zero {s t h : ℕ} (D : Fin (4+(s+2)) → ℕ)
    (ctx : NonlinearDegreeTest D t) (hcase : RankThreeMiddleCase (4+(s+2)) t (degreeAt D))
    (hh : h ≤ 4+(s+2))
    (hlo : ∀ i < h, degreeAt D i ≤ pfaffianHalf t)
    (hhi : ∀ i < 4+(s+2), h ≤ i → pfaffianHalf t < degreeAt D i)
    (layout : FrobergFourMixed.RankThree.Shifts (degreeAt D) h t)
    (hnz : genericHilbertFunction 4 D t ≠ 0) :
    genericFirstKoszulHomology 4 D t = 0 := by
  have ht : 3 ≤ t := by
    have := ctx.active 0
    have := ctx.minimum 0
    omega
  exact (middleDegree_vanish D (by omega) hh ht
    (fun i hi => by simpa only [degreeAt, dite_eq_left hi] using ctx.minimum ⟨i, hi⟩)
    (fun {_ _} hij hj => degreeAt_mono ctx.sorted hij hj)
    hlo hhi hcase.first_six layout).resolve_left hnz

end FrobergFour.Mixed.RankThree

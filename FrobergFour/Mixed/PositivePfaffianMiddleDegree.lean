module

public import FrobergFour.Mixed.PfaffianLayoutBalance
public import FrobergFour.Mixed.PfaffianMiddleDegree

/-! The retained Pfaffians and the extra columns give the specialization in B.4. -/

@[expose] public section

noncomputable section

namespace FrobergFourMixed

open FrobergFour.Mixed MvPolynomial Matrix
open FrobergFour.Pfaffian FrobergFour.PfaffianResolution

variable {K : Type*} [Field K] [CharZero K] {r t k : ℕ} {d : ℕ → ℕ}

theorem PositivePfaffianCase.generic_vanish_of_section_and_projection
    (h : PositivePfaffianCase r t k d)
    (B : Matrix (OddIndex (positiveCaseOrder t k d)) (OddIndex (positiveCaseOrder t k d)) (Poly K 4))
    (P : Matrix (OddIndex (positiveCaseOrder t k d)) (Fin (r - k)) (Poly K 4))
    (hB : ∀ i j, B i j = - B j i)
    (hPf : ∀ i, (signedMaximalPfaffians (Poly K 4) (positiveCaseOrder t k d) B i).IsHomogeneous
      (h.generatorDegree i))
    (hM : MatrixHasShifts B h.generatorDegree (fun i => 2 * pfaffianHalf t + 1 - h.generatorDegree i))
    (hP : MatrixHasShifts P h.generatorDegree (positiveCaseExtraDegree r k d))
    (hSection : ∃ u : ℕ, 0 < u ∧ hilbertFunction K 3
      (maximalPfaffianIdeal (Poly K 3) (positiveCaseOrder t k d) (B.map (coordinateSection 3))) u = 0)
    (hField : IsField (Poly K 3 ⧸ (maximalPfaffianIdeal (Poly K 4) (positiveCaseOrder t k d) B).map
      (coordinateAtOne 3).toRingHom))
    (hSpan : ((shiftedProjection h.generatorDegree t h.omittedRows).comp
      (shiftedMatrixMap B h.generatorDegree (fun i => 2 * pfaffianHalf t + 1 - h.generatorDegree i) t)).range ⊔
      ((shiftedProjection h.generatorDegree t h.omittedRows).comp
        (shiftedMatrixMap P h.generatorDegree (positiveCaseExtraDegree r k d) t)).range = ⊤) :
    genericHilbertFunction 4 (fun i : Fin r => d i.val) t = 0 ∨
      genericFirstKoszulHomology 4 (fun i : Fin r => d i.val) t = 0 := by
  classical
  let p := pfaffianHalf t
  let θ := 2 * p + 1
  let order := positiveCaseOrder t k d
  let T := h.omittedRowsᶜ
  let w := h.generatorDegree
  let Q := maximalPfaffianIdeal (Poly K 4) order B
  let g := pfaffianForms B w hPf
  let a := pfaffianCombination g P hP
  let f (i : Fin r) : Forms K 4 (d i.val) :=
    if hi : i.val < k then
      ⟨(g (h.retainedIndex ⟨i.val, hi⟩)).val, by
        simpa only [w, h.generatorDegree_retained] using (g (h.retainedIndex ⟨i.val, hi⟩)).property⟩
    else
      let j : Fin (r - k) := ⟨i.val - k, by have := i.isLt; omega⟩
      ⟨(a j).val, by
        simpa only [positiveCaseExtraDegree, j, Nat.add_sub_of_le (Nat.le_of_not_gt hi)] using
          (a j).property⟩
  have hRet (i : Fin k) : h.retainedIndex i ∈ T := by
    rintro ⟨j, hj⟩
    have he := congrArg h.vertexEquiv hj
    rw [h.vertex_omitted, h.vertex_retained] at he
    cases he
  let e : Fin k ≃ T := Equiv.ofBijective (fun i => ⟨h.retainedIndex i, hRet i⟩) ⟨
    fun i j hij => Sum.inl_injective (h.vertexEquiv.symm.injective (congrArg Subtype.val hij)), by
      intro i
      cases hi : h.vertexEquiv i.val with
      | inl j => exact ⟨j, Subtype.ext (h.vertexEquiv.symm_apply_eq.mpr hi.symm)⟩
      | inr j => exact (i.property ⟨j, h.vertexEquiv.symm_apply_eq.mpr hi.symm⟩).elim⟩
  let emb : T ↪ Fin r := (e.symm.toEmbedding).trans (Fin.castLEEmb h.split_le)
  have hValRet (j : Fin k) : (f (Fin.castLE h.split_le j)).val = (g (h.retainedIndex j)).val := by
    simp [f, j.isLt]
  have hValExtra (j : Fin (r - k)) :
      (f ⟨k + j.val, by have := j.isLt; have := h.split_le; omega⟩).val = (a j).val := by
    simp only [f, dite_eq_right (show ¬ k + j.val < k by omega)]
    exact congrArg (fun i => (a i).val) (Fin.ext (by change k + j.val - k = j.val; omega))
  have hIndex (i : T) : h.retainedIndex (e.symm i) = i.val :=
    congrArg Subtype.val (e.apply_symm_apply i)
  have hDeg (i : T) : d (emb i).val = w i.val := by
    change d (e.symm i).val = h.generatorDegree i.val
    rw [← hIndex i, h.generatorDegree_retained]
  have hForms (i : T) : (f (emb i)).val = (g i.val).val := by
    rw [show emb i = Fin.castLE h.split_le (e.symm i) from rfl, hValRet, hIndex]
  have hI : degreeIdeal K 4 (fun i : Fin r => d i.val) f =
      Ideal.span (Set.range (fun i : T => (g i.val).val) ∪ Set.range (fun j => (a j).val)) := by
    unfold degreeIdeal
    congr 1
    ext z
    constructor
    · rintro ⟨i, rfl⟩
      by_cases hi : i.val < k
      · exact Or.inl ⟨e ⟨i.val, hi⟩, (hValRet ⟨i.val, hi⟩).symm⟩
      · exact Or.inr ⟨⟨i.val - k, by have := i.isLt; omega⟩, by simp [f, hi]⟩
    · rintro (⟨i, rfl⟩ | ⟨j, rfl⟩)
      · exact ⟨emb i, hForms i⟩
      · exact ⟨⟨k + j.val, by have := j.isLt; have := h.split_le; omega⟩, hValExtra j⟩
  have hF (i : Fin r) : (f i).val ∈ Q := by
    by_cases hi : i.val < k
    · exact Ideal.subset_span ⟨h.retainedIndex ⟨i.val, hi⟩, (hValRet ⟨i.val, hi⟩).symm⟩
    · let j : Fin (r - k) := ⟨i.val - k, by have := i.isLt; omega⟩
      have hj : (⟨k + j.val, by have := j.isLt; have := h.split_le; omega⟩ : Fin r) = i :=
        Fin.ext (Nat.add_sub_of_le (Nat.le_of_not_gt hi))
      rw [← hj, hValExtra]
      change (∑ i, (g i).val * P i j) ∈ Q
      apply Submodule.sum_mem
      intro j _
      exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨j, rfl⟩)
  obtain ⟨u, hu, hz⟩ := hSection
  obtain ⟨v, hv, hreg, _⟩ := exists_regularTriples_pfaffian_of_coordinateSection_hilbert_zero
    hu B hB w hPf hz
  have hTheta (i : OddIndex order) : w i ≤ θ := by
    have hi : w i ≤ p := h.generatorDegree_le i
    dsimp only [θ]
    omega
  have hDegree (z : Forms K 4 t) : z.val ∈ Q ↔ z.val ∈ degreeIdeal K 4 (fun i : Fin r => d i.val) f := by
    rw [hI]
    exact weightedPfaffian_degree_eq_of_augmented_span B hB w θ t hTheta hPf hM
      hreg (hv 0) (hv 1) (hv 2) h.omittedRows _ P hP hSpan z
  have hd : k ≤ positiveCaseDeficit t k d := by
    calc
      k = ∑ i : Fin k, (1 : ℕ) := by simp
      _ ≤ positiveCaseDeficit t k d := by
        apply Finset.sum_le_sum
        intro i _
        have := h.small i.val i.isLt
        omega
  have hp : 2 ≤ p := by
    have hc := h.cast_omitted
    have hh := h.omitted_half_ge
    have hK := hd.trans h.deficit_le_nat
    dsimp only [p]
    omega
  have hOrder : 0 < order := by
    have := h.order_eq
    have := h.omitted_half_ge
    dsimp only [order]
    omega
  obtain ⟨ht, hOmit, hRel, hExtra⟩ := h.deformation_bounds
  change θ - 3 ≤ t at ht
  have hOmitDegree (i : OddIndex order) (hi : i ∉ T) : w i = p := by
    have hi' : i ∈ h.omittedRows := by simpa only [T, Set.mem_compl_iff, not_not] using hi
    obtain ⟨j, rfl⟩ := hi'
    exact h.generatorDegree_omitted j
  apply generic_vanish_of_pfaffian_middleDegree_of_section order θ t B hB w hPf hM
    hOrder (by dsimp only [θ]; omega) hTheta h.degree_balance T emb f hDeg hForms hF
    _ _ _ (by dsimp only [θ] at ht ⊢; omega) hDegree ⟨u, hu, hz⟩ hField
  · intro i hi j hj
    rw [hOmitDegree j hj]
    apply hExtra i.val i.isLt
    apply Nat.le_of_not_gt
    intro hik
    exact hi ⟨e ⟨i.val, hik⟩, by simp [emb]⟩
  · intro i hi j
    rw [hOmitDegree i hi]
    exact hRel j
  · intro i hi j hj
    rw [hOmitDegree i hi, hOmitDegree j hj]
    simpa only [θ, p, two_mul] using hOmit

end FrobergFourMixed

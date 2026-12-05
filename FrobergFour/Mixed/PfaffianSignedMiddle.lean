module

public import FrobergFour.Mixed.PfaffianSignedFamily
public import FrobergFour.Mixed.PfaffianReindex
public import FrobergFour.Mixed.PfaffianMiddleDegree
public import FrobergFour.Mixed.CutoffBranches

/-! Apply the middle-degree deformation theorem to the signed Pfaffian layout. -/

@[expose] public section
noncomputable section

namespace FrobergFourMixed.SignedPfaffianLayout

open MvPolynomial
open FrobergFour.Pfaffian FrobergFour.PfaffianHomotopy FrobergFour.PfaffianResolution
open FrobergFourMixed.PfaffianHomogeneity

variable {r n : ℕ} {d : ℕ → ℕ} (L : SignedPfaffianLayout r n d)

def keptEmbedding : (L.omittedSetᶜ : Set (OddIndex L.Order)) ↪ Fin r where
  toFun i := L.retainedIndex (L.retainedEquiv.symm i)
  inj' := by
    intro i j h
    exact L.retainedEquiv.symm.injective (Subtype.ext (congrArg Fin.val h))

private theorem mem_retained_of_mem_range_keptEmbedding {i : Fin r} :
    i ∈ Set.range L.keptEmbedding ↔ i.val ∈ L.retained := by
  constructor
  · rintro ⟨j,rfl⟩
    exact (L.retainedEquiv.symm j).property
  · intro hi
    refine ⟨L.retainedEquiv ⟨i.val,hi⟩, ?_⟩
    change L.retainedIndex (L.retainedEquiv.symm (L.retainedEquiv ⟨i.val,hi⟩)) = i
    rw [Equiv.symm_apply_apply]
    exact Fin.ext rfl

private theorem minOmittedDegree_le_degrees {j : OddIndex L.Order}
    (hj : j ∈ L.omittedSet) : L.minOmittedDegree ≤ L.degrees j := by
  obtain ⟨i,hi⟩ := hj
  change L.minOmittedDegree ≤ L.generatorDegree (L.indexEquiv j)
  rw [hi]
  exact L.minOmittedDegree_le i

theorem degree_balance :
    (∑ i : OddIndex L.Order, (((2 * n : ℕ) : ℤ) - 2 * (L.degrees i : ℤ))) =
      ((2 * n : ℕ) : ℤ) := by
  have h := Fintype.sum_equiv L.indexEquiv (fun i => L.weight (L.indexEquiv i)) L.weight
    (fun _ => rfl)
  have hsum : (∑ i : OddIndex L.Order, L.weight (L.indexEquiv i)) = n := h.trans L.sum_weights
  have he (i : OddIndex L.Order) :
      ((2*n : ℕ) : ℤ) - 2 * (L.degrees i : ℤ) = 2 * L.weight (L.indexEquiv i) := by
    have hw : (n : ℤ) - L.weight (L.indexEquiv i) = L.degrees i :=
      L.weight_eq_shift (L.indexEquiv i)
    push_cast
    omega
  rw [Finset.sum_congr rfl (fun i _ => he i), ← Finset.mul_sum, hsum]
  norm_num

section

variable {K : Type*} [Field K] [CharZero K]

/-- The signed construction supplies the two alternatives of the geometric
test from its affine field and finite reduced section. -/
theorem generic_vanish_middleDegree_of_section {t : ℕ} (hn : n = pfaffianHalf t + 1)
    (A : Matrix L.Retained L.Retained (Poly K 4))
    (C : Matrix L.Omitted L.Retained (Poly K 4))
    (hskew : ∀ i j, A i j = -A j i)
    (hA : ∀ i j, (A i j).IsHomogeneous (L.retainedEntryDegree i j))
    (hC : ∀ j i, (C j i).IsHomogeneous (L.crossEntryDegree j i))
    (hCross : Function.Surjective (shiftedMatrixMap C L.omittedDegree
      (fun i => 2*n - d i.val) t))
    (hSection : ∃ u : ℕ, 0 < u ∧ hilbertFunction K 3
      (maximalPfaffianIdeal (Poly K 3) L.Order ((L.matrix A C).map (coordinateSection 3))) u = 0)
    (hField : IsField (Poly K 3 ⧸
      (maximalPfaffianIdeal (Poly K 4) L.Order (L.matrix A C)).map (coordinateAtOne 3).toRingHom)) :
    genericHilbertFunction 4 (fun i : Fin r => d i.val) t = 0 ∨
      genericFirstKoszulHomology 4 (fun i : Fin r => d i.val) t = 0 := by
  let B := L.matrix A C
  let f := L.specialize A C hskew hA hC
  let T : Set (OddIndex L.Order) := L.omittedSetᶜ
  let emb : T ↪ Fin r := L.keptEmbedding
  have hBounds := L.deformation_bounds hn
  have hFour : 4 ≤ 2*n := by
    have hmin := L.minOmittedDegree_le_target hBounds.1
    have ht := (pfaffianHalf_bounds t).1
    unfold minOmittedDegree at hmin
    omega
  have hst : 2*n-4 < t := by have := hBounds.1; omega
  have hDeg (i : T) : d (emb i).val = L.degrees i.val := by
    have h := L.degrees_retainedEquiv (L.retainedEquiv.symm i)
    rw [L.retainedEquiv.apply_symm_apply] at h
    exact h.symm
  have hForms (i : T) :
      (f (emb i)).val = signedMaximalPfaffians (Poly K 4) L.Order B i.val := by
    have h := L.specialize_retainedCase A C hskew hA hC (L.retainedEquiv.symm i)
    rw [L.retainedEquiv.apply_symm_apply] at h
    exact h
  have hf (i : Fin r) : (f i).val ∈ maximalPfaffianIdeal (Poly K 4) L.Order B := by
    by_cases hi : i.val ∈ L.retained
    · obtain ⟨j,hj⟩ := L.mem_retained_of_mem_range_keptEmbedding.mpr hi
      change emb j = i at hj
      rw [← hj, hForms]
      exact Ideal.subset_span ⟨j.val,rfl⟩
    · change (L.specialize A C hskew hA hC i).val ∈ _
      rw [L.specialize_extraCase A C hskew hA hC i hi]
      exact Ideal.zero_mem _
  have hExtra (i : Fin r) (hi : i ∉ Set.range emb) (j : OddIndex L.Order) (hj : j ∉ T) :
      t - d i.val < L.degrees j := by
    have hi' : i.val ∉ L.retained := fun h => hi
      (L.mem_retained_of_mem_range_keptEmbedding.mpr h)
    exact (hBounds.2.2.2 i hi').trans_le
      (L.minOmittedDegree_le_degrees (by simpa [T] using hj))
  have hRelation (i : OddIndex L.Order) (hi : i ∉ T) (j : OddIndex L.Order) :
      t < L.degrees i + (2*n - L.degrees j) := by
    have h := L.minOmittedDegree_le_degrees (by simpa [T] using hi)
    exact (hBounds.2.2.1 j).trans_le (Nat.add_le_add_right h _)
  have hOmit (i : OddIndex L.Order) (hi : i ∉ T) (j : OddIndex L.Order) (hj : j ∉ T) :
      2*n-4 < L.degrees i + L.degrees j := by
    have hi' := L.minOmittedDegree_le_degrees (by simpa [T] using hi)
    have hj' := L.minOmittedDegree_le_degrees (by simpa [T] using hj)
    have h := hBounds.2.1
    omega
  obtain ⟨u, hu, hz⟩ := hSection
  obtain ⟨v, hv, hReg, _⟩ := exists_regularTriples_pfaffian_of_coordinateSection_hilbert_zero
    hu B (L.matrix_skew A C hskew) L.degrees
    (L.maximalPfaffians_homogeneous A C hskew hA hC) hz
  have hDegree (p : Forms K 4 t) :
      p.val ∈ maximalPfaffianIdeal (Poly K 4) L.Order B ↔
        p.val ∈ degreeIdeal K 4 (fun i : Fin r => d i.val) f := by
    change _ ↔ p.val ∈ degreeIdeal K 4 _ (L.specialize A C hskew hA hC)
    rw [L.degreeIdeal_specialize]
    exact L.degree_mem_iff_retained_of_projected_surjective A C hskew hA hC
      hReg (hv 0) (hv 1) (hv 2) t hCross p
  exact FrobergFour.Mixed.generic_vanish_of_pfaffian_middleDegree_of_section
    L.Order (2*n) t B (L.matrix_skew A C hskew) L.degrees
    (L.maximalPfaffians_homogeneous A C hskew hA hC) (L.matrix_hasShifts A C hA hC)
    (by exact Nat.succ_pos _) hFour L.degrees_le L.degree_balance T emb f hDeg hForms hf hExtra hRelation hOmit hst
    hDegree ⟨u,hu,hz⟩ hField

theorem degrees_pos (hd : ∀ i : Fin r, 0 < d i.val) (hn : 0 < n)
    (i : OddIndex L.Order) : 0 < L.degrees i := by
  unfold degrees
  cases hi : L.indexEquiv i with
  | inl j => exact hd (L.retainedIndex j)
  | inr j =>
    change 0 < n + L.omittedWeight j
    omega

/-- The homogeneous weights are preserved in the vertex ordering used to
construct the signed affine chart. -/
theorem valuePfaffians_homogeneous (c : WeightedCoefficientIndex 4 L.valueDegree → K)
    (i : OddIndex L.Order) :
    (signedMaximalPfaffians (Poly K 4) L.Order
      (signedMatrix L.omittedCount (L.valueEntries c)) i).IsHomogeneous
        (L.degrees (L.valueOrderEquiv.symm i)) := by
  let w (j : OddIndex L.Order) := L.weight (L.indexEquiv (L.valueOrderEquiv.symm j))
  apply signedLayout_maximalPfaffian (n : ℤ) w (fun j => L.degrees (L.valueOrderEquiv.symm j))
  · exact (Fintype.sum_equiv (L.valueOrderEquiv.symm.trans L.indexEquiv) w L.weight
      (fun _ => rfl)).trans L.sum_weights
  · intro j
    exact L.weight_eq_shift (L.indexEquiv (L.valueOrderEquiv.symm j))
  · intro a b
    exact congrArg (fun M => M b a) (signedMatrix_skew L.omittedCount (L.valueEntries c))
  · intro a b
    have h := L.matrix_weightedDegree (L.valueAlternating c) (L.valueCross c)
      (L.valueAlternating_isHomogeneous c) (L.valueCross_isHomogeneous c)
      (L.valueOrderEquiv.symm a) (L.valueOrderEquiv.symm b)
    rw [← L.signedMatrix_submatrix_eq c] at h
    simpa only [Matrix.submatrix_apply, Equiv.apply_symm_apply] using h

theorem valuePfaffianIdeal_eq (c : WeightedCoefficientIndex 4 L.valueDegree → K) :
    maximalPfaffianIdeal (Poly K 4) L.Order (L.matrix (L.valueAlternating c) (L.valueCross c)) =
      maximalPfaffianIdeal (Poly K 4) L.Order (signedMatrix L.omittedCount (L.valueEntries c)) := by
  rw [← L.signedMatrix_submatrix_eq c]
  apply maximalPfaffianIdeal_submatrix_equiv
  intro i j
  exact congrArg (fun M => M j i) (signedMatrix_skew L.omittedCount (L.valueEntries c))

theorem valueSectionPfaffianIdeal_eq (c : WeightedCoefficientIndex 4 L.valueDegree → K) :
    maximalPfaffianIdeal (Poly K 3) L.Order
        ((L.matrix (L.valueAlternating c) (L.valueCross c)).map (coordinateSection 3)) =
      maximalPfaffianIdeal (Poly K 3) L.Order
        ((signedMatrix L.omittedCount (L.valueEntries c)).map (coordinateSection 3)) := by
  rw [← L.signedMatrix_submatrix_eq c]
  have he :
      ((signedMatrix L.omittedCount (L.valueEntries c)).submatrix
        L.valueOrderEquiv L.valueOrderEquiv).map (coordinateSection 3) =
      ((signedMatrix L.omittedCount (L.valueEntries c)).map (coordinateSection 3)).submatrix
        L.valueOrderEquiv L.valueOrderEquiv := rfl
  rw [he]
  apply maximalPfaffianIdeal_submatrix_equiv
  intro i j
  change coordinateSection 3 (signedMatrix L.omittedCount (L.valueEntries c) i j) =
    -coordinateSection 3 (signedMatrix L.omittedCount (L.valueEntries c) j i)
  rw [← map_neg]
  exact congrArg (coordinateSection 3) (congrArg (fun M => M j i)
    (signedMatrix_skew L.omittedCount (L.valueEntries c)))

end

end FrobergFourMixed.SignedPfaffianLayout

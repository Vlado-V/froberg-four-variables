module

public import FrobergFour.Mixed.PfaffianCoefficientFamily
public import FrobergFour.Mixed.PfaffianPositiveConstruction

/-! The six-column witness specializes the independent parameters of the
full positive Pfaffian matrix and its added columns. -/

@[expose] public section

noncomputable section

namespace FrobergFourMixed

open Matrix MvPolynomial FrobergFour.Incidence.GenericRank

variable {r t k : ℕ} {d : ℕ → ℕ} (h : PositivePfaffianCase r t k d)

/-- Degrees of the independent upper entries of the full alternating matrix. -/
def PositivePfaffianCase.entryDegrees (i : Upper (2 * positiveCaseOrder t k d + 1)) : ℕ :=
  2 * pfaffianHalf t + 1 - h.generatorDegree i.val.1 - h.generatorDegree i.val.2

/-- Each added column is supported on omitted rows. -/
def PositivePfaffianCase.extraEntryDegrees (i : h.omittedRows) (j : Fin (r - k)) : ℕ :=
  positiveCaseExtraDegree r k d j - h.generatorDegree i.val

theorem PositivePfaffianCase.generatorDegree_le_relationShift
    (i j : OddIndex (positiveCaseOrder t k d)) :
    h.generatorDegree i ≤ 2 * pfaffianHalf t + 1 - h.generatorDegree j := by
  have hi := h.generatorDegree_le i
  have hj := h.generatorDegree_le j
  omega

theorem PositivePfaffianCase.omittedDegree_le_extraDegree
    (i : h.omittedRows) (j : Fin (r - k)) :
    h.generatorDegree i.val ≤ positiveCaseExtraDegree r k d j := by
  obtain ⟨u, hu⟩ := h.omittedEquiv.surjective i
  rw [← hu, h.omittedEquiv_val, h.generatorDegree_omitted]
  exact (h.large (k + j.val) (by have := j.isLt; omega) (by omega)).le

private theorem alternatingFromUpper_upper {K : Type*} [Field K] [CharZero K] {m : ℕ}
    (B : Matrix (Fin m) (Fin m) (Poly K 4)) (hB : ∀ i j, B i j = - B j i) :
    alternatingFromUpper m (fun i => B i.val.1 i.val.2) = B := by
  apply Matrix.ext
  intro i j
  rcases lt_trichotomy i j with hij | rfl | hji
  · simp [alternatingFromUpper, hij]
  · simp only [alternatingFromUpper, lt_irrefl, dite_false]
    have ht : (2 : Poly K 4) * B i i = 0 := by linear_combination hB i i
    exact ((mul_eq_zero.mp ht).resolve_left (by norm_num)).symm
  · simpa [alternatingFromUpper, hji, not_lt_of_gt hji] using (hB i j).symm

/-- There is an assignment to all independent parameters of the full
matrix and to all parameters of the added columns that is surjective in the
projected test degree. -/
theorem PositivePfaffianCase.exists_shiftedAugmentationWitness
    {K : Type*} [Field K] [CharZero K] (hr : 6 ≤ r) :
    ∃ (u : ∀ i, Forms K 4 (h.entryDegrees i))
      (p : ∀ (i : h.omittedRows) (j : Fin (r - k)), Forms K 4 (h.extraEntryDegrees i j)),
      Function.Surjective (shiftedMatrixMap (Matrix.fromCols
        ((alternatingFromUpper _ (fun i => (u i).val)).submatrix Subtype.val id)
        (fun i j => (p i j).val)) (fun i : h.omittedRows => h.generatorDegree i.val)
        (Sum.elim (fun i => 2 * pfaffianHalf t + 1 - h.generatorDegree i)
          (positiveCaseExtraDegree r k d)) t) := by
  obtain ⟨A, C, hSkew, hA, hC, hspan⟩ := h.exists_positiveProjection (K := K) hr
  let B := h.relation A C
  let P := h.extraColumns C
  have hShift := h.relation_hasShifts A C hA hC
  have hExtra := h.extraColumns_hasShifts C hC
  let u (i : Upper (2 * positiveCaseOrder t k d + 1)) : Forms K 4 (h.entryDegrees i) :=
    ⟨B i.val.1 i.val.2, by
      have hm := hShift i.val.1 i.val.2
      rwa [Multipliers, ite_eq_left (h.generatorDegree_le_relationShift i.val.1 i.val.2),
        show 2 * pfaffianHalf t + 1 - h.generatorDegree i.val.2 - h.generatorDegree i.val.1 =
          h.entryDegrees i by unfold PositivePfaffianCase.entryDegrees; omega] at hm⟩
  let p (i : h.omittedRows) (j : Fin (r - k)) : Forms K 4 (h.extraEntryDegrees i j) :=
    ⟨P i.val j, by
      have hm := hExtra i.val j
      rwa [Multipliers, ite_eq_left (h.omittedDegree_le_extraDegree i j)] at hm⟩
  refine ⟨u, p, ?_⟩
  have hB : alternatingFromUpper _ (fun i => (u i).val) = B :=
    alternatingFromUpper_upper B (h.relation_skew A C hSkew)
  rw [hB]
  change Function.Surjective (shiftedMatrixMap (Matrix.fromCols
    (B.submatrix (Subtype.val : h.omittedRows → _) id)
    (P.submatrix (Subtype.val : h.omittedRows → _) id)) (fun i : h.omittedRows => h.generatorDegree i.val)
    (Sum.elim (fun i => 2 * pfaffianHalf t + 1 - h.generatorDegree i) (positiveCaseExtraDegree r k d)) t)
  have hShift' : MatrixHasShifts (B.submatrix (Subtype.val : h.omittedRows → _) id)
      (fun i => h.generatorDegree i.val) (fun i => 2 * pfaffianHalf t + 1 - h.generatorDegree i) :=
    fun i j => hShift i.val j
  have hExtra' : MatrixHasShifts (P.submatrix (Subtype.val : h.omittedRows → _) id)
      (fun i => h.generatorDegree i.val) (positiveCaseExtraDegree r k d) := fun i j => hExtra i.val j
  rw [← LinearMap.range_eq_top, shiftedMatrixMap_fromCols_range hShift' hExtra']
  rw [shiftedProjection_comp_shiftedMatrixMap hShift, shiftedProjection_comp_shiftedMatrixMap hExtra] at hspan
  exact hspan

open PfaffianCoefficientFamily

abbrev PositivePfaffianCase.coefficientParameters :=
  Parameter 4 h.entryDegrees h.extraEntryDegrees

variable {K F : Type*} [Field K] [Field F]

/-- The independent relation entries range over every homogeneous form of
their prescribed degrees. -/
def PositivePfaffianCase.fullGenericRelation
    (φ : MvPolynomial h.coefficientParameters K →+* F) :=
  (rawFull K 4 h.entryDegrees h.extraEntryDegrees).map (MvPolynomial.map φ)

/-- The independently generic added columns, indexed on the omitted rows. -/
def PositivePfaffianCase.projectedGenericExtra
    (φ : MvPolynomial h.coefficientParameters K →+* F) :=
  (rawExtra K 4 h.entryDegrees h.extraEntryDegrees).map (MvPolynomial.map φ)

/-- The matrix used in the rank argument is also exactly the independent
weighted family used by the geometric point-chart argument. -/
theorem PositivePfaffianCase.fullGenericRelation_eq_weightedEntry
    (φ : MvPolynomial h.coefficientParameters K →+* F) :
    h.fullGenericRelation φ = alternatingFromUpper _
      (weightedEntry h.entryDegrees (φ ∘ X ∘ Sum.inl)) := by
  rw [PositivePfaffianCase.fullGenericRelation, rawFull_map]
  congr 1
  funext i
  simp only [rawEntry, weightedEntry, map_sum, map_monomial, Function.comp_apply]

theorem PositivePfaffianCase.fullGenericRelation_hasShifts
    (φ : MvPolynomial h.coefficientParameters K →+* F) :
    MatrixHasShifts (h.fullGenericRelation φ) h.generatorDegree
      (fun i => 2 * pfaffianHalf t + 1 - h.generatorDegree i) := by
  rw [PositivePfaffianCase.fullGenericRelation_eq_weightedEntry]
  apply full_hasShifts h.generatorDegree (2 * pfaffianHalf t + 1)
    (fun i j _ => by have := h.generatorDegree_le i; have := h.generatorDegree_le j; omega)
    h.entryDegrees (fun _ => rfl)
    (fun i => (⟨_, weightedEntry_isHomogeneous h.entryDegrees (φ ∘ X ∘ Sum.inl) i⟩ : Forms F 4 _))

theorem PositivePfaffianCase.projectedGenericExtra_hasShifts
    (φ : MvPolynomial h.coefficientParameters K →+* F) :
    MatrixHasShifts (h.projectedGenericExtra φ) (fun i : h.omittedRows => h.generatorDegree i.val)
      (positiveCaseExtraDegree r k d) :=
  rawExtra_hasShifts h.entryDegrees _ _ h.omittedDegree_le_extraDegree φ

/-- For the independent family, the two projected column blocks jointly
span every omitted-row tuple in the test degree. -/
theorem PositivePfaffianCase.projectedGenericAugmentation_surjective [CharZero K]
    (hr : 6 ≤ r) (φ : MvPolynomial h.coefficientParameters K →+* F) (hφ : Function.Injective φ) :
    Function.Surjective (shiftedMatrixMap
      (Matrix.fromCols ((h.fullGenericRelation φ).submatrix Subtype.val id) (h.projectedGenericExtra φ))
      (fun i : h.omittedRows => h.generatorDegree i.val)
      (Sum.elim (fun i => 2 * pfaffianHalf t + 1 - h.generatorDegree i)
        (positiveCaseExtraDegree r k d)) t) := by
  classical
  let : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  obtain ⟨u, p, hs⟩ := h.exists_shiftedAugmentationWitness (K := K) hr
  have ha (i j : OddIndex (positiveCaseOrder t k d)) (_ : i < j) :
      h.generatorDegree i + h.generatorDegree j ≤ 2 * pfaffianHalf t + 1 := by
    have hi := h.generatorDegree_le i
    have hj := h.generatorDegree_le j
    omega
  exact projectedFull_surjective (Subtype.val : h.omittedRows → _) h.generatorDegree
    (2 * pfaffianHalf t + 1) (positiveCaseExtraDegree r k d) t ha
    h.omittedDegree_le_extraDegree (RingHom.id K) u p φ hφ hs

/-- In the full row index set the added columns have zero entries on every
retained row. -/
def PositivePfaffianCase.fullGenericExtra
    (φ : MvPolynomial h.coefficientParameters K →+* F) :
    Matrix (OddIndex (positiveCaseOrder t k d)) (Fin (r - k)) (Poly F 4) := by
  classical
  exact fun i j => if hi : i ∈ h.omittedRows then h.projectedGenericExtra φ ⟨i, hi⟩ j else 0

@[simp] theorem PositivePfaffianCase.fullGenericExtra_apply_omitted
    (φ : MvPolynomial h.coefficientParameters K →+* F) (i : h.omittedRows) (j : Fin (r - k)) :
    h.fullGenericExtra φ i.val j = h.projectedGenericExtra φ i j := by
  classical
  simp [PositivePfaffianCase.fullGenericExtra, i.property]

theorem PositivePfaffianCase.fullGenericExtra_hasShifts
    (φ : MvPolynomial h.coefficientParameters K →+* F) :
    MatrixHasShifts (h.fullGenericExtra φ) h.generatorDegree (positiveCaseExtraDegree r k d) := by
  classical
  intro i j
  by_cases hi : i ∈ h.omittedRows
  · rw [h.fullGenericExtra_apply_omitted φ ⟨i, hi⟩ j]
    exact h.projectedGenericExtra_hasShifts φ ⟨i, hi⟩ j
  · simpa only [PositivePfaffianCase.fullGenericExtra, dite_eq_right hi] using
      (Multipliers F 4 (h.generatorDegree i) (positiveCaseExtraDegree r k d j)).zero_mem

theorem PositivePfaffianCase.projectedGeneric_span [CharZero K] [CharZero F]
    (hr : 6 ≤ r) (φ : MvPolynomial h.coefficientParameters K →+* F) (hφ : Function.Injective φ) :
    ((shiftedProjection h.generatorDegree t h.omittedRows).comp
      (shiftedMatrixMap (h.fullGenericRelation φ) h.generatorDegree
        (fun i => 2 * pfaffianHalf t + 1 - h.generatorDegree i) t)).range ⊔
    ((shiftedProjection h.generatorDegree t h.omittedRows).comp
      (shiftedMatrixMap (h.fullGenericExtra φ) h.generatorDegree (positiveCaseExtraDegree r k d) t)).range =
      ⊤ := by
  classical
  rw [shiftedProjection_comp_shiftedMatrixMap (h.fullGenericRelation_hasShifts φ),
    shiftedProjection_comp_shiftedMatrixMap (h.fullGenericExtra_hasShifts φ)]
  have hP : (h.fullGenericExtra φ).submatrix (Subtype.val : h.omittedRows → _) id =
      h.projectedGenericExtra φ := by
    apply Matrix.ext
    intro i j
    exact h.fullGenericExtra_apply_omitted φ i j
  rw [hP]
  have hM : MatrixHasShifts ((h.fullGenericRelation φ).submatrix (Subtype.val : h.omittedRows → _) id)
      (fun i => h.generatorDegree i.val) (fun i => 2 * pfaffianHalf t + 1 - h.generatorDegree i) :=
    fun i j => h.fullGenericRelation_hasShifts φ i.val j
  rw [← shiftedMatrixMap_fromCols_range hM (h.projectedGenericExtra_hasShifts φ)]
  exact LinearMap.range_eq_top.mpr (h.projectedGenericAugmentation_surjective hr φ hφ)

end FrobergFourMixed

module

public import FrobergFour.Mixed.PfaffianPositiveSpecialization
public import FrobergFour.Mixed.PfaffianWeightedAffine

/-! Split the independent coefficients of the positive Pfaffian family
so that its projected rank and affine point chart share one field. -/

@[expose] public section

noncomputable section

namespace FrobergFourMixed

open MvPolynomial Matrix PfaffianHomogeneity
open FrobergFour.Pfaffian FrobergFour.Incidence.GenericRank FrobergFour.PfaffianResolution

variable {r t k : ℕ} {d : ℕ → ℕ} (h : PositivePfaffianCase r t k d)

include h in
theorem PositivePfaffianCase.order_pos : 0 < positiveCaseOrder t k d := by
  have hh := h.omitted_half_ge
  have hEq := h.order_eq
  omega

theorem PositivePfaffianCase.generatorDegree_pos (hd : ∀ i < r, 0 < d i)
    (i : OddIndex (positiveCaseOrder t k d)) : 0 < h.generatorDegree i := by
  have h0 := h.small 0 h.split_nonzero
  have h1 := hd 0 (by have := h.split_nonzero; have := h.split_le; omega)
  unfold PositivePfaffianCase.generatorDegree positiveGeneratorDegree
  cases hi : h.vertexEquiv i with
  | inl j => exact hd j.val (j.isLt.trans_le h.split_le)
  | inr j => exact lt_of_lt_of_le h1 h0

theorem PositivePfaffianCase.maximalPfaffians_homogeneous_of_shifts
    {F : Type*} [Field F] [CharZero F]
    (B : Matrix (OddIndex (positiveCaseOrder t k d))
      (OddIndex (positiveCaseOrder t k d)) (Poly F 4))
    (hSkew : ∀ i j, B i j = - B j i)
    (hB : MatrixHasShifts B h.generatorDegree
      (fun i => 2 * pfaffianHalf t + 1 - h.generatorDegree i))
    (i : OddIndex (positiveCaseOrder t k d)) :
    (signedMaximalPfaffians (Poly F 4) (positiveCaseOrder t k d) B i).IsHomogeneous
      (h.generatorDegree i) := by
  apply positiveLayout_maximalPfaffian (pfaffianHalf t) (fun j : Fin k => d j.val)
    (fun j => h.small j.val j.isLt) h.vertexEquiv h.weight_total B hSkew
  intro i j
  have hDeg := hB i j
  rw [Multipliers, ite_eq_left (h.generatorDegree_le_relationShift i j)] at hDeg
  have hEq : 2 * pfaffianHalf t + 1 - h.generatorDegree j - h.generatorDegree i =
      positiveEntryDegree (pfaffianHalf t) (fun a : Fin k => d a.val)
        (h.vertexEquiv i) (h.vertexEquiv j) := by
    unfold PositivePfaffianCase.generatorDegree positiveEntryDegree
    omega
  rwa [← hEq]

abbrev PositivePfaffianCase.splitEmbedding :
    WeightedCoefficientIndex 4 h.entryDegrees ↪ h.coefficientParameters :=
  PfaffianCoefficientFamily.entryEmbedding h.entryDegrees h.extraEntryDegrees

abbrev PositivePfaffianCase.splitField : Type :=
  SplitPivotField ℚ h.entryDegrees h.splitEmbedding

abbrev PositivePfaffianCase.splitCoefficientMap :
    MvPolynomial h.coefficientParameters ℚ →+* h.splitField :=
  splitPivotCoefficientMap ℚ h.entryDegrees h.splitEmbedding

theorem PositivePfaffianCase.splitCoefficientMap_injective :
    Function.Injective h.splitCoefficientMap :=
  splitPivotCoefficientMap_injective ℚ h.entryDegrees h.splitEmbedding

theorem PositivePfaffianCase.fullGenericRelation_split :
    h.fullGenericRelation h.splitCoefficientMap =
      alternatingFromUpper (2 * positiveCaseOrder t k d + 1)
        (weightedEntry h.entryDegrees (splitPivotCoefficients ℚ h.entryDegrees h.splitEmbedding)) := by
  rw [h.fullGenericRelation_eq_weightedEntry]
  rfl

theorem PositivePfaffianCase.splitRelation_skew :
    ∀ i j, h.fullGenericRelation h.splitCoefficientMap i j =
      - h.fullGenericRelation h.splitCoefficientMap j i := by
  rw [h.fullGenericRelation_split]
  exact fun i j => congrArg (fun A => A j i) (alternatingFromUpper_transpose _ _)

end FrobergFourMixed

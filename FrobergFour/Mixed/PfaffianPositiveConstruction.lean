module

public import FrobergFour.Mixed.AugmentedBlock
public import FrobergFour.Mixed.PfaffianPositiveSpan

/-! Apply the six-column construction to the weights selected for
Proposition B.4. -/

@[expose] public section

noncomputable section

namespace FrobergFourMixed

open Matrix MvPolynomial
open scoped BigOperators

variable {K : Type*} [Field K] [CharZero K] {r t k : ℕ} {d : ℕ → ℕ}

theorem PositivePfaffianCase.exists_sixColumnSpan (h : PositivePfaffianCase r t k d)
    (hr : 6 ≤ r) :
    ∃ (A : PositiveCaseAlternatingBlock K t k d) (C : PositiveCaseColumnMatrix K t k d),
      (∀ i j, A i j = -A j i) ∧ (∀ i j, (A i j).IsHomogeneous 1) ∧
      (∀ i c, (C i c).IsHomogeneous (positiveCaseColumnWeight t k d c.val)) ∧
      h.SixColumnSpan A C := by
  let N := positiveOmittedCount t k d
  let l := N/2
  let δ := N%2
  let q := t-pfaffianHalf t
  let M := q+3-l
  let a (i : Fin 6) := positiveCaseColumnWeight t k d i.val
  have hpos (i : Fin 6) : 0 < a i := by
    have hi := (h.six_columns.1 i.val i.isLt).1
    rw [← h.cast_columnWeight (i.isLt.trans_le hr)] at hi
    exact_mod_cast hi
  have hN : 2*l+δ = N := by dsimp only [l,δ]; omega
  obtain ⟨hsize, _, hmax, hsum⟩ := h.six_columns_nat hr
  have hB := exists_weighted_six_column_augmentation K l δ M q h.omitted_half_ge
    (by dsimp only [δ]; omega) hsize a hpos hmax hsum
  rw [hN] at hB
  obtain ⟨A,C,hSkew,hA,hC,hSurj⟩ := hB
  refine ⟨A,C,hSkew,hA,hC,?_⟩
  have hShift : MatrixHasShifts (Matrix.fromCols A C) (fun _ => 0)
      (Sum.elim (fun _ => 1) a) := by
    intro i j
    cases j with
    | inl j =>
      change A i j ∈ Multipliers K 4 0 1
      rw [Multipliers, ite_eq_left (Nat.zero_le _), Nat.sub_zero]
      exact hA i j
    | inr j =>
      change C i j ∈ Multipliers K 4 0 (a j)
      rw [Multipliers, ite_eq_left (Nat.zero_le _), Nat.sub_zero]
      exact hC i j
  intro z
  let Z : ShiftedForms K 4 (fun _ : Fin N => 0) q := fun i =>
    ⟨(z i).val, by rw [Multipliers, ite_eq_left (Nat.zero_le _), Nat.sub_zero]; exact (z i).property⟩
  obtain ⟨x,hx⟩ := hSurj Z
  refine ⟨fun i => x (Sum.inl i), fun j => x (Sum.inr j), ?_⟩
  intro i
  have hval := congrFun (shiftedMatrixMap_val hShift q x) i
  have he := congrArg (fun (u : ShiftedForms K 4 (fun _ : Fin N => 0) q) => (u i).val) hx
  rw [hval] at he
  rw [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Fintype.sum_sum_type] at he
  exact he.symm

/-- The positive branch supplies a concrete homogeneous alternating layout
with a surjective augmented projection in the test degree. -/
theorem PositivePfaffianCase.exists_positiveProjection (h : PositivePfaffianCase r t k d)
    (hr : 6 ≤ r) :
    ∃ (A : PositiveCaseAlternatingBlock K t k d) (C : PositiveCaseColumnMatrix K t k d),
      (∀ i j, A i j = -A j i) ∧ (∀ i j, (A i j).IsHomogeneous 1) ∧
      (∀ i c, (C i c).IsHomogeneous (positiveCaseColumnWeight t k d c.val)) ∧
      ((shiftedProjection h.generatorDegree t h.omittedRows).comp
        (shiftedMatrixMap (h.relation A C) h.generatorDegree
          (fun i => 2*pfaffianHalf t+1-h.generatorDegree i) t)).range ⊔
      ((shiftedProjection h.generatorDegree t h.omittedRows).comp
        (shiftedMatrixMap (h.extraColumns C) h.generatorDegree (positiveCaseExtraDegree r k d) t)).range =
        ⊤ := by
  obtain ⟨A,C,hSkew,hA,hC,hSpan⟩ := h.exists_sixColumnSpan (K := K) hr
  exact ⟨A,C,hSkew,hA,hC,h.projected_span hr A C hA hC hSpan⟩

end FrobergFourMixed

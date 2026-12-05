module

public import FrobergFour.Mixed.PfaffianCaseLayouts

/-! A six-column spanning witness supplies the degreewise projected span
of the full positive Pfaffian layout. -/

@[expose] public section

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace FrobergFourMixed

open Matrix Finset MvPolynomial
open scoped BigOperators

variable {r t k : ℕ} {d : ℕ → ℕ} {K : Type*} [Field K]

private theorem multipliers_cancel_commonShift (p a v : ℕ) (ha : p ≤ a) (hv : p ≤ v) :
    Multipliers K 4 a v = Multipliers K 4 (a - p) (v - p) := by
  unfold Multipliers
  by_cases h : a ≤ v
  · rw [ite_eq_left h, ite_eq_left (show a-p ≤ v-p by omega), show v-a = v-p-(a-p) by omega]
  · rw [ite_eq_right h, ite_eq_right (show ¬ a-p ≤ v-p by omega)]

private theorem sum_firstSix_split {M : Type*} [AddCommMonoid M]
    (hr : 6 ≤ r) (hk : k ≤ r) (f : Fin 6 → M) :
    (∑ i : Fin k, if hi : i.val < 6 then f ⟨i.val,hi⟩ else 0) +
      (∑ j : Fin (r-k), if hj : k+j.val < 6 then f ⟨k+j.val,hj⟩ else 0) =
      ∑ i : Fin 6, f i := by
  let g (i : ℕ) := if hi : i < 6 then f ⟨i,hi⟩ else 0
  change (∑ i : Fin k, g i.val) + (∑ j : Fin (r-k), g (k+j.val)) = _
  rw [Fin.sum_univ_eq_sum_range (n := k) g,
    Fin.sum_univ_eq_sum_range (n := r-k) (fun j => g (k+j)), ← sum_range_add,
    Nat.add_sub_of_le hk]
  calc
    _ = ∑ i ∈ range 6, g i := by
      symm
      apply sum_subset (range_mono hr)
      intro i _ hi
      exact dite_eq_right (fun h => hi (mem_range.mpr h))
    _ = ∑ i : Fin 6, f i := by
      rw [← Fin.sum_univ_eq_sum_range]
      exact sum_congr rfl (fun i _ => dite_eq_left i.isLt)

private theorem PositivePfaffianCase.relation_mulVec_omitted
    (h : PositivePfaffianCase r t k d) (A : PositiveCaseAlternatingBlock K t k d)
    (C : PositiveCaseColumnMatrix K t k d) (u : OddIndex (positiveCaseOrder t k d) → Poly K 4)
    (i : Fin (positiveOmittedCount t k d)) :
    (h.relation A C).mulVec u (h.omittedIndex i) =
      (∑ j : Fin k, positiveCaseMixedBlock C i j * u (h.retainedIndex j)) +
      ∑ j : Fin (positiveOmittedCount t k d), A i j * u (h.omittedIndex j) := by
  unfold Matrix.mulVec dotProduct
  calc
    _ = ∑ j : PositiveCaseVertex t k d,
        h.relation A C (h.omittedIndex i) (h.vertexEquiv.symm j) * u (h.vertexEquiv.symm j) :=
      Fintype.sum_equiv h.vertexEquiv _ _ (fun j => by simp)
    _ = _ := by
      rw [Fintype.sum_sum_type]
      simp [PositivePfaffianCase.relation, PositivePfaffianCase.retainedIndex, PositivePfaffianCase.omittedIndex]

/-- Exact spanning property of the omitted alternating block and six columns. -/
def PositivePfaffianCase.SixColumnSpan (_h : PositivePfaffianCase r t k d)
    (A : PositiveCaseAlternatingBlock K t k d) (C : PositiveCaseColumnMatrix K t k d) : Prop :=
  let p := pfaffianHalf t
  let q := t-p
  let N := positiveOmittedCount t k d
  ∀ z : Fin N → Forms K 4 q,
    ∃ a : Fin N → Multipliers K 4 1 q,
      ∃ g : (i : Fin 6) → Multipliers K 4 (positiveCaseColumnWeight t k d i.val) q,
        ∀ i, (z i).val = ∑ j, A i j * (a j).val + ∑ j, C i j * (g j).val

/-- A spanning six-column witness gives the projected exact-degree span
required for equality of the original and enlarged Pfaffian ideal pieces. -/
theorem PositivePfaffianCase.projected_span (h : PositivePfaffianCase r t k d) (hr : 6 ≤ r)
    (A : PositiveCaseAlternatingBlock K t k d) (C : PositiveCaseColumnMatrix K t k d)
    (hA : ∀ i j, (A i j).IsHomogeneous 1)
    (hC : ∀ i c, (C i c).IsHomogeneous (positiveCaseColumnWeight t k d c.val))
    (hSpan : h.SixColumnSpan A C) :
    ((shiftedProjection h.generatorDegree t h.omittedRows).comp
      (shiftedMatrixMap (h.relation A C) h.generatorDegree
        (fun i => 2*pfaffianHalf t+1-h.generatorDegree i) t)).range ⊔
    ((shiftedProjection h.generatorDegree t h.omittedRows).comp
      (shiftedMatrixMap (h.extraColumns C) h.generatorDegree (positiveCaseExtraDegree r k d) t)).range =
      ⊤ := by
  classical
  let p := pfaffianHalf t
  let q := t-p
  let θ := 2*p+1
  let N := positiveOmittedCount t k d
  let e := h.generatorDegree
  let B := h.relation A C
  let P := h.extraColumns C
  let b := shiftedMatrixMap B e (fun i => θ-e i) t
  let c := shiftedMatrixMap P e (positiveCaseExtraDegree r k d) t
  have hp : p ≤ t := by
    obtain ⟨_,hh⟩ := pfaffianHalf_bounds t
    change 2*p ≤ t+1 at hh
    omega
  apply top_unique
  intro z _
  let target (i : Fin N) : Forms K 4 q :=
    ⟨(z (h.omittedEquiv i)).val, by
      have hz := (z (h.omittedEquiv i)).property
      change (z (h.omittedEquiv i)).val ∈ Multipliers K 4
        (h.generatorDegree (h.omittedIndex i)) t at hz
      rwa [h.generatorDegree_omitted, Multipliers, ite_eq_left hp] at hz⟩
  obtain ⟨a,g,ha⟩ := hSpan target
  let uL (j : Fin k) : Multipliers K 4 (θ - d j.val) t :=
    if hj : j.val < 6 then
      ⟨(g ⟨j.val,hj⟩).val, by
        have hl := h.small j.val j.isLt
        rw [multipliers_cancel_commonShift p _ t (by dsimp only [θ]; omega) hp]
        have hs : θ - d j.val - p = positiveCaseColumnWeight t k d j.val := by
          rw [positiveCaseColumnWeight, ite_eq_left j.isLt]
          dsimp only [θ,p]
          omega
        rw [hs]
        exact (g ⟨j.val,hj⟩).property⟩
    else 0
  let uR (j : Fin N) : Multipliers K 4 (θ-p) t :=
    ⟨(a j).val, by
      rw [multipliers_cancel_commonShift p _ t (by dsimp only [θ]; omega) hp,
        show θ - p - p = 1 by dsimp only [θ]; omega]
      exact (a j).property⟩
  let u' : (j : PositiveCaseVertex t k d) →
      Multipliers K 4 (θ-PfaffianHomogeneity.positiveGeneratorDegree p
        (fun i : Fin k => d i.val) j) t :=
    fun j => match j with
      | Sum.inl j => uL j
      | Sum.inr j => uR j
  let u : ShiftedForms K 4 (fun i => θ-e i) t := fun i => u' (h.vertexEquiv i)
  let v (j : Fin (r-k)) : Multipliers K 4 (positiveCaseExtraDegree r k d j) t :=
    if hj : k+j.val < 6 then
      ⟨(g ⟨k+j.val,hj⟩).val, by
        have hl := h.large (k+j.val) (by have := j.isLt; omega) (by omega)
        rw [positiveCaseExtraDegree, multipliers_cancel_commonShift p _ t hl.le hp]
        simpa only [positiveCaseColumnWeight, ite_eq_right (by omega : ¬ k+j.val < k)] using
          (g ⟨k+j.val,hj⟩).property⟩
    else 0

  have huL (j : Fin k) : (u (h.retainedIndex j)).val =
      if hj : j.val < 6 then (g ⟨j.val,hj⟩).val else 0 := by
    have hu := congrArg (fun j => (u' j).val) (h.vertex_retained j)
    change (u (h.retainedIndex j)).val = (uL j).val at hu
    rw [hu]
    by_cases hj : j.val < 6 <;> simp [uL, hj]
  have huR (j : Fin N) : (u (h.omittedIndex j)).val = (a j).val :=
    congrArg (fun j => (u' j).val) (h.vertex_omitted j)
  have hv (j : Fin (r-k)) : (v j).val =
      if hj : k + j.val < 6 then (g ⟨k+j.val,hj⟩).val else 0 := by
    by_cases hj : k+j.val < 6 <;> simp [v,hj]
  refine Submodule.mem_sup.mpr ⟨_, ⟨u,rfl⟩, _, ⟨v,rfl⟩, ?_⟩
  funext j
  obtain ⟨i,rfl⟩ := h.omittedEquiv.surjective j
  apply Subtype.ext
  have hBu := congrFun (shiftedMatrixMap_val (h.relation_hasShifts A C hA hC) t u)
    (h.omittedIndex i)
  have hPv := congrFun (shiftedMatrixMap_val (h.extraColumns_hasShifts C hC) t v)
    (h.omittedIndex i)
  change (b u (h.omittedIndex i)).val = B.mulVec (fun j => (u j).val) (h.omittedIndex i) at hBu
  change (c v (h.omittedIndex i)).val = P.mulVec (fun j => (v j).val) (h.omittedIndex i) at hPv
  change (b u (h.omittedIndex i)).val + (c v (h.omittedIndex i)).val = (target i).val
  rw [hBu,hPv,h.relation_mulVec_omitted]
  rw [ha i]
  let f (j : Fin 6) := C i j * (g j).val
  have hLow : (∑ j : Fin k, positiveCaseMixedBlock C i j * (u (h.retainedIndex j)).val) =
      ∑ j : Fin k, if hj : j.val < 6 then f ⟨j.val,hj⟩ else 0 := by
    apply sum_congr rfl
    intro j _
    rw [huL]
    by_cases hj : j.val < 6 <;> simp [positiveCaseMixedBlock, hj, f]
  have hHigh : P.mulVec (fun j => (v j).val) (h.omittedIndex i) =
      ∑ j : Fin (r-k), if hj : k+j.val < 6 then f ⟨k+j.val,hj⟩ else 0 := by
    unfold Matrix.mulVec dotProduct
    apply sum_congr rfl
    intro j _
    change P (h.omittedIndex i) j * (v j).val = _
    rw [hv]
    by_cases hj : k+j.val < 6 <;> simp [P, PositivePfaffianCase.extraColumns, hj, f]
  rw [hLow,hHigh]
  simp only [huR]
  rw [add_comm (∑ j : Fin k, if hj : j.val < 6 then f ⟨j.val,hj⟩ else 0), add_assoc,
    sum_firstSix_split hr h.split_le]

end FrobergFourMixed

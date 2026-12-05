module

public import FrobergFour.Mixed.PfaffianCases
public import FrobergFour.Mixed.PfaffianHomogeneity
public import FrobergFour.Mixed.PfaffianGeometryDeletion
public import FrobergFour.Mixed.Reflection

/-! Integer weight bounds, matrix shifts, and the projected homogeneous
map for the positive Pfaffian construction. -/

@[expose] public section

noncomputable section

namespace FrobergFourMixed

open Finset Matrix MvPolynomial Module FrobergFour.Pfaffian
open PfaffianHomogeneity
open scoped BigOperators

/-- The retained weight deficit in the positive construction. -/
def positiveCaseDeficit (t k : ℕ) (d : ℕ → ℕ) : ℕ :=
  ∑ i : Fin k, (pfaffianHalf t + 1 - d i.val)

/-- The number of omitted vertices, each of doubled weight one. -/
def positiveOmittedCount (t k : ℕ) (d : ℕ → ℕ) : ℕ :=
  2 * pfaffianHalf t + k + 1 - 2 * positiveCaseDeficit t k d

def positiveCaseOrder (t k : ℕ) (d : ℕ → ℕ) : ℕ := (k + positiveOmittedCount t k d) / 2

/-- The coefficient degree of a retained or appended column in the omitted
rows after removing the common row shift. -/
def positiveCaseColumnWeight (t k : ℕ) (d : ℕ → ℕ) (i : ℕ) : ℕ :=
  if i < k then pfaffianHalf t + 1 - d i else d i - pfaffianHalf t

variable {r t k : ℕ} {d : ℕ → ℕ}

theorem PositivePfaffianCase.cast_deficit (h : PositivePfaffianCase r t k d) :
    (positiveCaseDeficit t k d : ℤ) =
      PfaffianWeights.lowDeficit (pfaffianHalf t : ℤ) (fun i => (d i : ℤ)) k + k := by
  rw [positiveCaseDeficit, Nat.cast_sum]
  rw [Fin.sum_univ_eq_sum_range (n := k)
    (fun i => ((pfaffianHalf t + 1 - d i : ℕ) : ℤ))]
  have hcast (i : ℕ) (hi : i ∈ range k) :
      ((pfaffianHalf t + 1 - d i : ℕ) : ℤ) = ((pfaffianHalf t : ℤ) - d i) + 1 := by
    rw [Nat.cast_sub ((h.small i (mem_range.mp hi)).trans (by omega))]
    push_cast
    omega
  rw [sum_congr rfl hcast]
  simp [PfaffianWeights.lowDeficit, sum_add_distrib]

theorem PositivePfaffianCase.deficit_le_nat (h : PositivePfaffianCase r t k d) :
    positiveCaseDeficit t k d ≤ pfaffianHalf t := by
  have hu := h.deficit
  rw [← h.cast_deficit] at hu
  exact_mod_cast hu

theorem PositivePfaffianCase.cast_omitted (h : PositivePfaffianCase r t k d) :
    (positiveOmittedCount t k d : ℤ) = 2 * (pfaffianHalf t : ℤ) + k + 1 -
      2 * (positiveCaseDeficit t k d : ℤ) := by
  have hle := h.deficit_le_nat
  unfold positiveOmittedCount
  rw [Nat.cast_sub (by omega)]
  push_cast
  rfl

theorem PositivePfaffianCase.omitted_split (h : PositivePfaffianCase r t k d) :
    ((positiveOmittedCount t k d / 2 : ℕ) : ℤ) =
        PfaffianWeights.layoutHalf (pfaffianHalf t : ℤ) (positiveCaseDeficit t k d : ℤ) k ∧
      ((positiveOmittedCount t k d % 2 : ℕ) : ℤ) = PfaffianWeights.layoutParity k := by
  have hc := h.cast_omitted
  have hle := h.deficit_le_nat
  unfold PfaffianWeights.layoutHalf PfaffianWeights.layoutParity
  omega

theorem PositivePfaffianCase.omitted_half_ge (h : PositivePfaffianCase r t k d) :
    2 ≤ positiveOmittedCount t k d / 2 := by
  have hl := h.omitted_half
  rw [← h.cast_deficit, ← h.omitted_split.1] at hl
  exact_mod_cast hl

theorem PositivePfaffianCase.order_eq (h : PositivePfaffianCase r t k d) :
    2 * positiveCaseOrder t k d + 1 = k + positiveOmittedCount t k d := by
  have hc := h.cast_omitted
  unfold positiveCaseOrder
  omega

abbrev PositiveCaseVertex (t k : ℕ) (d : ℕ → ℕ) := Fin k ⊕ Fin (positiveOmittedCount t k d)

/-- Label the actual odd vertex set by retained and omitted vertices. -/
def PositivePfaffianCase.vertexEquiv (h : PositivePfaffianCase r t k d) :
    OddIndex (positiveCaseOrder t k d) ≃ PositiveCaseVertex t k d :=
  (finCongr h.order_eq).trans finSumFinEquiv.symm

def PositivePfaffianCase.generatorDegree (h : PositivePfaffianCase r t k d)
    (i : OddIndex (positiveCaseOrder t k d)) : ℕ :=
  positiveGeneratorDegree (pfaffianHalf t) (fun j : Fin k => d j.val) (h.vertexEquiv i)

theorem PositivePfaffianCase.generatorDegree_le (h : PositivePfaffianCase r t k d)
    (i : OddIndex (positiveCaseOrder t k d)) :
    h.generatorDegree i ≤ pfaffianHalf t := by
  unfold PositivePfaffianCase.generatorDegree positiveGeneratorDegree
  cases hi : h.vertexEquiv i with
  | inl j => exact h.small j.val j.isLt
  | inr j => exact le_rfl

theorem PositivePfaffianCase.weight_total (h : PositivePfaffianCase r t k d) :
    (∑ i : PositiveCaseVertex t k d, positiveLayoutWeight (pfaffianHalf t)
      (fun j : Fin k => d j.val) i) = 2 * (pfaffianHalf t : ℤ) + 1 := by
  apply positiveLayout_sum_weights
  rw [h.cast_omitted]
  congr 1
  congr 1
  rw [positiveCaseDeficit, Nat.cast_sum]
  apply sum_congr rfl
  intro i _
  rw [Nat.cast_sub ((h.small i.val i.isLt).trans (by omega))]
  push_cast
  rfl

theorem PositivePfaffianCase.cast_columnWeight (h : PositivePfaffianCase r t k d)
    {i : ℕ} (hi : i < r) :
    (positiveCaseColumnWeight t k d i : ℤ) =
      PfaffianWeights.columnWeight (pfaffianHalf t : ℤ) (fun i => (d i : ℤ)) k i := by
  by_cases hsmall : i < k
  · rw [positiveCaseColumnWeight, PfaffianWeights.columnWeight, ite_eq_left hsmall,
      ite_eq_left hsmall, Nat.cast_sub ((h.small i hsmall).trans (by omega))]
    push_cast
    rfl
  · rw [positiveCaseColumnWeight, PfaffianWeights.columnWeight, ite_eq_right hsmall,
      ite_eq_right hsmall, Nat.cast_sub (h.large i hi (by omega)).le]

/-- The case split provides the natural-number budget of Lemma B.3. -/
theorem PositivePfaffianCase.six_columns_nat (h : PositivePfaffianCase r t k d)
    (hr : 6 ≤ r) :
    let n := positiveOmittedCount t k d
    let l := n / 2
    let δ := n % 2
    let q := t - pfaffianHalf t
    let M := q + 3 - l
    l + M = q + 3 ∧ δ < M ∧
      (∀ i : Fin 6, positiveCaseColumnWeight t k d i.val ≤ M - δ) ∧
      (∑ i : Fin 6, positiveCaseColumnWeight t k d i.val) ≤ 2 * (M - δ) := by
  dsimp only
  let n := positiveOmittedCount t k d
  let l := n / 2
  let δ := n % 2
  let q := t - pfaffianHalf t
  let M := q + 3 - l
  let A : ℤ := (q : ℤ) + 3 - l - δ
  have hb := h.six_columns
  dsimp only at hb
  rw [← h.cast_deficit, ← h.omitted_split.1, ← h.omitted_split.2] at hb
  change (∀ i < 6, _ ∧ _ ≤ A) ∧ _ ≤ 2*A at hb
  have ha : 0 < A := (hb.1 0 (by decide)).1.trans_le (hb.1 0 (by decide)).2
  have hlo : l ≤ q+3 := by dsimp [A] at ha; omega
  have hδ : δ < M := by dsimp [M, A] at *; omega
  have hcast : ((M - δ : ℕ) : ℤ) = A := by
    rw [Nat.cast_sub hδ.le]
    dsimp [M, A]
    rw [Nat.cast_sub hlo]
    push_cast
    rfl
  refine ⟨by change l + M = q + 3; dsimp only [M]; omega, hδ, ?_, ?_⟩
  · intro i
    have hc := (hb.1 i.val i.isLt).2
    rw [← h.cast_columnWeight (i.isLt.trans_le hr), ← hcast] at hc
    exact_mod_cast hc
  · have hsum : (∑ i ∈ range 6, PfaffianWeights.columnWeight (pfaffianHalf t : ℤ)
      (fun i => (d i : ℤ)) k i) =
      ((∑ i : Fin 6, positiveCaseColumnWeight t k d i.val : ℕ) : ℤ) := by
      rw [Nat.cast_sum]
      rw [Fin.sum_univ_eq_sum_range (n := 6)
        (fun i => (positiveCaseColumnWeight t k d i : ℤ))]
      apply sum_congr rfl
      intro i hi
      exact (h.cast_columnWeight ((mem_range.mp hi).trans_le hr)).symm
    have hc := hb.2
    rw [hsum, ← hcast] at hc
    exact_mod_cast hc

/-- The positive layout automatically has the numerical inequalities
of the deformation lemma. -/
theorem PositivePfaffianCase.deformation_bounds (h : PositivePfaffianCase r t k d) :
    let p := pfaffianHalf t
    let θ := 2*p+1
    θ - 3 ≤ t ∧ θ - 4 < 2*p ∧
      (∀ i : OddIndex (positiveCaseOrder t k d), t < p + (θ - h.generatorDegree i)) ∧
      (∀ j < r, k ≤ j → t - d j < p) := by
  dsimp only
  obtain ⟨ht,hp⟩ := pfaffianHalf_bounds t
  have h0 := h.small 0 h.split_nonzero
  have hK := h.deficit_le_nat
  have hterm : pfaffianHalf t + 1 - d 0 ≤ positiveCaseDeficit t k d :=
    single_le_sum (f := fun i : Fin k => pfaffianHalf t + 1 - d i.val)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ (⟨0,h.split_nonzero⟩ : Fin k))
  have hp0 : 0 < pfaffianHalf t := by omega
  refine ⟨by omega, by omega, ?_, ?_⟩
  · intro i
    have := h.generatorDegree_le i
    omega
  · intro j hj hkj
    have := h.large j hj hkj
    omega

def PositivePfaffianCase.omittedIndex (h : PositivePfaffianCase r t k d)
    (j : Fin (positiveOmittedCount t k d)) : OddIndex (positiveCaseOrder t k d) :=
  h.vertexEquiv.symm (Sum.inr j)

def PositivePfaffianCase.retainedIndex (h : PositivePfaffianCase r t k d)
    (j : Fin k) : OddIndex (positiveCaseOrder t k d) :=
  h.vertexEquiv.symm (Sum.inl j)

@[simp]
theorem PositivePfaffianCase.vertex_omitted (h : PositivePfaffianCase r t k d)
    (j : Fin (positiveOmittedCount t k d)) : h.vertexEquiv (h.omittedIndex j) = Sum.inr j :=
  h.vertexEquiv.apply_symm_apply _

@[simp]
theorem PositivePfaffianCase.vertex_retained (h : PositivePfaffianCase r t k d)
    (j : Fin k) : h.vertexEquiv (h.retainedIndex j) = Sum.inl j :=
  h.vertexEquiv.apply_symm_apply _

@[simp]
theorem PositivePfaffianCase.generatorDegree_omitted (h : PositivePfaffianCase r t k d)
    (j : Fin (positiveOmittedCount t k d)) :
    h.generatorDegree (h.omittedIndex j) = pfaffianHalf t := by
  simp [PositivePfaffianCase.generatorDegree, positiveGeneratorDegree]

@[simp]
theorem PositivePfaffianCase.generatorDegree_retained (h : PositivePfaffianCase r t k d)
    (j : Fin k) : h.generatorDegree (h.retainedIndex j) = d j.val := by
  simp [PositivePfaffianCase.generatorDegree, positiveGeneratorDegree]

def PositivePfaffianCase.omittedRows (h : PositivePfaffianCase r t k d) :
    Set (OddIndex (positiveCaseOrder t k d)) := Set.range h.omittedIndex

def PositivePfaffianCase.omittedEquiv (h : PositivePfaffianCase r t k d) :
    Fin (positiveOmittedCount t k d) ≃ h.omittedRows :=
  Equiv.ofInjective h.omittedIndex (h.vertexEquiv.symm.injective.comp Sum.inr_injective)

@[simp]
theorem PositivePfaffianCase.omittedEquiv_val (h : PositivePfaffianCase r t k d)
    (j : Fin (positiveOmittedCount t k d)) : (h.omittedEquiv j).val = h.omittedIndex j := rfl

/-- Each additional equation has a degree from the high part of the tuple. -/
def positiveCaseExtraDegree (r k : ℕ) (d : ℕ → ℕ) (j : Fin (r-k)) : ℕ := d (k+j.val)

section Matrices

variable {K : Type*} [Field K]

abbrev PositiveCaseColumnMatrix (K : Type*) [Field K] (t k : ℕ) (d : ℕ → ℕ) :=
  Matrix (Fin (positiveOmittedCount t k d)) (Fin 6) (Poly K 4)

abbrev PositiveCaseAlternatingBlock (K : Type*) [Field K] (t k : ℕ) (d : ℕ → ℕ) :=
  Matrix (Fin (positiveOmittedCount t k d)) (Fin (positiveOmittedCount t k d)) (Poly K 4)

/-- A selected column of low degree is placed in the retained relation block. -/
def positiveCaseMixedBlock (C : PositiveCaseColumnMatrix K t k d) :
    Matrix (Fin (positiveOmittedCount t k d)) (Fin k) (Poly K 4) :=
  fun i j => if hj : j.val < 6 then C i ⟨j.val,hj⟩ else 0

/-- The six-column witness is installed in the full alternating layout. -/
def PositivePfaffianCase.relation (h : PositivePfaffianCase r t k d)
    (A : PositiveCaseAlternatingBlock K t k d) (C : PositiveCaseColumnMatrix K t k d) :
    Matrix (OddIndex (positiveCaseOrder t k d)) (OddIndex (positiveCaseOrder t k d)) (Poly K 4) :=
  fun i j => Matrix.fromBlocks 0 (-(positiveCaseMixedBlock C).transpose)
    (positiveCaseMixedBlock C) A (h.vertexEquiv i) (h.vertexEquiv j)

theorem PositivePfaffianCase.relation_skew (h : PositivePfaffianCase r t k d)
    (A : PositiveCaseAlternatingBlock K t k d) (C : PositiveCaseColumnMatrix K t k d)
    (hA : ∀ i j, A i j = -A j i) :
    ∀ i j, h.relation A C i j = -h.relation A C j i := by
  intro i j
  unfold PositivePfaffianCase.relation
  cases h.vertexEquiv i with
  | inl i => cases h.vertexEquiv j <;> simp
  | inr i =>
    cases h.vertexEquiv j with
    | inl j => simp
    | inr j => exact hA i j

private theorem positiveCaseMixedBlock_homogeneous (C : PositiveCaseColumnMatrix K t k d)
    (hC : ∀ i c, (C i c).IsHomogeneous (positiveCaseColumnWeight t k d c.val))
    (i : Fin (positiveOmittedCount t k d)) (j : Fin k) :
    (positiveCaseMixedBlock C i j).IsHomogeneous (pfaffianHalf t + 1 - d j.val) := by
  by_cases hj : j.val < 6
  · rw [positiveCaseMixedBlock, dite_eq_left hj]
    simpa only [positiveCaseColumnWeight, ite_eq_left j.isLt] using hC i ⟨j.val,hj⟩
  · simp [positiveCaseMixedBlock, hj, isHomogeneous_zero]

theorem PositivePfaffianCase.relation_homogeneous (h : PositivePfaffianCase r t k d)
    (A : PositiveCaseAlternatingBlock K t k d) (C : PositiveCaseColumnMatrix K t k d)
    (hA : ∀ i j, (A i j).IsHomogeneous 1)
    (hC : ∀ i c, (C i c).IsHomogeneous (positiveCaseColumnWeight t k d c.val))
    (i j : OddIndex (positiveCaseOrder t k d)) :
    (h.relation A C i j).IsHomogeneous
      (positiveEntryDegree (pfaffianHalf t) (fun a : Fin k => d a.val)
        (h.vertexEquiv i) (h.vertexEquiv j)) := by
  unfold PositivePfaffianCase.relation
  cases h.vertexEquiv i with
  | inl i =>
    cases h.vertexEquiv j with
    | inl j => simp [isHomogeneous_zero]
    | inr j =>
      simp only [Matrix.fromBlocks_apply₁₂, Matrix.neg_apply, Matrix.transpose_apply]
      have he : positiveEntryDegree (pfaffianHalf t) (fun a : Fin k => d a.val)
          (Sum.inl i : PositiveCaseVertex t k d) (Sum.inr j) = pfaffianHalf t+1-d i.val := by
        unfold positiveEntryDegree positiveGeneratorDegree
        simp
        omega
      rw [he]
      exact (positiveCaseMixedBlock_homogeneous C hC j i).neg
  | inr i =>
    cases h.vertexEquiv j with
    | inl j =>
      simp only [Matrix.fromBlocks_apply₂₁, positiveEntryDegree_mixed]
      exact positiveCaseMixedBlock_homogeneous C hC i j
    | inr j =>
      simpa only [Matrix.fromBlocks_apply₂₂, positiveEntryDegree_omitted] using hA i j

theorem PositivePfaffianCase.relation_hasShifts (h : PositivePfaffianCase r t k d)
    (A : PositiveCaseAlternatingBlock K t k d) (C : PositiveCaseColumnMatrix K t k d)
    (hA : ∀ i j, (A i j).IsHomogeneous 1)
    (hC : ∀ i c, (C i c).IsHomogeneous (positiveCaseColumnWeight t k d c.val)) :
    MatrixHasShifts (h.relation A C) h.generatorDegree (fun i => 2*pfaffianHalf t+1-h.generatorDegree i) := by
  intro i j
  have hi := h.generatorDegree_le i
  have hj := h.generatorDegree_le j
  have hshift : h.generatorDegree i ≤ 2*pfaffianHalf t+1-h.generatorDegree j := by omega
  have hd : (2*pfaffianHalf t+1-h.generatorDegree j-h.generatorDegree i) =
      positiveEntryDegree (pfaffianHalf t) (fun a : Fin k => d a.val)
        (h.vertexEquiv i) (h.vertexEquiv j) := by
    unfold PositivePfaffianCase.generatorDegree positiveEntryDegree
    omega
  rw [Multipliers, ite_eq_left hshift, hd]
  exact h.relation_homogeneous A C hA hC i j

theorem PositivePfaffianCase.pfaffian_homogeneous [CharZero K] (h : PositivePfaffianCase r t k d)
    (A : PositiveCaseAlternatingBlock K t k d) (C : PositiveCaseColumnMatrix K t k d)
    (hskew : ∀ i j, A i j = -A j i)
    (hA : ∀ i j, (A i j).IsHomogeneous 1)
    (hC : ∀ i c, (C i c).IsHomogeneous (positiveCaseColumnWeight t k d c.val))
    (i : OddIndex (positiveCaseOrder t k d)) :
    (signedMaximalPfaffians (Poly K 4) (positiveCaseOrder t k d) (h.relation A C) i).IsHomogeneous
      (h.generatorDegree i) :=
  positiveLayout_maximalPfaffian (pfaffianHalf t) (fun j : Fin k => d j.val)
    (fun j => h.small j.val j.isLt) h.vertexEquiv h.weight_total (h.relation A C)
    (h.relation_skew A C hskew) (h.relation_homogeneous A C hA hC) i

/-- A selected high-degree column gives coefficients of omitted Pfaffians
for the corresponding additional equation. -/
def PositivePfaffianCase.extraColumns (h : PositivePfaffianCase r t k d)
    (C : PositiveCaseColumnMatrix K t k d) :
    Matrix (OddIndex (positiveCaseOrder t k d)) (Fin (r-k)) (Poly K 4) :=
  fun i j => match h.vertexEquiv i with
  | .inl _ => 0
  | .inr x => if hj : k+j.val < 6 then C x ⟨k+j.val,hj⟩ else 0

theorem PositivePfaffianCase.extraColumns_hasShifts (h : PositivePfaffianCase r t k d)
    (C : PositiveCaseColumnMatrix K t k d)
    (hC : ∀ i c, (C i c).IsHomogeneous (positiveCaseColumnWeight t k d c.val)) :
    MatrixHasShifts (h.extraColumns C) h.generatorDegree (positiveCaseExtraDegree r k d) := by
  intro i j
  unfold PositivePfaffianCase.extraColumns
  cases hi : h.vertexEquiv i with
  | inl x => exact Submodule.zero_mem _
  | inr x =>
    change (if hj : k+j.val < 6 then C x ⟨k+j.val,hj⟩ else 0) ∈ _
    have hd : h.generatorDegree i = pfaffianHalf t := by
      simp [PositivePfaffianCase.generatorDegree, hi, positiveGeneratorDegree]
    by_cases hj : k+j.val < 6
    · rw [dite_eq_left hj, hd]
      have hl := h.large (k+j.val) (by have := j.isLt; omega) (by omega)
      rw [positiveCaseExtraDegree, Multipliers, ite_eq_left hl.le]
      change (C x ⟨k+j.val,hj⟩).IsHomogeneous (d (k+j.val)-pfaffianHalf t)
      simpa only [positiveCaseColumnWeight, ite_eq_right (by omega : ¬ k+j.val < k)] using
        hC x ⟨k+j.val,hj⟩
    · rw [dite_eq_right hj]
      exact Submodule.zero_mem _

end Matrices

end FrobergFourMixed

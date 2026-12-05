module

public import FrobergFour.Mixed.PfaffianCases
public import FrobergFour.Mixed.PfaffianGeometryDeletion
public import FrobergFour.Mixed.PfaffianHomogeneity
public import FrobergFour.Mixed.PfaffianSignedConstruction

/-! The signed-weight Pfaffian layout, with its retained and omitted generator
degrees and the vanishing-shift bounds in Lemma B.1. -/

@[expose] public section

noncomputable section

namespace FrobergFourMixed

open MvPolynomial Matrix
open scoped BigOperators

/-- The integral signed-weight construction in Lemma B.2. -/
structure SignedPfaffianLayout (r n : ℕ) (d : ℕ → ℕ) where
  lowerWeight : ℕ
  retained : Finset ℕ
  omittedCount : ℕ
  roundedUpCount : ℕ
  retained_subset : retained ⊆ Finset.range r
  retained_card : retained.card = omittedCount + 3
  omitted_nonempty : 0 < omittedCount
  roundedUp_lt : roundedUpCount < omittedCount
  total_weight :
    (∑ i ∈ retained, ((n : ℤ) - d i)) -
      (∑ j ∈ Finset.range omittedCount,
        (FrobergFour.Mixed.signedOmittedWeight lowerWeight roundedUpCount j : ℤ)) = n
  cross_positive : ∀ i ∈ retained, ∀ j < omittedCount,
    (d i : ℤ) + FrobergFour.Mixed.signedOmittedWeight lowerWeight roundedUpCount j < n
  extra_bound : ∀ i < r, i ∉ retained → (n : ℤ) ≤ (d i : ℤ) + lowerWeight + 1

/-- The signed branch supplies all the integral layout data. -/
theorem SignedPfaffianCase.exists_layout {r t : ℕ} {d : ℕ → ℕ}
    (h : SignedPfaffianCase r t d) (hr : 4 ≤ r)
    (hord : ∀ ⦃i j⦄, i ≤ j → j < r → d i ≤ d j) :
    Nonempty (SignedPfaffianLayout r (pfaffianHalf t + 1) d) := by
  obtain ⟨u,F,j,q,hF,hcard,hj,hq,htotal,hcross,hextra⟩ :=
    FrobergFour.Mixed.signed_weight_construction hr hord h.first_three h.weight h.fourth_positive
  exact ⟨⟨u,F,j,q,hF,hcard,hj,hq,htotal,hcross,hextra⟩⟩

namespace SignedPfaffianLayout

variable {r n : ℕ} {d : ℕ → ℕ} (L : SignedPfaffianLayout r n d)

abbrev Retained := ↥L.retained
abbrev Omitted := Fin L.omittedCount
abbrev Vertex := L.Retained ⊕ L.Omitted
abbrev Order := L.omittedCount + 1

def retainedIndex (i : L.Retained) : Fin r :=
  ⟨i.val, Finset.mem_range.mp (L.retained_subset i.property)⟩

def omittedWeight (j : L.Omitted) : ℕ :=
  FrobergFour.Mixed.signedOmittedWeight L.lowerWeight L.roundedUpCount j.val

def omittedDegree (j : L.Omitted) : ℕ := n + L.omittedWeight j

def generatorDegree : L.Vertex → ℕ :=
  Sum.elim (fun i => d i.val) L.omittedDegree

def weight : L.Vertex → ℤ :=
  Sum.elim (fun i => (n : ℤ) - d i.val) (fun j => -(L.omittedWeight j : ℤ))

def indexEquiv : OddIndex L.Order ≃ L.Vertex :=
  (Fintype.equivFinOfCardEq (by
    change Fintype.card L.Vertex = 2 * (L.omittedCount + 1) + 1
    rw [Fintype.card_sum, Fintype.card_coe, Fintype.card_fin, L.retained_card]
    omega)).symm

def degrees (i : OddIndex L.Order) : ℕ := L.generatorDegree (L.indexEquiv i)

def relationShifts (i : OddIndex L.Order) : ℕ := 2 * n - L.degrees i

/-- Indices of omitted Pfaffians in the odd matrix. -/
def omittedSet : Set (OddIndex L.Order) := {i | ∃ j, L.indexEquiv i = Sum.inr j}

def omittedEquiv : L.Omitted ≃ L.omittedSet :=
  Equiv.ofBijective
    (fun j => ⟨L.indexEquiv.symm (Sum.inr j), ⟨j, L.indexEquiv.apply_symm_apply _⟩⟩)
    ⟨fun _ _ hij => Sum.inr.inj (L.indexEquiv.symm.injective (congrArg Subtype.val hij)),
      fun ⟨_, j, hj⟩ => ⟨j, Subtype.ext (L.indexEquiv.symm_apply_eq.mpr hj.symm)⟩⟩

def retainedEquiv : L.Retained ≃ (L.omittedSetᶜ : Set (OddIndex L.Order)) :=
  Equiv.ofBijective
    (fun j => ⟨L.indexEquiv.symm (Sum.inl j), by simp [omittedSet]⟩)
    ⟨fun i j hij => Sum.inl.inj (L.indexEquiv.symm.injective (congrArg Subtype.val hij)), by
      rintro ⟨i, hi⟩
      cases h : L.indexEquiv i with
      | inl j => exact ⟨j, Subtype.ext (L.indexEquiv.symm_apply_eq.mpr h.symm)⟩
      | inr j => exact (hi ⟨j, h⟩).elim⟩

@[simp]
theorem indexEquiv_omittedEquiv (j : L.Omitted) :
    L.indexEquiv (L.omittedEquiv j).val = Sum.inr j :=
  L.indexEquiv.apply_symm_apply _

@[simp]
theorem indexEquiv_retainedEquiv (i : L.Retained) :
    L.indexEquiv (L.retainedEquiv i).val = Sum.inl i :=
  L.indexEquiv.apply_symm_apply _

@[simp]
theorem degrees_omittedEquiv (j : L.Omitted) : L.degrees (L.omittedEquiv j).val = L.omittedDegree j := by
  change L.generatorDegree (L.indexEquiv (L.indexEquiv.symm (Sum.inr j))) = _
  simp [generatorDegree]

@[simp]
theorem degrees_retainedEquiv (i : L.Retained) : L.degrees (L.retainedEquiv i).val = d i.val := by
  change L.generatorDegree (L.indexEquiv (L.indexEquiv.symm (Sum.inl i))) = _
  simp [generatorDegree]

/-- The retained original indices and the remaining indices partition the
prescribed equations. -/
def equationIndices :
    L.Retained ⊕ {i : Fin r // i.val ∉ L.retained} ≃ Fin r :=
  Equiv.ofBijective (Sum.elim L.retainedIndex Subtype.val) (by
    constructor
    · rintro (i | i) (j | j) h
      · exact congrArg Sum.inl (Subtype.ext (congrArg Fin.val h))
      · exact (j.property ((congrArg Fin.val h) ▸ i.property)).elim
      · exact (i.property ((congrArg Fin.val h).symm ▸ j.property)).elim
      · exact congrArg Sum.inr (Subtype.ext h)
    · intro i
      by_cases hi : i.val ∈ L.retained
      · exact ⟨Sum.inl ⟨i.val,hi⟩, Fin.ext rfl⟩
      · exact ⟨Sum.inr ⟨i,hi⟩, rfl⟩)

theorem retainedDegree_lt (i : L.Retained) : d i.val < n := by
  have hc := L.cross_positive i.val i.property 0 L.omitted_nonempty
  omega

theorem omittedWeight_lt (j : L.Omitted) : L.omittedWeight j < n := by
  obtain ⟨i,hi⟩ := Finset.card_pos.mp (by rw [L.retained_card]; omega : 0 < L.retained.card)
  have hc := L.cross_positive i hi j.val j.isLt
  unfold omittedWeight
  omega

theorem generatorDegree_le (i : L.Vertex) : L.generatorDegree i ≤ 2 * n := by
  cases i with
  | inl i =>
    change d i.val ≤ 2 * n
    have := L.retainedDegree_lt i
    omega
  | inr j =>
    change n + L.omittedWeight j ≤ 2 * n
    have := L.omittedWeight_lt j
    omega

theorem degrees_le (i : OddIndex L.Order) : L.degrees i ≤ 2 * n :=
  L.generatorDegree_le (L.indexEquiv i)

private theorem sum_retained_weight :
    (∑ i : L.Retained, ((n : ℤ) - d i.val)) =
      ∑ i ∈ L.retained, ((n : ℤ) - d i) :=
  Finset.sum_coe_sort L.retained (fun i => (n : ℤ) - d i)

private theorem sum_omitted_weight :
    (∑ j : L.Omitted, (L.omittedWeight j : ℤ)) =
      ∑ j ∈ Finset.range L.omittedCount,
        (FrobergFour.Mixed.signedOmittedWeight L.lowerWeight L.roundedUpCount j : ℤ) :=
  Fin.sum_univ_eq_sum_range
    (fun j => (FrobergFour.Mixed.signedOmittedWeight L.lowerWeight L.roundedUpCount j : ℤ))
    L.omittedCount

theorem sum_weights : (∑ i : L.Vertex, L.weight i) = (n : ℤ) := by
  rw [Fintype.sum_sum_type]
  change (∑ i : L.Retained, ((n : ℤ) - d i.val)) +
    (∑ j : L.Omitted, -(L.omittedWeight j : ℤ)) = n
  rw [Finset.sum_neg_distrib, ← sub_eq_add_neg, L.sum_retained_weight, L.sum_omitted_weight]
  exact L.total_weight

theorem weight_eq_shift (i : L.Vertex) :
    (n : ℤ) - L.weight i = L.generatorDegree i := by
  cases i <;> simp [weight, generatorDegree, omittedDegree]

/-- All entries in the retained block have positive degree. -/
def retainedEntryDegree (i j : L.Retained) : ℕ := 2*n - d i.val - d j.val

theorem retainedEntryDegree_pos (i j : L.Retained) : 0 < L.retainedEntryDegree i j := by
  have hi := L.retainedDegree_lt i
  have hj := L.retainedDegree_lt j
  unfold retainedEntryDegree
  omega

/-- Degrees of the entries of the omitted-by-retained block. -/
def crossEntryDegree (i : L.Omitted) (j : L.Retained) : ℕ :=
  n - d j.val - L.omittedWeight i

theorem crossEntryDegree_pos (i : L.Omitted) (j : L.Retained) :
    0 < L.crossEntryDegree i j := by
  have hc : (d j.val : ℤ) + L.omittedWeight i < n :=
    L.cross_positive j.val j.property i.val i.isLt
  unfold crossEntryDegree
  omega

/-- The least omitted generator degree is attained by every omitted weight
rounded down, including the one at index `roundedUpCount`. -/
def minOmittedDegree : ℕ := n + L.lowerWeight

theorem minOmittedDegree_le (j : L.Omitted) : L.minOmittedDegree ≤ L.omittedDegree j := by
  simp only [minOmittedDegree, omittedDegree, omittedWeight, FrobergFour.Mixed.signedOmittedWeight]
  omega

theorem omittedDegree_le_min_add_one (j : L.Omitted) :
    L.omittedDegree j ≤ L.minOmittedDegree + 1 := by
  simp only [minOmittedDegree, omittedDegree, omittedWeight, FrobergFour.Mixed.signedOmittedWeight]
  split <;> omega

theorem exists_omittedDegree_eq_min : ∃ j : L.Omitted, L.omittedDegree j = L.minOmittedDegree := by
  refine ⟨⟨L.roundedUpCount, L.roundedUp_lt⟩, ?_⟩
  simp [minOmittedDegree, omittedDegree, omittedWeight, FrobergFour.Mixed.signedOmittedWeight]

theorem minOmittedDegree_add_relationShift {t : ℕ} (ht : t ≤ 2*n-2) (hn : 0 < n)
    (i : OddIndex L.Order) : t < L.minOmittedDegree + L.relationShifts i := by
  unfold relationShifts degrees
  cases hi : L.indexEquiv i with
  | inl j =>
    simp only [generatorDegree, Sum.elim_inl, minOmittedDegree]
    have hj := L.retainedDegree_lt j
    omega
  | inr j =>
    simp only [generatorDegree, Sum.elim_inr]
    have hj := L.omittedDegree_le_min_add_one j
    have he := L.generatorDegree_le (Sum.inr j)
    change L.omittedDegree j ≤ 2 * n at he
    omega

theorem extra_degree_bound {t : ℕ} (ht : t ≤ 2*n-2) (hn : 0 < n)
    {i : Fin r} (hi : i.val ∉ L.retained) : t - d i.val < L.minOmittedDegree := by
  have h := L.extra_bound i.val i.isLt hi
  unfold minOmittedDegree
  omega

/-- The degree assumptions of Lemma B.1 follow from the signed shift. -/
theorem deformation_bounds {t : ℕ} (hn : n = pfaffianHalf t + 1) :
    2*n-3 ≤ t ∧ 2*n-4 < 2*L.minOmittedDegree ∧
      (∀ i, t < L.minOmittedDegree + L.relationShifts i) ∧
      ∀ i : Fin r, i.val ∉ L.retained → t - d i.val < L.minOmittedDegree := by
  obtain ⟨h₁,h₂⟩ := pfaffianHalf_bounds t
  have hn' : 0 < n := by omega
  have ht : t ≤ 2*n-2 := by omega
  exact ⟨by omega, by unfold minOmittedDegree; omega,
    L.minOmittedDegree_add_relationShift ht hn', fun _ hi => L.extra_degree_bound ht hn' hi⟩

/-- The difference of the shift sums in the rectangular presentation.
Together with its three extra columns this is the numerical input for the
last Buchsbaum–Rim shift. -/
theorem cross_shift_sum :
    (∑ i : L.Retained, ((2 * n - d i.val : ℕ) : ℤ)) -
      (∑ j : L.Omitted, (L.omittedDegree j : ℤ)) = 4 * (n : ℤ) := by
  have hret (i : L.Retained) :
      ((2*n-d i.val : ℕ) : ℤ) = (n : ℤ) + ((n : ℤ)-d i.val) := by
    have := L.retainedDegree_lt i
    omega
  have hom (j : L.Omitted) : (L.omittedDegree j : ℤ) = (n : ℤ) + L.omittedWeight j := by
    simp [omittedDegree]
  simp only [hret, hom, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, Fintype.card_coe, Fintype.card_fin, L.retained_card, Nat.cast_add,
    Nat.cast_ofNat]
  rw [L.sum_retained_weight, L.sum_omitted_weight]
  change (↑L.omittedCount + 3) * (n : ℤ) + (∑ i ∈ L.retained, ((n : ℤ) - d i)) -
    (↑L.omittedCount * (n : ℤ) + ∑ j ∈ Finset.range L.omittedCount,
      (FrobergFour.Mixed.signedOmittedWeight L.lowerWeight L.roundedUpCount j : ℤ)) = _
  calc
    _ = 3 * (n : ℤ) +
      ((∑ i ∈ L.retained, ((n : ℤ) - d i)) -
        ∑ j ∈ Finset.range L.omittedCount,
          (FrobergFour.Mixed.signedOmittedWeight L.lowerWeight L.roundedUpCount j : ℤ)) := by ring
    _ = _ := by rw [L.total_weight]; ring

theorem cross_last_shift_le :
    (∑ i : L.Retained, ((2 * n - d i.val : ℕ) : ℤ)) -
        (∑ j : L.Omitted, (L.omittedDegree j : ℤ)) - 2 * (L.minOmittedDegree : ℤ) ≤
      2 * (n : ℤ) := by
  rw [L.cross_shift_sum]
  unfold minOmittedDegree
  omega


section Matrix

variable {K : Type*} [Field K] {v : ℕ}

open PfaffianHomogeneity FrobergFour.Pfaffian FrobergFour.PfaffianResolution

/-- The signed block matrix with retained block `A` and omitted-by-retained
block `C`. Its omitted-by-omitted block is zero. -/
def matrix (A : Matrix L.Retained L.Retained (Poly K v))
    (C : Matrix L.Omitted L.Retained (Poly K v)) :
    Matrix (OddIndex L.Order) (OddIndex L.Order) (Poly K v) :=
  (Matrix.fromBlocks A (-C.transpose) C 0).submatrix L.indexEquiv L.indexEquiv

theorem matrix_skew
    (A : Matrix L.Retained L.Retained (Poly K v))
    (C : Matrix L.Omitted L.Retained (Poly K v))
    (hA : ∀ i j, A i j = -A j i) :
    ∀ i j, L.matrix A C i j = -L.matrix A C j i := by
  intro i j
  simp only [matrix, Matrix.submatrix_apply]
  cases L.indexEquiv i <;> cases L.indexEquiv j <;>
    simp only [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
      Matrix.fromBlocks_apply₂₂, Matrix.neg_apply, Matrix.transpose_apply, Matrix.zero_apply,
      neg_neg, neg_zero]
  exact hA _ _

theorem matrix_weightedDegree (A : Matrix L.Retained L.Retained (Poly K v))
    (C : Matrix L.Omitted L.Retained (Poly K v))
    (hA : ∀ i j, (A i j).IsHomogeneous (L.retainedEntryDegree i j))
    (hC : ∀ i j, (C i j).IsHomogeneous (L.crossEntryDegree i j)) :
    ∀ i j, WeightedDegree 1 (L.matrix A C i j)
      (L.weight (L.indexEquiv i) + L.weight (L.indexEquiv j)) := by
  intro i j
  simp only [matrix, Matrix.submatrix_apply]
  cases L.indexEquiv i with
  | inl a =>
    cases L.indexEquiv j with
    | inl b =>
      refine Or.inr ⟨L.retainedEntryDegree a b, hA _ _, ?_⟩
      simp only [weight, Sum.elim_inl, one_mul, retainedEntryDegree]
      have ha := L.retainedDegree_lt a
      have hb := L.retainedDegree_lt b
      omega
    | inr b =>
      refine Or.inr ⟨L.crossEntryDegree b a, (hC b a).neg, ?_⟩
      simp only [weight, Sum.elim_inl, Sum.elim_inr, one_mul, crossEntryDegree]
      have hc : (d a.val : ℤ) + L.omittedWeight b < n :=
        L.cross_positive a.val a.property b.val b.isLt
      omega
  | inr a =>
    cases L.indexEquiv j with
    | inl b =>
      refine Or.inr ⟨L.crossEntryDegree a b, hC _ _, ?_⟩
      simp only [weight, Sum.elim_inl, Sum.elim_inr, one_mul, crossEntryDegree]
      have hc : (d b.val : ℤ) + L.omittedWeight a < n :=
        L.cross_positive b.val b.property a.val a.isLt
      omega
    | inr b => exact Or.inl (by simp)

theorem matrix_hasShifts (A : Matrix L.Retained L.Retained (Poly K v))
    (C : Matrix L.Omitted L.Retained (Poly K v))
    (hA : ∀ i j, (A i j).IsHomogeneous (L.retainedEntryDegree i j))
    (hC : ∀ i j, (C i j).IsHomogeneous (L.crossEntryDegree i j)) :
    MatrixHasShifts (L.matrix A C) L.degrees L.relationShifts := by
  intro i j
  rcases L.matrix_weightedDegree A C hA hC i j with hzero | ⟨e, he, hw⟩
  · rw [hzero]
    exact Submodule.zero_mem _
  · have hi := L.weight_eq_shift (L.indexEquiv i)
    have hj := L.weight_eq_shift (L.indexEquiv j)
    change (n : ℤ) - L.weight (L.indexEquiv i) = (L.degrees i : ℤ) at hi
    change (n : ℤ) - L.weight (L.indexEquiv j) = (L.degrees j : ℤ) at hj
    have hle := L.degrees_le j
    unfold relationShifts
    have hsh : L.degrees i ≤ 2*n - L.degrees j := by omega
    have heq : 2*n - L.degrees j - L.degrees i = e := by omega
    unfold Multipliers
    rw [ite_eq_left hsh, heq]
    exact he

variable [CharZero K]

theorem maximalPfaffians_homogeneous (A : Matrix L.Retained L.Retained (Poly K v))
    (C : Matrix L.Omitted L.Retained (Poly K v))
    (hskew : ∀ i j, A i j = -A j i)
    (hA : ∀ i j, (A i j).IsHomogeneous (L.retainedEntryDegree i j))
    (hC : ∀ i j, (C i j).IsHomogeneous (L.crossEntryDegree i j))
    (i : OddIndex L.Order) :
    (signedMaximalPfaffians (Poly K v) L.Order (L.matrix A C) i).IsHomogeneous (L.degrees i) := by
  apply signedLayout_maximalPfaffian (n : ℤ) (fun j => L.weight (L.indexEquiv j)) L.degrees
  · have h := Fintype.sum_equiv L.indexEquiv (fun j => L.weight (L.indexEquiv j)) L.weight
      (fun _ => rfl)
    exact h.trans L.sum_weights
  · exact fun j => L.weight_eq_shift (L.indexEquiv j)
  · exact L.matrix_skew A C hskew
  · exact L.matrix_weightedDegree A C hA hC

omit [CharZero K] in
theorem cross_hasShifts (C : Matrix L.Omitted L.Retained (Poly K v))
    (hC : ∀ j i, (C j i).IsHomogeneous (L.crossEntryDegree j i)) :
    MatrixHasShifts C L.omittedDegree (fun i => 2*n - d i.val) := by
  intro j i
  have hc : (d i.val : ℤ) + L.omittedWeight j < n :=
    L.cross_positive i.val i.property j.val j.isLt
  have hle : L.omittedDegree j ≤ 2*n - d i.val := by
    unfold omittedDegree
    omega
  have hshift : 2*n - d i.val - L.omittedDegree j = L.crossEntryDegree j i := by
    unfold omittedDegree crossEntryDegree
    omega
  unfold Multipliers
  rw [ite_eq_left hle, hshift]
  exact hC j i

omit [CharZero K] in
/-- Surjectivity of the signed rectangular map supplies all omitted rows
of the homogeneous Pfaffian presentation. -/
theorem projectedRelation_surjective
    (A : Matrix L.Retained L.Retained (Poly K v))
    (C : Matrix L.Omitted L.Retained (Poly K v))
    (hA : ∀ i j, (A i j).IsHomogeneous (L.retainedEntryDegree i j))
    (hC : ∀ j i, (C j i).IsHomogeneous (L.crossEntryDegree j i))
    (t : ℕ)
    (hsurj : Function.Surjective (shiftedMatrixMap C L.omittedDegree
      (fun i => 2*n - d i.val) t)) :
    Function.Surjective ((shiftedProjection L.degrees t L.omittedSet).comp
      (shiftedMatrixMap (L.matrix A C) L.degrees L.relationShifts t)) := by
  intro y
  let b : ShiftedForms K v L.omittedDegree t := fun j =>
    ⟨(y (L.omittedEquiv j)).val, by
      have hb := (y (L.omittedEquiv j)).property
      change (y (L.omittedEquiv j)).val ∈
        Multipliers K v (L.degrees (L.omittedEquiv j).val) t at hb
      rw [L.degrees_omittedEquiv] at hb
      exact hb⟩
  obtain ⟨x, hx⟩ := hsurj b
  let z : ShiftedForms K v L.relationShifts t := fun i =>
    ⟨Sum.elim (fun j => (x j).val) (fun _ => 0) (L.indexEquiv i), by
      unfold relationShifts degrees
      cases h : L.indexEquiv i with
      | inl j => exact (x j).property
      | inr j => exact Submodule.zero_mem _⟩
  refine ⟨z, ?_⟩
  funext i
  let j := L.omittedEquiv.symm i
  have hj : L.omittedEquiv j = i := L.omittedEquiv.apply_symm_apply i
  rw [← hj]
  apply Subtype.ext
  rw [LinearMap.comp_apply, shiftedProjection_apply]
  have hv := congrFun (shiftedMatrixMap_val (L.matrix_hasShifts A C hA hC) t z)
    (L.omittedEquiv j).val
  have hz : ((fun i => (z i).val) ∘ L.indexEquiv.symm) ∘ Sum.inl = (fun i => (x i).val) := by
    funext i
    simp [z]
  rw [Matrix.mulVecLin_apply, matrix, Matrix.submatrix_mulVec_equiv,
    Matrix.fromBlocks_mulVec, hz, Matrix.zero_mulVec] at hv
  simp only [Function.comp_apply, indexEquiv_omittedEquiv, Sum.elim_inr, add_zero] at hv
  have hc := congrFun (shiftedMatrixMap_val (L.cross_hasShifts C hC) t x) j
  rw [hx, Matrix.mulVecLin_apply] at hc
  exact hv.trans hc.symm

/-- In the signed specialization the additional prescribed forms are zero.
The degreewise span of retained Pfaffians equals the full Pfaffian ideal
once the rectangular block spans the omitted rows in that degree. -/
theorem degree_mem_iff_retained_of_projected_surjective
    (A : Matrix L.Retained L.Retained (Poly K v))
    (C : Matrix L.Omitted L.Retained (Poly K v))
    (hskew : ∀ i j, A i j = -A j i)
    (hA : ∀ i j, (A i j).IsHomogeneous (L.retainedEntryDegree i j))
    (hC : ∀ j i, (C j i).IsHomogeneous (L.crossEntryDegree j i))
    {x y z : Poly K v} (hreg : RingTheory.Sequence.IsWeaklyRegular (Poly K v) [x,y,z])
    (hx : x ∈ maximalPfaffianIdeal (Poly K v) L.Order (L.matrix A C))
    (hy : y ∈ maximalPfaffianIdeal (Poly K v) L.Order (L.matrix A C))
    (hz : z ∈ maximalPfaffianIdeal (Poly K v) L.Order (L.matrix A C))
    (t : ℕ)
    (hsurj : Function.Surjective (shiftedMatrixMap C L.omittedDegree
      (fun i => 2*n - d i.val) t))
    (p : Forms K v t) :
    p.val ∈ maximalPfaffianIdeal (Poly K v) L.Order (L.matrix A C) ↔
      p.val ∈ Ideal.span (Set.range (fun i : L.Retained =>
        signedMaximalPfaffians (Poly K v) L.Order (L.matrix A C) (L.retainedEquiv i).val)) := by
  let B := L.matrix A C
  have hp : ∀ i, (signedMaximalPfaffians (Poly K v) L.Order B i).IsHomogeneous (L.degrees i) :=
    L.maximalPfaffians_homogeneous A C hskew hA hC
  have hP : MatrixHasShifts (0 : Matrix (OddIndex L.Order) (Fin 0) (Poly K v))
      L.degrees (fun _ => 0) := fun _ j => j.elim0
  have hmem := weightedPfaffian_degree_eq_of_augmented_span B
    (L.matrix_skew A C hskew) L.degrees (2*n) t L.degrees_le hp (L.matrix_hasShifts A C hA hC)
    hreg hx hy hz L.omittedSet (fun _ : Fin 0 => 0) 0 hP (by
      change ((shiftedProjection L.degrees t L.omittedSet).comp
        (shiftedMatrixMap (L.matrix A C) L.degrees L.relationShifts t)).range ⊔ _ = ⊤
      rw [LinearMap.range_eq_top.mpr (L.projectedRelation_surjective A C hA hC t hsurj),
        top_sup_eq]) p
  have he :
      Set.range (fun i : (L.omittedSetᶜ : Set (OddIndex L.Order)) => (pfaffianForms B L.degrees hp i.val).val) ∪
        Set.range (fun i : Fin 0 => (pfaffianCombination (pfaffianForms B L.degrees hp) 0 hP i).val) =
      Set.range (fun i : L.Retained => signedMaximalPfaffians (Poly K v) L.Order B (L.retainedEquiv i).val) := by
    ext f
    constructor
    · rintro (⟨i,rfl⟩ | ⟨i,hi⟩)
      · refine ⟨L.retainedEquiv.symm i, ?_⟩
        change signedMaximalPfaffians (Poly K v) L.Order B
          (L.retainedEquiv (L.retainedEquiv.symm i)).val =
          signedMaximalPfaffians (Poly K v) L.Order B i.val
        rw [L.retainedEquiv.apply_symm_apply]
      · exact i.elim0
    · rintro ⟨i,rfl⟩
      exact Or.inl ⟨L.retainedEquiv i,rfl⟩
  rw [he] at hmem
  exact hmem

/-- The specialized tuple in the original order of the prescribed degrees.
A retained row supplies its Pfaffian and each extra equation is zero. -/
def specialize (A : Matrix L.Retained L.Retained (Poly K v))
    (C : Matrix L.Omitted L.Retained (Poly K v))
    (hskew : ∀ i j, A i j = -A j i)
    (hA : ∀ i j, (A i j).IsHomogeneous (L.retainedEntryDegree i j))
    (hC : ∀ j i, (C j i).IsHomogeneous (L.crossEntryDegree j i))
    (i : Fin r) : Forms K v (d i.val) :=
  if hi : i.val ∈ L.retained then
    ⟨signedMaximalPfaffians (Poly K v) L.Order (L.matrix A C) (L.retainedEquiv ⟨i.val,hi⟩).val, by
      rw [mem_homogeneousSubmodule]
      simpa only [degrees_retainedEquiv] using
        L.maximalPfaffians_homogeneous A C hskew hA hC (L.retainedEquiv ⟨i.val,hi⟩).val⟩
  else 0

theorem specialize_retainedCase (A : Matrix L.Retained L.Retained (Poly K v))
    (C : Matrix L.Omitted L.Retained (Poly K v))
    (hskew : ∀ i j, A i j = -A j i)
    (hA : ∀ i j, (A i j).IsHomogeneous (L.retainedEntryDegree i j))
    (hC : ∀ j i, (C j i).IsHomogeneous (L.crossEntryDegree j i))
    (i : L.Retained) :
    (L.specialize A C hskew hA hC (L.retainedIndex i)).val =
      signedMaximalPfaffians (Poly K v) L.Order (L.matrix A C) (L.retainedEquiv i).val := by
  unfold specialize
  rw [dite_eq_left (show (L.retainedIndex i).val ∈ L.retained from i.property)]
  rfl

theorem specialize_extraCase (A : Matrix L.Retained L.Retained (Poly K v))
    (C : Matrix L.Omitted L.Retained (Poly K v))
    (hskew : ∀ i j, A i j = -A j i)
    (hA : ∀ i j, (A i j).IsHomogeneous (L.retainedEntryDegree i j))
    (hC : ∀ j i, (C j i).IsHomogeneous (L.crossEntryDegree j i))
    (i : Fin r) (hi : i.val ∉ L.retained) :
    L.specialize A C hskew hA hC i = 0 :=
  dite_eq_right hi

theorem degreeIdeal_specialize (A : Matrix L.Retained L.Retained (Poly K v))
    (C : Matrix L.Omitted L.Retained (Poly K v))
    (hskew : ∀ i j, A i j = -A j i)
    (hA : ∀ i j, (A i j).IsHomogeneous (L.retainedEntryDegree i j))
    (hC : ∀ j i, (C j i).IsHomogeneous (L.crossEntryDegree j i)) :
    degreeIdeal K v (fun i : Fin r => d i.val) (L.specialize A C hskew hA hC) =
      Ideal.span (Set.range (fun i : L.Retained =>
        signedMaximalPfaffians (Poly K v) L.Order (L.matrix A C) (L.retainedEquiv i).val)) := by
  apply le_antisymm <;> apply Ideal.span_le.mpr
  · rintro p ⟨i,rfl⟩
    change (L.specialize A C hskew hA hC i).val ∈ _
    by_cases hi : i.val ∈ L.retained
    · have he : L.retainedIndex ⟨i.val,hi⟩ = i := Fin.ext rfl
      rw [← he, L.specialize_retainedCase]
      exact Ideal.subset_span ⟨⟨i.val,hi⟩,rfl⟩
    · rw [L.specialize_extraCase A C hskew hA hC i hi, Submodule.coe_zero]
      exact Ideal.zero_mem _
  · rintro p ⟨i,rfl⟩
    change signedMaximalPfaffians (Poly K v) L.Order (L.matrix A C) (L.retainedEquiv i).val ∈ _
    rw [← L.specialize_retainedCase A C hskew hA hC]
    exact Ideal.subset_span ⟨L.retainedIndex i,rfl⟩

end Matrix
end SignedPfaffianLayout
end FrobergFourMixed

module

public import FrobergFour.Mixed.PfaffianSignedCross

/-! The rectangular presentation on the auxiliary coordinates in the
rank-three section construction. -/

@[expose] public section

noncomputable section

namespace FrobergFourMixed

open MvPolynomial
open scoped BigOperators

namespace RankThree

variable {ι J : Type*} [Fintype ι] [Fintype J]

/-- In four variables, a homogeneous matrix with three more columns than rows
has a surjective degree-`q` specialization when the sum of the positive column
degrees is at most `q + 3`. -/
theorem rectangular_generates [Nonempty ι] [DecidableEq J] (b : J → ℕ) (q : ℕ)
    (hcard : Fintype.card J = Fintype.card ι + 3) (hb : ∀ j, 1 ≤ b j)
    (htotal : (∑ j, b j) ≤ q + 3) :
    CrossBlock.Generates 4 (fun _ : ι => 0) b q := by
  exact CrossBlock.generates_of_weights (fun _ : ι => 0) (fun _ => by decide)
    ⟨Classical.choice inferInstance, rfl⟩ 4 q b (by decide)
    (by rw [hcard]) hb (by simpa using htotal)

section SelectedColumns

variable {L : Type*}

/-- The coefficients in the selected columns are distinct coefficients of the
full matrix, indexed by the same monomials. -/
def selectedColumnCoefficients (w : L → ℕ) (select : J ↪ L) :
    CrossBlock.CrossCoeffIndex 4 (fun _ : ι => 0) (w ∘ select) ↪
      CrossBlock.CrossCoeffIndex 4 (fun _ : ι => 0) w where
  toFun x := ⟨(x.1.1, select x.1.2), x.2⟩
  inj' := by
    intro x y h
    obtain ⟨⟨i, j⟩, m⟩ := x
    obtain ⟨⟨i', j'⟩, m'⟩ := y
    have hi : i = i' := congrArg (fun x => x.1.1) h
    have hj : j = j' := select.injective (congrArg (fun x => x.1.2) h)
    subst i'
    subst j'
    injection h
    congr

variable {σ : Type*}

omit [Fintype ι] [Fintype J] in
theorem embeddedUniversalCross_select_columns (w : L → ℕ) (select : J ↪ L)
    (e : CrossBlock.CrossCoeffIndex 4 (fun _ : ι => 0) w ↪ σ) :
    CrossBlock.embeddedUniversalCross ((selectedColumnCoefficients w select).trans e) =
      (CrossBlock.embeddedUniversalCross e).submatrix id select := by
  classical
  ext i j
  simp [CrossBlock.embeddedUniversalCross, CrossBlock.universalCross, selectedColumnCoefficients]

end SelectedColumns

variable {K : Type*} [Field K] {n p t : ℕ}
variable {ρ : Type*} [Fintype ρ]

/-- If the projected relations and added equations span the auxiliary coordinates
in their common cofactor degree, then every degree-`t` element of the original
section ideal lies in the prescribed ideal. The columns used for spanning can be
any subset of the relations and added equations. -/
theorem degree_mem_of_auxiliary_surjective (I : Ideal (Poly K n)) {d : ρ → ℕ}
    (f : (i : ρ) → Forms K n (d i)) (g : ι → Forms K n p)
    {b : J → ℕ} {M : Matrix ι J (Poly K n)}
    (hM : MatrixHasShifts M (fun _ => 0) b)
    (hf : ∀ i, (f i).val ∈ I)
    (hcols : ∀ j, (∑ a, M a j * (g a).val) ∈ I)
    (hsurj : Function.Surjective (shiftedMatrixMap M (fun _ => 0) b (t - p)))
    (w : Forms K n t)
    (hw : w.val ∈ Ideal.span (Set.range (fun i => (f i).val) ∪
      Set.range (fun a => (g a).val))) : w.val ∈ I := by
  classical
  let z : ρ ⊕ ι → Poly K n := Sum.elim (fun i => (f i).val) (fun a => (g a).val)
  have hz : ∀ i, (z i).IsHomogeneous (Sum.elim d (fun _ : ι => p) i) := by
    intro i
    cases i with
    | inl i => exact (f i).property
    | inr i => exact (g i).property
  have hrange : Set.range z = Set.range (fun i => (f i).val) ∪
      Set.range (fun a => (g a).val) := by
    ext x
    constructor
    · rintro ⟨i, rfl⟩
      cases i with
      | inl i => exact Or.inl ⟨i, rfl⟩
      | inr a => exact Or.inr ⟨a, rfl⟩
    · rintro (⟨i, rfl⟩ | ⟨a, rfl⟩)
      · exact ⟨.inl i, rfl⟩
      · exact ⟨.inr a, rfl⟩
  rw [← hrange] at hw
  obtain ⟨u, hu⟩ := (formAsShifted_mem_range_iff hz w).mpr hw
  have he := congrFun (shiftedMatrixMap_val (tupleRow_hasShifts hz) t u) ()
  rw [hu, Matrix.mulVecLin_apply] at he
  change w.val = (∑ i : ρ ⊕ ι, z i * (u i).val) at he
  rw [Fintype.sum_sum_type] at he
  change w.val = (∑ i : ρ, (f i).val * (u (.inl i)).val) +
    (∑ a : ι, (g a).val * (u (.inr a)).val) at he
  rw [he]
  apply I.add_mem (Ideal.sum_mem _ (fun i _ => Ideal.mul_mem_right _ _ (hf i)))
  by_cases hpt : p ≤ t
  · let y : ShiftedForms K n (fun _ : ι => 0) (t - p) := fun a =>
      ⟨(u (.inr a)).val, by simpa [Multipliers, hpt] using (u (.inr a)).property⟩
    obtain ⟨x, hx⟩ := hsurj y
    have heq (a : ι) : (u (.inr a)).val = ∑ j, M a j * (x j).val := by
      have h := congrFun (shiftedMatrixMap_val hM (t - p) x) a
      rw [hx, Matrix.mulVecLin_apply] at h
      exact h
    simp_rw [heq, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Ideal.sum_mem
    intro j _
    have hsum : (∑ a, (g a).val * (M a j * (x j).val)) =
        (∑ a, M a j * (g a).val) * (x j).val := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl (fun _ _ => by ac_rfl)
    rw [hsum]
    exact Ideal.mul_mem_right _ _ (hcols j)
  · have hzero (a : ι) : (u (.inr a)).val = 0 := by
      simpa [Multipliers, hpt] using (u (.inr a)).property
    simp [hzero]

/-- Project a chosen set of the defining relations and prescribed extra equations
onto the auxiliary coordinates. If their degreewise matrix is onto, those
coordinates can be eliminated from the full section ideal in degree `t`. -/
theorem degree_mem_iff_of_projected_surjective {d : ρ → ℕ}
    (f : (i : ρ) → Forms K n (d i)) (g : ι → Forms K n p)
    {L T : Type*} (A₁ : Matrix ρ L (Poly K n))
    (A₂ : Matrix ι L (Poly K n)) (B : Matrix ι T (Poly K n))
    (hA : ∀ j, (∑ i, A₁ i j * (f i).val) + (∑ a, A₂ a j * (g a).val) = 0)
    (select : J → L ⊕ T) (b : J → ℕ)
    (hM : MatrixHasShifts (fun a j => Sum.elim (A₂ a) (B a) (select j))
      (fun _ => 0) b)
    (hsurj : Function.Surjective
      (shiftedMatrixMap (fun a j => Sum.elim (A₂ a) (B a) (select j)) (fun _ => 0)
        b (t - p))) (w : Forms K n t) :
    w.val ∈ Ideal.span (Set.range (fun i => (f i).val) ∪
      Set.range (fun j : T => ∑ a, B a j * (g a).val)) ↔
    w.val ∈ Ideal.span (Set.range (fun i => (f i).val) ∪
      Set.range (fun a => (g a).val)) := by
  classical
  let I := Ideal.span (Set.range (fun i => (f i).val) ∪
    Set.range (fun j : T => ∑ a, B a j * (g a).val))
  let Q := Ideal.span (Set.range (fun i => (f i).val) ∪
    Set.range (fun a => (g a).val))
  change w.val ∈ I ↔ w.val ∈ Q
  have hf (i : ρ) : (f i).val ∈ I := Ideal.subset_span (Or.inl ⟨i, rfl⟩)
  constructor
  · apply Ideal.span_le.mpr ?_
    rintro x (⟨i, rfl⟩ | ⟨j, rfl⟩)
    · exact Ideal.subset_span (Or.inl ⟨i, rfl⟩)
    · apply Ideal.sum_mem
      intro a _
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Or.inr ⟨a, rfl⟩))
  · apply degree_mem_of_auxiliary_surjective I f g hM hf _ hsurj w
    intro j
    cases h : select j with
    | inl j' =>
      simp only [Sum.elim_inl]
      rw [eq_neg_of_add_eq_zero_right (hA j')]
      exact I.neg_mem (Ideal.sum_mem _ (fun i _ => Ideal.mul_mem_left _ _ (hf i)))
    | inr j' =>
      simp only [Sum.elim_inr]
      exact Ideal.subset_span (Or.inr ⟨j', rfl⟩)

end RankThree

end FrobergFourMixed

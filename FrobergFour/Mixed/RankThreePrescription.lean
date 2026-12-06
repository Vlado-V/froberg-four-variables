module

public import FrobergFour.Mixed.RankThreeGenerationGeneric
public import FrobergFour.Mixed.RankThreeFamily
public import FrobergFour.Mixed.RankThreeRelationsSaturation

/-! # The prescribed forms from a rank-three kernel section

The auxiliary coordinates all have the middle degree. Retaining the low
coordinates and taking homogeneous multiples of the auxiliaries gives
the prescribed forms. The projected rectangular map eliminates the
auxiliaries in the target degree.
-/

@[expose] public section

noncomputable section

open scoped BigOperators Matrix

namespace FrobergFour.Mixed.RankThree

open Matrix MvPolynomial FrobergFourMixed FrobergFourMixed.RankThree
open FrobergFourMixed.PfaffianHomogeneity FrobergFour.PfaffianResolution

variable {K : Type*} [Field K] {b r : ℕ}
variable {ρ ι T J : Type*} [Fintype ρ] [Fintype ι] [Fintype T] [Fintype J]

/-- Replace the auxiliary section coordinates by their prescribed
combinations and keep the retained coordinates unchanged. -/
def rankThreePrescribedForms
    {d : Fin r → ℕ} {e : Fin (b + 3) → ℕ} (p : ℕ)
    (part : Fin (b + 3) ≃ ρ ⊕ ι) (pres : Fin r ≃ ρ ⊕ T)
    (f : (i : Fin (b + 3)) → Forms K 4 (e i))
    (C : Matrix ι T (Poly K 4))
    (hKeep : ∀ i, d (pres.symm (.inl i)) = e (part.symm (.inl i)))
    (hAux : ∀ a, e (part.symm (.inr a)) = p)
    (hp : ∀ j, p ≤ d (pres.symm (.inr j)))
    (hC : MatrixHasShifts C (fun _ => 0) (fun j => d (pres.symm (.inr j)) - p)) :
    (i : Fin r) → Forms K 4 (d i) := by
  intro i
  let q (v : ρ ⊕ T) : Poly K 4 :=
    Sum.elim (fun j => (f (part.symm (.inl j))).val)
      (fun j => ∑ a, C a j * (f (part.symm (.inr a))).val) v
  refine ⟨q (pres i), ?_⟩
  obtain ⟨v, rfl⟩ := pres.symm.surjective i
  rw [Equiv.apply_symm_apply]
  cases v with
  | inl j =>
    change (f (part.symm (.inl j))).val.IsHomogeneous (d (pres.symm (.inl j)))
    rw [hKeep]
    exact (f _).property
  | inr j =>
    change (∑ a, C a j * (f (part.symm (.inr a))).val) ∈ Forms K 4 _
    apply Submodule.sum_mem
    intro a _
    have hdeg : (C a j).IsHomogeneous (d (pres.symm (.inr j)) - p) := by
      simpa only [Multipliers, zero_le, ite_true, Nat.sub_zero, mem_homogeneousSubmodule] using hC a j
    have hg : (f (part.symm (.inr a))).val.IsHomogeneous p :=
      hAux a ▸ (f (part.symm (.inr a))).property
    simpa only [Nat.sub_add_cancel (hp j), mem_homogeneousSubmodule] using hdeg.mul hg

omit [Fintype ρ] [Fintype T] in
@[simp] theorem rankThreePrescribedForms_inl
    {d : Fin r → ℕ} {e : Fin (b + 3) → ℕ} (p : ℕ)
    (part : Fin (b + 3) ≃ ρ ⊕ ι) (pres : Fin r ≃ ρ ⊕ T)
    (f : (i : Fin (b + 3)) → Forms K 4 (e i)) (C : Matrix ι T (Poly K 4))
    (hKeep hAux hp hC) (i : ρ) :
    (rankThreePrescribedForms (d := d) p part pres f C hKeep hAux hp hC (pres.symm (.inl i))).val =
      (f (part.symm (.inl i))).val := by
  simp [rankThreePrescribedForms]

omit [Fintype ρ] [Fintype T] in
@[simp] theorem rankThreePrescribedForms_inr
    {d : Fin r → ℕ} {e : Fin (b + 3) → ℕ} (p : ℕ)
    (part : Fin (b + 3) ≃ ρ ⊕ ι) (pres : Fin r ≃ ρ ⊕ T)
    (f : (i : Fin (b + 3)) → Forms K 4 (e i)) (C : Matrix ι T (Poly K 4))
    (hKeep hAux hp hC) (j : T) :
    (rankThreePrescribedForms (d := d) p part pres f C hKeep hAux hp hC (pres.symm (.inr j))).val =
      ∑ a, C a j * (f (part.symm (.inr a))).val := by
  simp [rankThreePrescribedForms]

omit [Fintype ρ] [Fintype T] in
theorem rankThreePrescribedForms_ideal_le
    {d : Fin r → ℕ} {e : Fin (b + 3) → ℕ} (p : ℕ)
    (part : Fin (b + 3) ≃ ρ ⊕ ι) (pres : Fin r ≃ ρ ⊕ T)
    (f : (i : Fin (b + 3)) → Forms K 4 (e i)) (C : Matrix ι T (Poly K 4))
    (hKeep hAux hp hC) :
    degreeIdeal K 4 d (rankThreePrescribedForms (d := d) p part pres f C hKeep hAux hp hC) ≤
      degreeIdeal K 4 e f := by
  apply Ideal.span_le.mpr
  rintro _ ⟨i, rfl⟩
  change (rankThreePrescribedForms (d := d) p part pres f C hKeep hAux hp hC i).val ∈
    degreeIdeal K 4 e f
  obtain ⟨v, rfl⟩ := pres.symm.surjective i
  cases v with
  | inl j =>
    rw [rankThreePrescribedForms_inl]
    exact Ideal.subset_span ⟨_, rfl⟩
  | inr j =>
    rw [rankThreePrescribedForms_inr]
    exact Ideal.sum_mem _ (fun a _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨_, rfl⟩))

omit [Fintype T] in
/-- The projected form relations eliminate the auxiliary coordinates in
degree t, and hence the prescribed and section ideals agree there. -/
theorem rankThreePrescribedForms_mem_iff
    {d : Fin r → ℕ} {e : Fin (b + 3) → ℕ} (p t : ℕ)
    (part : Fin (b + 3) ≃ ρ ⊕ ι) (pres : Fin r ≃ ρ ⊕ T)
    (f : (i : Fin (b + 3)) → Forms K 4 (e i)) (C : Matrix ι T (Poly K 4))
    (hKeep : ∀ i, d (pres.symm (.inl i)) = e (part.symm (.inl i)))
    (hAux hp hC)
    (A : Matrix (Fin b) (Fin (b + 3)) (Poly K 4))
    (hA : A.mulVec (fun i => (f i).val) = 0)
    (select : J → Fin b ⊕ T) (w : J → ℕ)
    (hM : MatrixHasShifts (fun a j => Sum.elim (fun k => A k (part.symm (.inr a))) (C a) (select j))
      (fun _ => 0) w)
    (hSurj : Function.Surjective (shiftedMatrixMap
      (fun a j => Sum.elim (fun k => A k (part.symm (.inr a))) (C a) (select j))
      (fun _ => 0) w (t - p))) (v : Forms K 4 t) :
    v.val ∈ degreeIdeal K 4 d (rankThreePrescribedForms (d := d) p part pres f C hKeep hAux hp hC) ↔
      v.val ∈ degreeIdeal K 4 e f := by
  classical
  let g (a : ι) : Forms K 4 p :=
    ⟨(f (part.symm (.inr a))).val, hAux a ▸ (f (part.symm (.inr a))).property⟩
  let low (i : ρ) := f (part.symm (.inl i))
  let F := rankThreePrescribedForms (d := d) p part pres f C hKeep hAux hp hC
  have hI : degreeIdeal K 4 d F = Ideal.span
      (Set.range (fun i => (low i).val) ∪ Set.range (fun j => ∑ a, C a j * (g a).val)) := by
    unfold degreeIdeal
    congr 1
    ext x
    constructor
    · rintro ⟨i, rfl⟩
      obtain ⟨v', rfl⟩ := pres.symm.surjective i
      cases v' with
      | inl i =>
        exact Or.inl ⟨i, (rankThreePrescribedForms_inl p part pres f C hKeep hAux hp hC i).symm⟩
      | inr j =>
        exact Or.inr ⟨j, (rankThreePrescribedForms_inr p part pres f C hKeep hAux hp hC j).symm⟩
    · rintro (⟨i, rfl⟩ | ⟨j, rfl⟩)
      · exact ⟨pres.symm (.inl i), rankThreePrescribedForms_inl p part pres f C hKeep hAux hp hC i⟩
      · exact ⟨pres.symm (.inr j), rankThreePrescribedForms_inr p part pres f C hKeep hAux hp hC j⟩
  have hJ : degreeIdeal K 4 e f = Ideal.span
      (Set.range (fun i => (low i).val) ∪ Set.range (fun a => (g a).val)) := by
    unfold degreeIdeal
    congr 1
    ext x
    constructor
    · rintro ⟨i, rfl⟩
      obtain ⟨v', rfl⟩ := part.symm.surjective i
      cases v'
      · exact Or.inl ⟨_, rfl⟩
      · exact Or.inr ⟨_, rfl⟩
    · rintro (⟨i, rfl⟩ | ⟨a, rfl⟩)
      · exact ⟨part.symm (.inl i), rfl⟩
      · exact ⟨part.symm (.inr a), rfl⟩
  have hRow j : (∑ i, A j (part.symm (.inl i)) * (low i).val) +
        (∑ a, A j (part.symm (.inr a)) * (g a).val) = 0 := by
    have h := congrFun hA j
    change (∑ i, A j i * (f i).val) = 0 at h
    rw [← Fintype.sum_equiv part.symm (fun x => A j (part.symm x) * (f (part.symm x)).val)
      _ (fun _ => rfl), Fintype.sum_sum_type] at h
    exact h
  change v.val ∈ degreeIdeal K 4 d F ↔ _
  rw [hI, hJ]
  exact degree_mem_iff_of_projected_surjective low g
    (fun i j => A j (part.symm (.inl i))) (fun a j => A j (part.symm (.inr a))) C
    hRow select w hM hSurj v

omit [Fintype ρ] [Fintype T] in
/-- In the absence of auxiliary coordinates, the retained forms already
generate the full section ideal. -/
theorem rankThreePrescribedForms_ideal_eq_of_isEmpty [IsEmpty ι]
    {d : Fin r → ℕ} {e : Fin (b + 3) → ℕ} (p : ℕ)
    (part : Fin (b + 3) ≃ ρ ⊕ ι) (pres : Fin r ≃ ρ ⊕ T)
    (f : (i : Fin (b + 3)) → Forms K 4 (e i)) (C : Matrix ι T (Poly K 4))
    (hKeep hAux hp hC) :
    degreeIdeal K 4 d (rankThreePrescribedForms (d := d) p part pres f C hKeep hAux hp hC) =
      degreeIdeal K 4 e f := by
  apply le_antisymm (rankThreePrescribedForms_ideal_le p part pres f C hKeep hAux hp hC)
  apply Ideal.span_le.mpr
  rintro _ ⟨i, rfl⟩
  obtain ⟨v, rfl⟩ := part.symm.surjective i
  cases v with
  | inl j =>
    exact Ideal.subset_span ⟨pres.symm (.inl j),
      rankThreePrescribedForms_inl (d := d) p part pres f C hKeep hAux hp hC j⟩
  | inr j => exact isEmptyElim j

/-- Parameter indices of the independent replacement matrix. -/
abbrev ReplacementCoefficients (ι : Type*) (w : T → ℕ) :=
  CrossBlock.CrossCoeffIndex 4 (fun _ : ι => 0) w

/-- The independent replacement forms use the last summand of the common
parameter field of the rank-three construction. -/
def bundleReplacementMatrix (N : ℕ) (e : Fin (b + 3) → ℕ) (s : Fin b → ℕ)
    (ι : Type*) (w : T → ℕ) :
    Matrix ι T (Poly (BundleParameterField 4 N e s (ReplacementCoefficients ι w)) 4) :=
  (CrossBlock.embeddedUniversalCross (v := 4) (a := fun _ : ι => 0) (b := w)
    (fun x => Sum.inr (Sum.inr x))).map
      (MvPolynomial.map (bundleCoefficientMap 4 N e s (ReplacementCoefficients ι w)))

omit [Fintype T] in
theorem bundleReplacementMatrix_hasShifts (N : ℕ) (e : Fin (b + 3) → ℕ) (s : Fin b → ℕ)
    (ι : Type*) (w : T → ℕ) :
    MatrixHasShifts (bundleReplacementMatrix N e s ι w) (fun _ => 0) w :=
  CrossBlock.embeddedUniversalCross_hasShifts _ _

omit [Fintype T] in
/-- The projected universal matrix and the universal replacement columns
give the prescribed surjection when the selected shifts meet their degree
budget. -/
theorem bundleProjectedMatrix_surjective [DecidableEq J] [Nonempty ι]
    (N : ℕ) (e : Fin (b + 3) → ℕ) (s : Fin b → ℕ) (w : T → ℕ)
    (aux : ι ↪ Fin (b + 3)) (hs : ∀ j, s j = N) (haux : ∀ i, N - e (aux i) = 1)
    (select : J ↪ Fin b ⊕ T) (q : ℕ) (hcard : Fintype.card J = Fintype.card ι + 3)
    (hb : ∀ j, 1 ≤ Sum.elim (fun _ : Fin b => 1) w (select j))
    (htotal : (∑ j, Sum.elim (fun _ : Fin b => 1) w (select j)) ≤ q + 3) :
    let A := universalBundleMap 4 N e s (ReplacementCoefficients ι w)
    let C := bundleReplacementMatrix N e s ι w
    let M : Matrix ι J _ := fun a j => Sum.elim (fun k => A k (aux a)) (C a) (select j)
    let b' := Sum.elim (fun _ : Fin b => 1) w ∘ select
    MatrixHasShifts M (fun _ => 0) b' ∧
      Function.Surjective (shiftedMatrixMap M (fun _ => 0) b' q) := by
  intro A C M w'
  let σ := ReplacementCoefficients ι w
  have h := generic_auxiliary_columns_surjective_of_zero_rows
    (bundleCoefficientMap 4 N e s σ) (bundleCoefficientMap_injective 4 N e s σ)
    (fun j => N - s j) (fun j => by rw [hs, Nat.sub_self]) (fun i => N - e i) w aux haux
    (Function.Embedding.inr :
      BundleMapCoefficients 4 N e s ⊕ σ ↪ BundleParameters 4 N e s σ)
    select q hcard hb htotal
  have hm : (Matrix.fromCols (A.transpose.submatrix aux id) C).submatrix id select = M := by
    apply Matrix.ext
    intro a j
    cases he : select j with
    | inl k =>
      change (Matrix.fromCols (A.transpose.submatrix aux id) C) a (select j) =
        Sum.elim (fun k => A k (aux a)) (C a) (select j)
      rw [he]
      rfl
    | inr k =>
      change (Matrix.fromCols (A.transpose.submatrix aux id) C) a (select j) =
        Sum.elim (fun k => A k (aux a)) (C a) (select j)
      rw [he]
      rfl
  change MatrixHasShifts _ _ _ ∧ Function.Surjective (shiftedMatrixMap _ _ _ _) at h
  change (MatrixHasShifts ((Matrix.fromCols (A.transpose.submatrix aux id) C).submatrix id select)
      (fun _ => 0) w' ∧ Function.Surjective (shiftedMatrixMap
      ((Matrix.fromCols (A.transpose.submatrix aux id) C).submatrix id select) (fun _ => 0) w' q)) at h
  rwa [hm] at h

end FrobergFour.Mixed.RankThree

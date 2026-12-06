module

public import FrobergFour.Mixed.PfaffianGeometryGrading
public import FrobergFour.PfaffianResolution
public import FrobergFour.PfaffianCongruence
public import FrobergFour.PfaffianHomotopy
public import FrobergFour.Mixed.PfaffianHomogeneity

/-! A graded section of a rectangular kernel with three more columns than
rows. Signed Pfaffians give coordinates for the section and a homogeneous
presentation for its zero ideal. -/

@[expose] public section

noncomputable section

open scoped BigOperators
open Matrix MvPolynomial

namespace FrobergFour.Mixed.RankThree

open FrobergFour.Pfaffian
open FrobergFourMixed FrobergFourMixed.PfaffianHomogeneity

/-- The skew presentation adds one vertex for each row of the rectangular
matrix. -/
def sectionIndex (b : ℕ) : Fin (2 * (b + 1) + 1) ≃ Fin (b + 3) ⊕ Fin b :=
  (Fintype.equivFinOfCardEq (by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
    omega)).symm

variable {R : Type*} [CommRing R] [Algebra ℚ R] {b : ℕ}

/-- The alternating presentation attached to a rectangular matrix and a
skew form on its source coordinates. -/
def sectionMatrix (B : Matrix (Fin (b + 3)) (Fin (b + 3)) R)
    (A : Matrix (Fin b) (Fin (b + 3)) R) :
    Matrix (Fin (2 * (b + 1) + 1)) (Fin (2 * (b + 1) + 1)) R :=
  (fromBlocks B (-A.transpose) A 0).submatrix (sectionIndex b) (sectionIndex b)

omit [Algebra ℚ R] in
theorem sectionMatrix_skew
    (B : Matrix (Fin (b + 3)) (Fin (b + 3)) R)
    (A : Matrix (Fin b) (Fin (b + 3)) R)
    (hB : ∀ i j, B i j = -B j i) :
    ∀ i j, sectionMatrix B A i j = -sectionMatrix B A j i := by
  intro i j
  simp only [sectionMatrix, submatrix_apply]
  cases sectionIndex b i <;> cases sectionIndex b j <;>
    simp only [fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁,
      fromBlocks_apply₂₂, Matrix.neg_apply, transpose_apply, Matrix.zero_apply, neg_neg, neg_zero]
  exact hB _ _

/-- The source coordinates of the signed Pfaffian vector. -/
def sectionCoordinates (B : Matrix (Fin (b + 3)) (Fin (b + 3)) R)
    (A : Matrix (Fin b) (Fin (b + 3)) R) (i : Fin (b + 3)) : R :=
  signedMaximalPfaffians R (b + 1) (sectionMatrix B A) ((sectionIndex b).symm (Sum.inl i))

/-- The signed Pfaffian coordinates give an actual section of the kernel. -/
theorem sectionCoordinates_kernel
    (B : Matrix (Fin (b + 3)) (Fin (b + 3)) R)
    (A : Matrix (Fin b) (Fin (b + 3)) R)
    (hB : ∀ i j, B i j = -B j i) :
    A.mulVec (sectionCoordinates B A) = 0 := by
  funext j
  have hk := congrFun
    (signedMaximalPfaffians_kernel R (b + 1) (sectionMatrix B A)
      (sectionMatrix_skew B A hB)) ((sectionIndex b).symm (Sum.inr j))
  change (∑ i, sectionMatrix B A ((sectionIndex b).symm (Sum.inr j)) i *
    signedMaximalPfaffians R (b + 1) (sectionMatrix B A) i) = 0 at hk
  rw [← Fintype.sum_equiv (sectionIndex b).symm
    (fun v => sectionMatrix B A ((sectionIndex b).symm (Sum.inr j)) ((sectionIndex b).symm v) *
      signedMaximalPfaffians R (b + 1) (sectionMatrix B A) ((sectionIndex b).symm v))
    _ (fun _ => rfl), Fintype.sum_sum_type] at hk
  simpa [Matrix.mulVec, dotProduct, sectionMatrix, sectionCoordinates] using hk


/-- Coordinates added by the skew presentation, one for each target row. -/
def rowCoordinates (B : Matrix (Fin (b + 3)) (Fin (b + 3)) R)
    (A : Matrix (Fin b) (Fin (b + 3)) R) (j : Fin b) : R :=
  signedMaximalPfaffians R (b + 1) (sectionMatrix B A) ((sectionIndex b).symm (Sum.inr j))

theorem transpose_mulVec_rowCoordinates
    (B : Matrix (Fin (b + 3)) (Fin (b + 3)) R)
    (A : Matrix (Fin b) (Fin (b + 3)) R)
    (hB : ∀ i j, B i j = -B j i) :
    A.transpose.mulVec (rowCoordinates B A) = B.mulVec (sectionCoordinates B A) := by
  funext i
  have hk := congrFun
    (signedMaximalPfaffians_kernel R (b + 1) (sectionMatrix B A)
      (sectionMatrix_skew B A hB)) ((sectionIndex b).symm (Sum.inl i))
  change (∑ j, sectionMatrix B A ((sectionIndex b).symm (Sum.inl i)) j *
    signedMaximalPfaffians R (b + 1) (sectionMatrix B A) j) = 0 at hk
  rw [← Fintype.sum_equiv (sectionIndex b).symm
    (fun v => sectionMatrix B A ((sectionIndex b).symm (Sum.inl i)) ((sectionIndex b).symm v) *
      signedMaximalPfaffians R (b + 1) (sectionMatrix B A) ((sectionIndex b).symm v))
    _ (fun _ => rfl), Fintype.sum_sum_type] at hk
  have hh : (B.mulVec (sectionCoordinates B A)) i -
      (A.transpose.mulVec (rowCoordinates B A)) i = 0 := by
    simpa [Matrix.mulVec, dotProduct, sectionCoordinates, rowCoordinates, sectionMatrix,
      neg_mul, Finset.sum_neg_distrib, sub_eq_add_neg] using hk
  exact (sub_eq_zero.mp hh).symm

/-- Where the rectangular map splits, the section's zero ideal is generated
by the source coordinates alone. This identifies it locally with the
maximal-Pfaffian ideal of the presentation. -/
theorem maximalPfaffianIdeal_eq_sectionIdeal_of_leftInverse
    (B : Matrix (Fin (b + 3)) (Fin (b + 3)) R)
    (A : Matrix (Fin b) (Fin (b + 3)) R)
    (hB : ∀ i j, B i j = -B j i)
    (L : Matrix (Fin b) (Fin (b + 3)) R) (hL : L * A.transpose = 1) :
    FrobergFour.PfaffianResolution.maximalPfaffianIdeal R (b + 1) (sectionMatrix B A) =
      Ideal.span (Set.range (sectionCoordinates B A)) := by
  classical
  have hrow : rowCoordinates B A = (L * B).mulVec (sectionCoordinates B A) := by
    rw [← Matrix.mulVec_mulVec, ← transpose_mulVec_rowCoordinates B A hB,
      Matrix.mulVec_mulVec, hL, Matrix.one_mulVec]
  apply le_antisymm
  · apply Ideal.span_le.mpr
    rintro _ ⟨i, rfl⟩
    cases hi : sectionIndex b i with
    | inl j =>
      have hh : (sectionIndex b).symm (Sum.inl j) = i :=
        (sectionIndex b).symm_apply_eq.mpr hi.symm
      exact Ideal.subset_span ⟨j, by rw [sectionCoordinates, hh]⟩
    | inr j =>
      have hh : (sectionIndex b).symm (Sum.inr j) = i :=
        (sectionIndex b).symm_apply_eq.mpr hi.symm
      have hj : rowCoordinates B A j ∈ Ideal.span (Set.range (sectionCoordinates B A)) := by
        rw [hrow]
        exact FrobergFour.PfaffianCongruence.span_range_mulVec_le R _ _ (Ideal.subset_span ⟨j, rfl⟩)
      rwa [rowCoordinates, hh] at hj
  · apply Ideal.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact Ideal.subset_span ⟨(sectionIndex b).symm (Sum.inl i), rfl⟩


omit [Algebra ℚ R] in
/-- The skew presentation commutes with coefficient specialization. -/
theorem map_sectionMatrix {S : Type*} [CommRing S] (φ : R →+* S)
    (B : Matrix (Fin (b+3)) (Fin (b+3)) R) (A : Matrix (Fin b) (Fin (b+3)) R) :
    (sectionMatrix B A).map φ = sectionMatrix (B.map φ) (A.map φ) := by
  ext i j
  simp only [sectionMatrix, Matrix.map_apply, Matrix.submatrix_apply]
  cases sectionIndex b i <;> cases sectionIndex b j <;>
    simp [Matrix.map_apply]

/-- Evaluation of the section coordinates commutes with evaluation of its
entries. -/
theorem map_sectionCoordinates {S : Type*} [CommRing S] [Algebra ℚ S]
    (φ : R →+* S) (B : Matrix (Fin (b+3)) (Fin (b+3)) R)
    (A : Matrix (Fin b) (Fin (b+3)) R) (hB : ∀ i j, B i j = -B j i)
    (i : Fin (b+3)) :
    φ (sectionCoordinates B A i) = sectionCoordinates (B.map φ) (A.map φ) i := by
  unfold sectionCoordinates
  rw [FrobergFour.PfaffianHomotopy.map_signedMaximalPfaffians _ φ _ _
    (sectionMatrix_skew B A hB)]
  change signedMaximalPfaffians S (b+1) ((sectionMatrix B A).map φ)
    ((sectionIndex b).symm (.inl i)) = _
  rw [map_sectionMatrix]

section Homogeneous

variable {K : Type*} [Field K] [CharZero K] {n : ℕ}

/-- Generator shifts of the zero scheme presentation, including the extra
degrees coming from the row vertices. -/
def sectionGeneratorDegree (N : ℕ) (e : Fin (b + 3) → ℕ) (s : Fin b → ℕ) :
    Fin (b + 3) ⊕ Fin b → ℕ :=
  Sum.elim e (fun j => 2 * N - s j)

def sectionWeight (N : ℕ) (e : Fin (b + 3) → ℕ) (s : Fin b → ℕ) :
    Fin (b + 3) ⊕ Fin b → ℤ :=
  Sum.elim (fun i => (N : ℤ) - e i) (fun j => (s j : ℤ) - N)

theorem sum_sectionWeight (N : ℕ) (e : Fin (b + 3) → ℕ) (s : Fin b → ℕ)
    (hdet : (∑ i, e i) = (∑ j, s j) + 2 * N) :
    ∑ v, sectionWeight N e s v = (N : ℤ) := by
  rw [Fintype.sum_sum_type]
  simp only [sectionWeight, Sum.elim_inl, Sum.elim_inr, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add]
  have hdet' : (∑ i, (e i : ℤ)) = (∑ j, (s j : ℤ)) + 2 * N := by
    exact_mod_cast hdet
  rw [hdet']
  ring

omit [CharZero K] in
private theorem weighted_cross_entry (N : ℕ) {a s : ℕ} {P : Poly K n}
    (hP : P ∈ Multipliers K n a s) :
    WeightedDegree 1 P (((s : ℤ) - N) + ((N : ℤ) - a)) := by
  by_cases h : a ≤ s
  · refine Or.inr ⟨s - a, ?_, ?_⟩
    · simpa [Multipliers, h] using hP
    · omega
  · exact Or.inl (by simpa [Multipliers, h] using hP)

omit [CharZero K] in
theorem sectionMatrix_weightedDegree (N : ℕ)
    (e : Fin (b + 3) → ℕ) (s : Fin b → ℕ)
    (B : Matrix (Fin (b + 3)) (Fin (b + 3)) (Poly K n))
    (A : Matrix (Fin b) (Fin (b + 3)) (Poly K n))
    (hB : ∀ i j, WeightedDegree 1 (B i j) (((N : ℤ) - e i) + ((N : ℤ) - e j)))
    (hA : MatrixHasShifts A.transpose e s) (i j : Fin (2 * (b + 1) + 1)) :
    WeightedDegree 1 (sectionMatrix B A i j)
      (sectionWeight N e s (sectionIndex b i) + sectionWeight N e s (sectionIndex b j)) := by
  simp only [sectionMatrix, submatrix_apply]
  cases sectionIndex b i with
  | inl a =>
    cases sectionIndex b j with
    | inl d => exact hB a d
    | inr k =>
      have h := weighted_cross_entry N (show A k a ∈ Multipliers K n (e a) (s k) from hA a k)
      change WeightedDegree 1 (-(A k a)) (((N : ℤ) - e a) + ((s k : ℤ) - N))
      rcases h with hp | ⟨d, hp, hd⟩
      · exact Or.inl (by simp only [hp, neg_zero])
      · exact Or.inr ⟨d, hp.neg, by omega⟩
  | inr k =>
    cases sectionIndex b j with
    | inl a => exact weighted_cross_entry N (hA a k)
    | inr l => exact Or.inl rfl

omit [CharZero K] in
/-- The Pfaffian presentation has the complementary graded relation
shifts for all coordinates. -/
theorem sectionMatrix_hasShifts (N : ℕ)
    (e : Fin (b + 3) → ℕ) (s : Fin b → ℕ)
    (B : Matrix (Fin (b + 3)) (Fin (b + 3)) (Poly K n))
    (A : Matrix (Fin b) (Fin (b + 3)) (Poly K n))
    (hB : ∀ i j, WeightedDegree 1 (B i j) (((N : ℤ) - e i) + ((N : ℤ) - e j)))
    (hA : MatrixHasShifts A.transpose e s)
    (he : ∀ i, e i ≤ 2 * N) (hs : ∀ j, s j ≤ 2 * N) :
    MatrixHasShifts (sectionMatrix B A)
      (fun i => sectionGeneratorDegree N e s (sectionIndex b i))
      (fun j => 2 * N - sectionGeneratorDegree N e s (sectionIndex b j)) := by
  have hdeg : ∀ v, (N : ℤ) - sectionWeight N e s v = sectionGeneratorDegree N e s v := by
    intro v
    cases v with
    | inl i => simp [sectionWeight, sectionGeneratorDegree]
    | inr j =>
      have hj := hs j
      change (N : ℤ) - ((s j : ℤ) - N) = ((2 * N - s j : ℕ) : ℤ)
      omega
  have hle : ∀ v, sectionGeneratorDegree N e s v ≤ 2 * N := by
    intro v
    cases v with
    | inl i => exact he i
    | inr j => exact Nat.sub_le _ _
  intro i j
  rcases sectionMatrix_weightedDegree N e s B A hB hA i j with hzero | ⟨m, hm, hweight⟩
  · rw [hzero]
    exact Submodule.zero_mem _
  · have hi := hdeg (sectionIndex b i)
    have hj := hdeg (sectionIndex b j)
    have hb := hle (sectionIndex b j)
    have h : sectionGeneratorDegree N e s (sectionIndex b i) ≤
        2 * N - sectionGeneratorDegree N e s (sectionIndex b j) := by omega
    have hsub : 2 * N - sectionGeneratorDegree N e s (sectionIndex b j) -
        sectionGeneratorDegree N e s (sectionIndex b i) = m := by omega
    rw [Multipliers, ite_eq_left h, hsub]
    exact hm

/-- The determinant balance makes the source Pfaffians have exactly the
prescribed degrees and the row Pfaffians have the complementary shifts. -/
theorem sectionMaximalPfaffians_homogeneous (N : ℕ)
    (e : Fin (b + 3) → ℕ) (s : Fin b → ℕ)
    (B : Matrix (Fin (b + 3)) (Fin (b + 3)) (Poly K n))
    (A : Matrix (Fin b) (Fin (b + 3)) (Poly K n))
    (hB : ∀ i j, WeightedDegree 1 (B i j) (((N : ℤ) - e i) + ((N : ℤ) - e j)))
    (hSkew : ∀ i j, B i j = -B j i)
    (hA : MatrixHasShifts A.transpose e s)
    (hs : ∀ j, s j ≤ 2 * N)
    (hdet : (∑ i, e i) = (∑ j, s j) + 2 * N)
    (i : Fin (2 * (b + 1) + 1)) :
    (signedMaximalPfaffians (Poly K n) (b + 1) (sectionMatrix B A) i).IsHomogeneous
      (sectionGeneratorDegree N e s (sectionIndex b i)) := by
  apply signedLayout_maximalPfaffian (N : ℤ)
    (fun j => sectionWeight N e s (sectionIndex b j))
    (fun j => sectionGeneratorDegree N e s (sectionIndex b j))
  · exact (Fintype.sum_equiv (sectionIndex b)
      (fun j => sectionWeight N e s (sectionIndex b j)) _ (fun _ => rfl)).trans
      (sum_sectionWeight N e s hdet)
  · intro j
    cases sectionIndex b j with
    | inl k => simp [sectionWeight, sectionGeneratorDegree]
    | inr k =>
      have hk := hs k
      simp only [sectionWeight, sectionGeneratorDegree, Sum.elim_inr]
      omega
  · exact sectionMatrix_skew B A hSkew
  · exact sectionMatrix_weightedDegree N e s B A hB hA

/-- Bundle section of the prescribed twists over the four-variable
polynomial ring, expressed in its homogeneous coordinates. -/
def kernelSection (N : ℕ) (e : Fin (b + 3) → ℕ) (s : Fin b → ℕ)
    (B : Matrix (Fin (b + 3)) (Fin (b + 3)) (Poly K n))
    (A : Matrix (Fin b) (Fin (b + 3)) (Poly K n))
    (hB : ∀ i j, WeightedDegree 1 (B i j) (((N : ℤ) - e i) + ((N : ℤ) - e j)))
    (hSkew : ∀ i j, B i j = -B j i)
    (hA : MatrixHasShifts A.transpose e s)
    (hs : ∀ j, s j ≤ 2 * N)
    (hdet : (∑ i, e i) = (∑ j, s j) + 2 * N) :
    (i : Fin (b + 3)) → Forms K n (e i) :=
  fun i => ⟨sectionCoordinates B A i, by
    simpa [sectionCoordinates, sectionGeneratorDegree] using
      sectionMaximalPfaffians_homogeneous N e s B A hB hSkew hA hs hdet
        ((sectionIndex b).symm (Sum.inl i))⟩

end Homogeneous

end FrobergFour.Mixed.RankThree

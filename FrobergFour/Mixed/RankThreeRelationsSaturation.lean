module

public import FrobergFour.Mixed.RankThreeSection
public import FrobergFour.Mixed.PfaffianGeometryExact

/-! # Agreement of the section ideal and its saturation in the tested degree

The auxiliary Pfaffian coordinates of the target rows can be discarded in
a homogeneous degree whenever the rectangular matrix maps onto its target
in the corresponding twist.
-/

@[expose] public section

noncomputable section

open scoped BigOperators Matrix

namespace FrobergFour.Mixed.RankThree

open MvPolynomial Matrix
open FrobergFourMixed FrobergFourMixed.PfaffianHomogeneity
open FrobergFour.Pfaffian FrobergFour.PfaffianResolution

variable {K : Type*} [Field K] [CharZero K] {b : ℕ}

omit [CharZero K] in
/-- A rectangular homogeneous map also has the complementary shifts in
the presentation used to compute the section ideal. -/
theorem rowMap_hasComplementaryShifts (θ : ℕ)
    (e : Fin (b + 3) → ℕ) (s : Fin b → ℕ) (he : ∀ i, e i ≤ θ) (hs : ∀ j, s j ≤ θ)
    (A : Matrix (Fin b) (Fin (b + 3)) (Poly K 4)) (hA : MatrixHasShifts A.transpose e s) :
    MatrixHasShifts A (fun j => θ - s j) (fun i => θ - e i) := by
  intro j i
  have h := hA i j
  change A j i ∈ Multipliers K 4 (e i) (s j) at h
  change A j i ∈ Multipliers K 4 (θ - s j) (θ - e i)
  have hei := he i
  have hsj := hs j
  have hle : θ - s j ≤ θ - e i ↔ e i ≤ s j := by omega
  have hsub : θ - e i - (θ - s j) = s j - e i := by omega
  simpa only [Multipliers, hle, hsub] using h

/-- The section coordinates belong to the ideal of the alternating presentation. -/
theorem degreeIdeal_kernelSection_le_maximalPfaffianIdeal
    (N : ℕ) (e : Fin (b + 3) → ℕ) (s : Fin b → ℕ)
    (B : Matrix (Fin (b + 3)) (Fin (b + 3)) (Poly K 4))
    (A : Matrix (Fin b) (Fin (b + 3)) (Poly K 4))
    (hB : ∀ i j, WeightedDegree 1 (B i j) (((N : ℤ) - e i) + ((N : ℤ) - e j)))
    (hSkew : ∀ i j, B i j = -B j i)
    (hA : MatrixHasShifts A.transpose e s)
    (hs : ∀ j, s j ≤ 2 * N)
    (hdet : (∑ i, e i) = (∑ j, s j) + 2 * N) :
    degreeIdeal K 4 e (kernelSection N e s B A hB hSkew hA hs hdet) ≤
      maximalPfaffianIdeal (Poly K 4) (b + 1) (sectionMatrix B A) := by
  apply Ideal.span_le.mpr
  rintro _ ⟨i, rfl⟩
  exact Ideal.subset_span ⟨(sectionIndex b).symm (.inl i), rfl⟩

/-- Surjectivity of the defining matrix on homogeneous coefficients
expresses every degree-t element of the zero ideal in the coordinates of
the original section. -/
theorem mem_degreeIdeal_kernelSection_iff
    (N t : ℕ) (e : Fin (b + 3) → ℕ) (s : Fin b → ℕ)
    (B : Matrix (Fin (b + 3)) (Fin (b + 3)) (Poly K 4))
    (A : Matrix (Fin b) (Fin (b + 3)) (Poly K 4))
    (hB : ∀ i j, WeightedDegree 1 (B i j) (((N : ℤ) - e i) + ((N : ℤ) - e j)))
    (hSkew : ∀ i j, B i j = -B j i)
    (hA : MatrixHasShifts A.transpose e s)
    (he : ∀ i, e i ≤ 2 * N) (hs : ∀ j, s j ≤ 2 * N)
    (hdet : (∑ i, e i) = (∑ j, s j) + 2 * N)
    (hSurj : Function.Surjective (shiftedMatrixMap A
      (fun j => 2 * N - s j) (fun i => 2 * N - e i) t))
    (v : Forms K 4 t) :
    v.val ∈ maximalPfaffianIdeal (Poly K 4) (b + 1) (sectionMatrix B A) ↔
      v.val ∈ degreeIdeal K 4 e (kernelSection N e s B A hB hSkew hA hs hdet) := by
  classical
  let M := sectionMatrix B A
  let f := kernelSection N e s B A hB hSkew hA hs hdet
  let J := degreeIdeal K 4 e f
  let Q := maximalPfaffianIdeal (Poly K 4) (b + 1) M
  have hf (i : Fin (b + 3)) : sectionCoordinates B A i ∈ J :=
    Ideal.subset_span ⟨i, rfl⟩
  have hJQ : J ≤ Q :=
    degreeIdeal_kernelSection_le_maximalPfaffianIdeal N e s B A hB hSkew hA hs hdet
  refine ⟨?_, fun h => hJQ h⟩
  intro hv
  let w (i : OddIndex (b + 1)) := sectionGeneratorDegree N e s (sectionIndex b i)
  have hw := sectionMaximalPfaffians_homogeneous N e s B A hB hSkew hA hs hdet
  have hv' : v.val ∈ degreeIdeal K 4 w (pfaffianForms M w hw) := hv
  obtain ⟨z, hz⟩ := Ideal.mem_span_range_iff_exists_fun.mp hv'
  let u (i : OddIndex (b + 1)) := projectMultiplier (w i) t (z i)
  have hu : v.val = ∑ i, (signedMaximalPfaffians (Poly K 4) (b + 1) M i) * (u i).val := by
    have h := congrArg (homogeneousComponent t) hz
    rw [map_sum, homogeneousComponent_eq_self v.property] at h
    rw [← h]
    apply Finset.sum_congr rfl
    intro i _
    change homogeneousComponent t (z i * (pfaffianForms M w hw i).val) = _
    rw [mul_comm (z i), homogeneousComponent_mul_project]
    rfl
  have hsum :
      v.val = (∑ i : Fin (b + 3), sectionCoordinates B A i *
        (u ((sectionIndex b).symm (.inl i))).val) +
        ∑ j : Fin b, rowCoordinates B A j * (u ((sectionIndex b).symm (.inr j))).val := by
    rw [hu, ← Fintype.sum_equiv (sectionIndex b).symm
      (fun v => signedMaximalPfaffians (Poly K 4) (b + 1) M ((sectionIndex b).symm v) *
        (u ((sectionIndex b).symm v)).val) _ (fun _ => rfl), Fintype.sum_sum_type]
    rfl
  let want (j : Fin b) : Multipliers K 4 (2 * N - s j) t :=
    ⟨(u ((sectionIndex b).symm (.inr j))).val, by
      simpa [w, sectionGeneratorDegree] using (u ((sectionIndex b).symm (.inr j))).property⟩
  obtain ⟨z', hz'⟩ := hSurj want
  have hzVal (j : Fin b) : (want j).val = ∑ i, A j i * (z' i).val := by
    have h := congrFun (shiftedMatrixMap_val (rowMap_hasComplementaryShifts (2 * N) e s he hs A hA) t z') j
    rw [hz'] at h
    exact h
  have hrows : (∑ j, rowCoordinates B A j * (want j).val) ∈ J := by
    simp_rw [hzVal, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Ideal.sum_mem
    intro i _
    have hrel := congrFun (transpose_mulVec_rowCoordinates B A hSkew) i
    change (∑ j, A j i * rowCoordinates B A j) = ∑ k, B i k * sectionCoordinates B A k at hrel
    simp_rw [← mul_assoc, mul_comm (rowCoordinates B A _) (A _ _), ← Finset.sum_mul, hrel]
    apply Ideal.mul_mem_right
    exact Ideal.sum_mem _ (fun k _ => Ideal.mul_mem_left _ _ (hf k))
  rw [hsum]
  apply Ideal.add_mem
  · exact Ideal.sum_mem _ (fun i _ => Ideal.mul_mem_right _ _ (hf i))
  · exact hrows

end FrobergFour.Mixed.RankThree

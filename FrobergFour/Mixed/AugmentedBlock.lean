module

public import FrobergFour.Mixed.EvenAugmentedBlock
public import FrobergFour.Mixed.OddAugmentation
public import FrobergFour.Mixed.OddGenericGeneration

/-! The two parity cases of the six-column alternating-matrix
specialization in Lemma B.3. -/

@[expose] public section

noncomputable section

namespace FrobergFourMixed

open MvPolynomial OddGenericFamily OddPlaneSpecialization
open scoped BigOperators

private def rawOddColumns (K : Type*) [Field K] (d : ℕ) (a : Fin 6 → ℕ) :
    Matrix (Row d) (Fin 6) (MvPolynomial (Fin 4) (CoeffRing K d 4)) :=
  fun i j => C (X (.combination j i)) * ∏ k ∈ Finset.range (a j), factor K d 4 j k

private def rawOddAugmentation (K : Type*) [Field K] (d : ℕ) (a : Fin 6 → ℕ) :
    Matrix (Row d) (Row d ⊕ Fin 6) (MvPolynomial (Fin 4) (CoeffRing K d 4)) :=
  Matrix.fromCols (universalAlternating K d 4) (rawOddColumns K d a)

private theorem map_rawOddAugmentation {K L : Type*} [Field K] [Field L] {d : ℕ}
    (φ : CoeffRing K d 4 →+* L) (a : Fin 6 → ℕ) :
    (rawOddAugmentation K d a).map (MvPolynomial.map φ) =
      oddAugmentedMatrix (mappedAlternating K φ) (mappedCombinations K φ) a (mappedFactors K φ) := by
  apply Matrix.ext
  intro i j
  cases j
  · rfl
  · simp only [rawOddAugmentation, Matrix.map_apply, Matrix.fromCols_apply_inr, rawOddColumns,
      oddAugmentedMatrix, Sum.elim_inr, oddExtraColumns, map_mul, MvPolynomial.map_C, map_prod,
      mappedCombinations, mappedFactors]

/-- The odd alternating block case. The full-rank generic augmentation
has a specialization over the original characteristic-zero field. -/
theorem exists_odd_augmentation (K : Type*) [Field K] [CharZero K]
    (d b q : ℕ) (hd : 2 ≤ d) (hb : 0 < b) (hsize : q = d - 2 + b)
    (a : Fin 6 → ℕ) (ha : ∀ i, a i ≤ b) (hsum : (∑ i, a i) ≤ 2 * b) :
    ∃ (A : Matrix (Fin (2 * d + 1)) (Fin (2 * d + 1)) (Poly K 4))
      (P : Matrix (Fin (2 * d + 1)) (Fin 6) (Poly K 4)),
      (∀ i j, A i j = -A j i) ∧ (∀ i j, (A i j).IsHomogeneous 1) ∧
      (∀ i c, (P i c).IsHomogeneous (a c)) ∧
      Function.Surjective (shiftedMatrixMap (Matrix.fromCols A P) (fun _ => 0)
        (Sum.elim (fun _ => 1) a) q) := by
  classical
  let : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  let L := GenericField K d
  let φg := genericMap K d
  let A := genericMatrix K d
  let c := mappedCombinations K φg
  let F := mappedFactors K φg
  let s : Row d → ℕ := fun _ => 0
  let t : Row d ⊕ Fin 6 → ℕ := Sum.elim (fun _ => 1) a
  let M := rawOddAugmentation K d a
  have hA := mappedAlternating_skew K φg
  have hLin := mappedAlternating_homogeneous K φg
  have hgen (f : Forms L 4 (d + q))
      (hf : f.val ∈ FrobergFour.PfaffianResolution.maximalPfaffianIdeal _ d A) :
      f.val ∈ Ideal.span (Set.range (factoredPfaffianRow A c a F)) := by
    let f' : Forms L 4 (2 * d - 2 + b) :=
      ⟨f.val, by rw [show 2 * d - 2 + b = d + q by omega]; exact f.property⟩
    rw [← show genericRows K d a = factoredPfaffianRow A c a F from
      funext (map_factoredRow K φg a)]
    exact generic_generation_weighted K d hd b a hb ha hsum f' hf
  have hsurjG := odd_augmentation_surjective_of_plane_span A hA hLin (2 * d - 1)
    (generic_plane_ideal_span K d (by omega)) c a F q hgen
  have hG : M.map (MvPolynomial.map φg) = oddAugmentedMatrix A c a F :=
    map_rawOddAugmentation φg a
  have hshG : MatrixHasShifts (M.map (MvPolynomial.map φg)) s t :=
    hG ▸ oddAugmentedMatrix_hasShifts A hLin c a F
  let B := shiftedCoefficientMatrix M s t q
  obtain ⟨D, hD, hRank⟩ := matrix_rank_principal_open (F := L) B
  have hex : ∃ x : Parameter d 4 → K, MvPolynomial.eval x D ≠ 0 := by
    by_contra! h
    apply hD
    apply MvPolynomial.funext
    intro x
    simpa only [map_zero] using h x
  obtain ⟨x, hx⟩ := hex
  let φ := MvPolynomial.eval x
  let Ak := mappedAlternating K φ
  let ck := mappedCombinations K φ
  let Fk := mappedFactors K φ
  let Pk := oddExtraColumns ck a Fk
  have hK : M.map (MvPolynomial.map φ) = Matrix.fromCols Ak Pk :=
    map_rawOddAugmentation φ a
  have hAk := mappedAlternating_skew K φ
  have hLink := mappedAlternating_homogeneous K φ
  have hshK : MatrixHasShifts (M.map (MvPolynomial.map φ)) s t :=
    hK ▸ oddAugmentedMatrix_hasShifts Ak hLink ck a Fk
  have hr := hRank (RingHom.id K) x hx
  change ((shiftedCoefficientMatrix M s t q).map φ).rank =
    ((shiftedCoefficientMatrix M s t q).map φg).rank at hr
  rw [shiftedCoefficientMatrix_map, shiftedCoefficientMatrix_map,
    shiftedCoefficientMatrix_rank _ _ _ hshK, shiftedCoefficientMatrix_rank _ _ _ hshG] at hr
  rw [hK, hG, LinearMap.range_eq_top.mpr hsurjG, finrank_top,
    Module.finrank_eq_card_basis (shiftedBasis L 4 s q),
    ← Module.finrank_eq_card_basis (shiftedBasis K 4 s q)] at hr
  exact ⟨Ak, Pk, hAk, hLink, oddExtraColumns_homogeneous ck a Fk,
    LinearMap.range_eq_top.mp (Submodule.eq_top_of_finrank_eq hr)⟩

/-- The weighted six-column criterion for alternating matrices. This is
the explicit spanning specialization behind Lemma B.3, over any
characteristic-zero field. -/
theorem exists_weighted_six_column_augmentation (K : Type*) [Field K] [CharZero K]
    (l δ M q : ℕ) (hl : 2 ≤ l) (hδ : δ ≤ 1) (hsize : l + M = q + 3)
    (a : Fin 6 → ℕ) (hpos : ∀ i, 0 < a i)
    (ha : ∀ i, a i ≤ M - δ) (hsum : (∑ i, a i) ≤ 2 * (M - δ)) :
    ∃ (A : Matrix (Fin (2 * l + δ)) (Fin (2 * l + δ)) (Poly K 4))
      (P : Matrix (Fin (2 * l + δ)) (Fin 6) (Poly K 4)),
      (∀ i j, A i j = -A j i) ∧ (∀ i j, (A i j).IsHomogeneous 1) ∧
      (∀ i c, (P i c).IsHomogeneous (a c)) ∧
      Function.Surjective (shiftedMatrixMap (Matrix.fromCols A P) (fun _ => 0)
        (Sum.elim (fun _ => 1) a) q) := by
  have hm : 0 < M - δ := (hpos 0).trans_le (ha 0)
  by_cases h : δ = 0
  · subst δ
    exact EvenAugmentedBlock.exists_even_augmentation K l M q a hsize hm ha hsum
  · have h' : δ = 1 := by omega
    subst δ
    exact exists_odd_augmentation K l (M - 1) q hl hm (by omega) a ha hsum

end FrobergFourMixed

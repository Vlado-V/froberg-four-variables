module

public import FrobergFour.Mixed.RankThreeCohomologySaturation
public import FrobergFour.Mixed.PfaffianGeometryRetained
public import FrobergFour.Mixed.PfaffianGeometryRegularTriples
public import FrobergFour.Mixed.PfaffianGeometrySection

/-! Degreewise saturation and residue pairing for the concrete
rank-three kernel section. -/

@[expose] public section

noncomputable section

namespace FrobergFour.Mixed.RankThree

open FrobergFourMixed MvPolynomial Module Matrix
open FrobergFour.Pfaffian FrobergFour.PfaffianResolution
open FrobergFourMixed.PfaffianHomogeneity RingTheory.Sequence
open scoped BigOperators

attribute [local instance] MvPolynomial.gradedAlgebra

variable {K : Type*} [Field K] [CharZero K] {b : ℕ}

/-- The determinant balance gives both Gorenstein interpolation and the
orthogonality of the complementary evaluation spaces on the finite
section chart. -/
theorem section_affineChart_residue {E : Type*} [Field E] [Algebra K E]
    (N : ℕ) (hN : 2 ≤ N) (e : Fin (b + 3) → ℕ) (s : Fin b → ℕ)
    (B : Matrix (Fin (b + 3)) (Fin (b + 3)) (Poly K 4))
    (A : Matrix (Fin b) (Fin (b + 3)) (Poly K 4))
    (hB : ∀ i j, WeightedDegree 1 (B i j) (((N : ℤ) - e i) + ((N : ℤ) - e j)))
    (hSkew : ∀ i j, B i j = -B j i) (hA : MatrixHasShifts A.transpose e s)
    (he : ∀ i, e i ≤ 2 * N) (hs : ∀ j, s j ≤ 2 * N)
    (hdet : (∑ i, e i) = (∑ j, s j) + 2 * N)
    {x y z : Poly K 4} (hreg : IsWeaklyRegular (Poly K 4) [x, y, z])
    (hx : x ∈ maximalPfaffianIdeal (Poly K 4) (b + 1) (sectionMatrix B A))
    (hy : y ∈ maximalPfaffianIdeal (Poly K 4) (b + 1) (sectionMatrix B A))
    (hz : z ∈ maximalPfaffianIdeal (Poly K 4) (b + 1) (sectionMatrix B A))
    (hX : ∀ q : Poly K 4, X 0 * q ∈
      maximalPfaffianIdeal (Poly K 4) (b + 1) (sectionMatrix B A) →
      q ∈ maximalPfaffianIdeal (Poly K 4) (b + 1) (sectionMatrix B A))
    (φ : (Poly K 3 ⧸ (maximalPfaffianIdeal (Poly K 4) (b + 1)
      (sectionMatrix B A)).map (coordinateAtOne 3).toRingHom) ≃ₐ[K] E) :
    let C := polynomialChartEvaluation (coordinateAtOne 3) _ φ
    (∀ t : ℕ, 2 * N - 4 < t → Function.Surjective (chartFormEvaluation C t)) ∧
    ∃ ρ : E →ₗ[K] K, ρ ≠ 0 ∧ ∀ j : ℕ, residueOrthogonal ρ (chartFormEvaluation C j).range =
      (C.toLinearMap.comp (Multipliers K 4 j (2 * N - 4)).subtype).range := by
  let a (i : OddIndex (b + 1)) := sectionGeneratorDegree N e s (sectionIndex b i)
  let Q := maximalPfaffianIdeal (Poly K 4) (b + 1) (sectionMatrix B A)
  let C := polynomialChartEvaluation (coordinateAtOne 3) _ φ
  let d := fun i => (e i : ℤ)
  let u := fun j => (s j : ℤ)
  let Θ : ℕ := 2 * N
  have hp := sectionMaximalPfaffians_homogeneous N e s B A hB hSkew hA hs hdet
  have hM := sectionMatrix_skew B A hSkew
  have ha : ∀ i, a i ≤ 2 * N := by
    intro i
    dsimp only [a]
    cases h : sectionIndex b i with
    | inl j => exact he j
    | inr j => exact Nat.sub_le _ _
  have hShifts (i) : (a i : ℤ) = pointShifts Θ d u (sectionIndex b i) := by
    dsimp only [a]
    cases h : sectionIndex b i with
    | inl k => rfl
    | inr k =>
      simp only [sectionGeneratorDegree, pointShifts, Sum.elim_inr, Int.ofNat_sub (hs k)]
      rfl
  have hQ : Q.IsHomogeneous (Forms K 4) := by
    apply Ideal.homogeneous_span
    rintro _ ⟨i, rfl⟩
    exact ⟨a i, hp i⟩
  have hprofile (v : ℕ) :
      6 * (finrank K (affineGrade C v) : ℤ) = sixPointHilbert Θ d u v := by
    rw [coordinateChart_affineGrade_finrank Q φ hQ hX]
    rw [weightedPfaffian_hilbert_six (sectionMatrix B A) hM a Θ v ha hp
      (sectionMatrix_hasShifts N e s B A hB hA he hs) hreg hx hy hz]
    unfold sixPointHilbert sixPfaffianPointHilbert
    congr 1
    apply Fintype.sum_equiv (sectionIndex b)
    intro i
    dsimp only
    rw [hShifts i]
  have hC : Function.Surjective C := by
    intro q
    obtain ⟨p, rfl⟩ := φ.surjective q
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective p
    obtain ⟨x, rfl⟩ := coordinateAtOne_surjective 3 z
    exact ⟨x, rfl⟩
  let l : Forms K 4 1 := ⟨X 0, isHomogeneous_X K 0⟩
  have hl : C l.val = 1 := by
    change φ (Ideal.Quotient.mk _ (coordinateAtOne 3 (X 0))) = 1
    rw [coordinateAtOne_X_zero, map_one, map_one]
  have hdet' : (∑ i, d i) - (∑ j, u j) = Θ := by
    have h : (∑ i, d i) = (∑ j, u j) + (Θ : ℤ) := by
      dsimp only [d, u, Θ]
      exact_mod_cast hdet
    omega
  exact affineGrade_field_residue_of_pointHilbert C hC l hl Θ d u (by simp) hdet' (by dsimp [Θ]; omega)
    (fun i => ⟨Int.natCast_nonneg _, by dsimp only [d, Θ]; exact_mod_cast he i⟩)
    (fun j => ⟨Int.natCast_nonneg _, by dsimp only [u, Θ]; exact_mod_cast hs j⟩) hprofile

/-- Below the complementary row shifts, only the section coordinates
contribute to a homogeneous element of the saturated point ideal. -/
theorem mem_sectionIdeal_of_lowDegree
    (N : ℕ) (e : Fin (b + 3) → ℕ) (s : Fin b → ℕ)
    (B : Matrix (Fin (b + 3)) (Fin (b + 3)) (Poly K 4))
    (A : Matrix (Fin b) (Fin (b + 3)) (Poly K 4))
    (hB : ∀ i j, WeightedDegree 1 (B i j) (((N : ℤ) - e i) + ((N : ℤ) - e j)))
    (hSkew : ∀ i j, B i j = -B j i) (hA : MatrixHasShifts A.transpose e s)
    (hs : ∀ j, s j ≤ 2 * N)
    (hdet : (∑ i, e i) = (∑ j, s j) + 2 * N)
    {v : ℕ} (hLow : ∀ j, v < 2 * N - s j) (p : Forms K 4 v)
    (hp : p.val ∈ maximalPfaffianIdeal (Poly K 4) (b + 1) (sectionMatrix B A)) :
    p.val ∈ Ideal.span (Set.range (sectionCoordinates B A)) := by
  classical
  let a (i : OddIndex (b + 1)) := sectionGeneratorDegree N e s (sectionIndex b i)
  let g := pfaffianForms (sectionMatrix B A) a
    (sectionMaximalPfaffians_homogeneous N e s B A hB hSkew hA hs hdet)
  let T : Set (OddIndex (b + 1)) := {i | ∃ j, sectionIndex b i = Sum.inl j}
  have hg : p.val ∈ idealOfForms g := hp
  have h := mem_retainedIdeal_of_low_degree g T
    (show ∀ i, i ∉ T → v < a i from by
      intro i hi
      dsimp only [a]
      cases heq : sectionIndex b i with
      | inl j => exact (hi ⟨j, heq⟩).elim
      | inr j => exact hLow j) p hg
  apply (show retainedIdeal g T ≤ Ideal.span (Set.range (sectionCoordinates B A)) by
    apply Ideal.span_le.mpr
    rintro _ ⟨i, rfl⟩
    obtain ⟨j, hj⟩ := i.property
    have heq := (sectionIndex b).symm_apply_eq.mpr hj.symm
    exact Ideal.subset_span ⟨j, by simp [g, pfaffianForms, sectionCoordinates, heq]⟩) h

/-- The affine chart supplies the residue functional and the kernel of
evaluation on each homogeneous piece. Avoidance of the hyperplane
ensures coordinate regularity and a homogeneous exact resolution. -/
theorem section_chart_properties {E : Type*} [Field E] [Algebra K E]
    (N : ℕ) (hN : 2 ≤ N) (e : Fin (b + 3) → ℕ) (s : Fin b → ℕ)
    (B : Matrix (Fin (b + 3)) (Fin (b + 3)) (Poly K 4))
    (A : Matrix (Fin b) (Fin (b + 3)) (Poly K 4))
    (hB : ∀ i j, WeightedDegree 1 (B i j) (((N : ℤ) - e i) + ((N : ℤ) - e j)))
    (hSkew : ∀ i j, B i j = -B j i) (hA : MatrixHasShifts A.transpose e s)
    (he : ∀ i, e i ≤ 2 * N) (hs : ∀ j, s j ≤ 2 * N)
    (hdet : (∑ i, e i) = (∑ j, s j) + 2 * N)
    (hSection : ∃ u : ℕ, 0 < u ∧ hilbertFunction K 3
      (maximalPfaffianIdeal (Poly K 3) (b + 1)
        ((sectionMatrix B A).map (coordinateSection 3))) u = 0)
    (φ : (Poly K 3 ⧸ (maximalPfaffianIdeal (Poly K 4) (b + 1)
      (sectionMatrix B A)).map (coordinateAtOne 3).toRingHom) ≃ₐ[K] E) :
    let Q := maximalPfaffianIdeal (Poly K 4) (b + 1) (sectionMatrix B A)
    let C := polynomialChartEvaluation (coordinateAtOne 3) _ φ
    Q.IsHomogeneous (Forms K 4) ∧ C (X 0) = 1 ∧
      (∀ v (p : Forms K 4 v), C p.val = 0 ↔ p.val ∈ Q) ∧
      (∀ t : ℕ, 2 * N - 4 < t → Function.Surjective (chartFormEvaluation C t)) ∧
      ∃ ρ : E →ₗ[K] K, ρ ≠ 0 ∧ ∀ j : ℕ, residueOrthogonal ρ (chartFormEvaluation C j).range =
        (C.toLinearMap.comp (Multipliers K 4 j (2 * N - 4)).subtype).range := by
  let Q := maximalPfaffianIdeal (Poly K 4) (b + 1) (sectionMatrix B A)
  let C := polynomialChartEvaluation (coordinateAtOne 3) _ φ
  let d (i : OddIndex (b + 1)) := sectionGeneratorDegree N e s (sectionIndex b i)
  have hM := sectionMatrix_skew B A hSkew
  have hp := sectionMaximalPfaffians_homogeneous N e s B A hB hSkew hA hs hdet
  have hQ : Q.IsHomogeneous (Forms K 4) := by
    apply Ideal.homogeneous_span
    rintro _ ⟨i, rfl⟩
    exact ⟨d i, hp i⟩
  obtain ⟨u, hu, hzero⟩ := hSection
  obtain ⟨w, hw, hreg, _⟩ := exists_regularTriples_pfaffian_of_coordinateSection_hilbert_zero
    hu (sectionMatrix B A) hM d hp hzero
  have hX (p : Poly K 4) : X 0 * p ∈ Q → p ∈ Q :=
    (coordinateSection_regular_pfaffian_and_square b u _ hM hzero p).1
  have hOne : C (X 0) = 1 := by
    change φ (Ideal.Quotient.mk _ (coordinateAtOne 3 (X 0))) = 1
    rw [coordinateAtOne_X_zero, map_one, map_one]
  have hMap (v : ℕ) (p : Forms K 4 v) : C p.val = 0 ↔ p.val ∈ Q := by
    change φ (Ideal.Quotient.mk _ (coordinateAtOne 3 p.val)) = 0 ↔ _
    rw [map_eq_zero_iff _ φ.injective, Ideal.Quotient.eq_zero_iff_mem]
    exact coordinateAtOne_mem_map_iff_of_regular Q hQ hX p
  exact ⟨hQ, hOne, hMap, section_affineChart_residue N hN e s B A hB hSkew hA he hs hdet
    hreg (hw 0) (hw 1) (hw 2) hX φ⟩

end FrobergFour.Mixed.RankThree

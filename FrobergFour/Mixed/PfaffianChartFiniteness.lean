module

public import FrobergFour.Mixed.PfaffianProjectiveChart
public import FrobergFour.Mixed.PfaffianGeometryAffine
public import FrobergFour.Mixed.PfaffianGeometryExact
public import FrobergFour.Mixed.PfaffianGeometrySection
public import FrobergFour.Mixed.SectionInterpolation

/-! The finite point chart of a homogeneous Pfaffian ideal. -/

@[expose] public section

noncomputable section

namespace FrobergFour.Mixed.PointChart

open FrobergFourMixed HomogeneousLocalization MvPolynomial Module

attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance] FrobergFourMixed.homogeneousAwayAlgebra
attribute [local instance] PointChart.gradedAlgebra

variable {K : Type*} [Field K] (n : ℕ) {r : ℕ} {d : Fin r → ℕ}
  (f : (i : Fin r) → Forms K (n + 1) (d i))

/-- Saturation under the first coordinate gives regularity in the actual quotient. -/
theorem chartCoordinate_regular_of_saturation
    (hreg : ∀ p : Poly K (n + 1), X 0 * p ∈ degreeIdeal K (n + 1) d f →
      p ∈ degreeIdeal K (n + 1) d f) :
    chartCoordinate n f ∈ nonZeroDivisors (CoordinateRing f) := by
  apply mem_nonZeroDivisors_iff_left.mpr
  intro p hp
  obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective p
  change Ideal.Quotient.mk (degreeIdeal K (n + 1) d f) (X 0 * q) = 0 at hp
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (hreg q (Ideal.Quotient.eq_zero_iff_mem.mp hp))

/-- The section at the first coordinate has the same graded dimensions as
the polynomial quotient obtained by setting that coordinate to zero. -/
theorem finrank_chartCoordinate_reduction (s : ℕ) :
    finrank K (reductionMap (grade f) (chartCoordinate n f) s).range =
      hilbertFunction K n ((degreeIdeal K (n + 1) d f).map (coordinateSection n).toRingHom) s :=
  finrank_coordinateReductionMap n _ s

/-- If a degree in the coordinate section is zero, its predecessor and
all higher degrees are full interpolation degrees on the chart. -/
theorem evaluation_surjective_of_section_hilbert_zero
    {s j : ℕ}
    (hz : hilbertFunction K n
      ((degreeIdeal K (n + 1) d f).map (coordinateSection n).toRingHom) (s + 1) = 0)
    (hj : s ≤ j) :
    Function.Surjective (evaluation f (chartCoordinate_mem_grade n f) j) := by
  apply (dehomogenize_surjective_of_reduction_zero (grade f) (chartCoordinate_mem_grade n f)
    (s := s) ?_ hj).comp
  · exact quotientGradeMap_surjective _ _ _
  · intro v hv
    apply LinearMap.range_eq_bot.mp
    apply Submodule.finrank_eq_zero.mp
    rw [finrank_chartCoordinate_reduction]
    exact hilbertFunction_zero_of_le _ (by omega) hz

/-- The homogeneous degree-zero localization is finite over the coefficient
field whenever the coordinate section has a zero Hilbert degree. -/
theorem chart_moduleFinite_of_section_hilbert_zero {s : ℕ}
    (hz : hilbertFunction K n
      ((degreeIdeal K (n + 1) d f).map (coordinateSection n).toRingHom) (s + 1) = 0) :
    Module.Finite K (Chart f (chartCoordinate n f)) :=
  Module.Finite.of_surjective (evaluation f (chartCoordinate_mem_grade n f) s)
    (evaluation_surjective_of_section_hilbert_zero n f hz le_rfl)

/-- A regular localization of the positive-degree homogeneous quotient is nontrivial. -/
theorem chart_nontrivial_of_positive (hd : ∀ i, 0 < d i)
    (hreg : chartCoordinate n f ∈ nonZeroDivisors (CoordinateRing f)) :
    Nontrivial (Chart f (chartCoordinate n f)) := by
  refine ⟨⟨1, 0, ?_⟩⟩
  intro h
  let p : Forms K (n + 1) 0 := ⟨1, isHomogeneous_one (Fin (n + 1)) K⟩
  have hp : algEvaluation f (chartCoordinate_mem_grade n f) p.val = 0 := by
    simpa only [p, map_one] using h
  have hmem : (1 : Poly K (n + 1)) ∈ degreeIdeal K (n + 1) d f :=
    (algEvaluation_form_eq_zero_iff f (chartCoordinate_mem_grade n f) hreg 0 p).mp hp
  have hz := (hilbertFunction_eq_zero_iff (degreeIdeal K (n + 1) d f) 0).mpr (fun q => by
    simpa only [mul_one] using (degreeIdeal K (n + 1) d f).mul_mem_left q.val hmem)
  rw [hilbertFunction_degree_zero f hd] at hz
  exact Nat.one_ne_zero hz

theorem affine_moduleFinite_of_section_hilbert_zero {s : ℕ}
    (hz : hilbertFunction K n
      ((degreeIdeal K (n + 1) d f).map (coordinateSection n).toRingHom) (s + 1) = 0) :
    Module.Finite K (Poly K n ⧸ (degreeIdeal K (n + 1) d f).map (coordinateAtOne n).toRingHom) := by
  let _ := chart_moduleFinite_of_section_hilbert_zero n f hz
  let e := (coordinateAtOneChartEquiv n f).symm
  exact Module.Finite.of_surjective e.toLinearMap e.surjective

theorem affine_nontrivial_of_positive (hd : ∀ i, 0 < d i)
    (hreg : chartCoordinate n f ∈ nonZeroDivisors (CoordinateRing f)) :
    Nontrivial (Poly K n ⧸ (degreeIdeal K (n + 1) d f).map (coordinateAtOne n).toRingHom) := by
  let _ := chart_nontrivial_of_positive n f hd hreg
  exact (coordinateAtOneChartEquiv n f).symm.injective.nontrivial

end FrobergFour.Mixed.PointChart

namespace FrobergFourMixed

open FrobergFour.Mixed.PointChart FrobergFour.Pfaffian FrobergFour.PfaffianResolution MvPolynomial

attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance] FrobergFourMixed.homogeneousAwayAlgebra
attribute [local instance] FrobergFour.Mixed.PointChart.gradedAlgebra

variable {K : Type*} [Field K] [CharZero K]

/-- The zeroth-coordinate section of a weighted Pfaffian ideal gives finite
nontrivial affine and homogeneous charts. -/
theorem pfaffian_chart_finite_nontrivial
    {m : ℕ} (B : Matrix (OddIndex (m + 1)) (OddIndex (m + 1)) (Poly K 4))
    (hB : ∀ i j, B i j = - B j i) (e : OddIndex (m + 1) → ℕ) (he : ∀ i, 0 < e i)
    (hp : ∀ i, (signedMaximalPfaffians (Poly K 4) (m + 1) B i).IsHomogeneous (e i))
    {s : ℕ} (hz : hilbertFunction K 3
      (maximalPfaffianIdeal (Poly K 3) (m + 1) (B.map (coordinateSection (K := K) 3))) (s + 1) = 0) :
    let f := pfaffianForms B e hp
    let L := chartCoordinate 3 f
    let A := Poly K 3 ⧸ (maximalPfaffianIdeal (Poly K 4) (m + 1) B).map (coordinateAtOne 3).toRingHom
    L ∈ nonZeroDivisors (CoordinateRing f) ∧
      Module.Finite K (Chart f L) ∧ Nontrivial (Chart f L) ∧
      Module.Finite K A ∧ Nontrivial A := by
  let f := pfaffianForms B e hp
  have hreg := chartCoordinate_regular_of_saturation 3 f (fun p hp => by
    exact (coordinateSection_regular_pfaffian_and_square m (s + 1) B hB hz p).1 hp)
  have hz' : hilbertFunction K 3
      ((degreeIdeal K 4 e f).map (coordinateSection 3).toRingHom) (s + 1) = 0 := by
    rw [degreeIdeal_pfaffianForms, pfaffianIdeal_map _ _ _ hB]
    exact hz
  exact ⟨hreg, chart_moduleFinite_of_section_hilbert_zero 3 f hz',
    chart_nontrivial_of_positive 3 f he hreg, affine_moduleFinite_of_section_hilbert_zero 3 f hz',
    affine_nontrivial_of_positive 3 f he hreg⟩

end FrobergFourMixed

module

public import FrobergFour.Mixed.PlaneRankBound
public import FrobergFour.Mixed.PlanePairChartTransport
public import FrobergFour.Mixed.SectionNumerics

/-! The generic plane variation in the two full-evaluation cases of Section 5. -/

@[expose] public section

noncomputable section

namespace FrobergFourMixed.PlaneInductionTuple

open FrobergFour.Mixed

/-- When all multipliers reach the socle degree of the binary reduction,
their chart evaluations give maximal rank on the actual lower relations. -/
theorem planeRank_of_fullEvaluation {m k w : ℕ} (d : Fin 2 → ℕ)
    (a : Fin m → ℕ) (e : Fin k → ℕ) {c : Fin m → ℕ} {b : Fin k → ℕ}
    (hd : ∀ i, 0 < d i)
    (hf : ∀ i, a i + c i = w) (hg : ∀ j, e j + b j = w)
    (ht : ciSectionSocle (d 0) (d 1) ≤ 1 + w)
    (hdeg : ∀ j, ciSectionSocle (d 0) (d 1) ≤ 1 + e j) : PlaneRank d a e hf hg := by
  let G := grade d a e
  let h := H d a e
  let P := sectionGrade d a e
  let _ : GradedAlgebra P := sectionGradedAlgebra d a e
  let _ : Infinite (F d a e) := Infinite.of_injective (algebraMap ℚ _) (algebraMap ℚ _).injective
  let (i : ℕ) : FiniteDimensional (F d a e) (P i) :=
    Module.Finite.of_surjective _ (quotientGradeMap_surjective G (sectionIdeal d a e) i)
  let A := splitGradedMultiplication G (f d a e) (g d a e) hf hg
  let X := (lowerRelationRestriction A (restrictLowerCofactors G h c b)).range
  have hf' (i : Fin m) : a i + (1 + c i) = 1 + w := by rw [← hf i]; omega
  have hg' (j : Fin k) : (1 + e j) + b j = 1 + w := by rw [← hg j]; omega
  let p := (retainedPlaneMultiplication G h (f d a e) hf').range.mkQ
  obtain ⟨hField, hreg, hstable⟩ := planePairChart_data d a e hd
  exact exists_gradedPlaneVariation_maximalRank P (planeChartCoordinate_mem d a e)
    hreg hField hstable ht hdeg hg' X p
    (Submodule.mkQ_surjective _)

end FrobergFourMixed.PlaneInductionTuple

module

public import FrobergFour.Mixed.SectionNumerics

/-! The point range (3.1) and the degree conditions of its plane argument. -/

@[expose] public section

namespace FrobergFourMixed

open FrobergFour.Mixed

/-- With zero-based degree indices, the third degree exceeds the plane
socle degree and its cofactor lies below that degree. -/
structure PointRangeCase (t : ℕ) (d : ℕ → ℕ) : Prop where
  third_degree : ciSectionSocle (d 0) (d 1) + 1 ≤ d 2
  first_cofactor : t - d 2 ≤ ciSectionSocle (d 0) (d 1) - 1

/-- The point range supplies full interpolation and the two numerical
inequalities used by the plane restriction argument. -/
structure FullPlaneInterpolationCase (r t : ℕ) (d : ℕ → ℕ) : Prop where
  socle_le_test : ciSectionSocle (d 0) (d 1) ≤ t
  degree_interpolates : ∀ i < r, 2 ≤ i → ciSectionSocle (d 0) (d 1) ≤ d i
  cofactor_lt_socle : t - d 2 < ciSectionSocle (d 0) (d 1)
  volume : 2 * (t - d 2 + 2) + ciSectionSocle (d 0) (d 1) ≤ 2 * t
  degree_sum : ∀ i < r, 2 ≤ i → ∀ j < r, 2 ≤ j → t + 2 ≤ d i + d j

/-- The inequalities at the end of Section 5 follow from (3.1), sortedness,
and the fact that degrees under consideration are below the test degree. -/
theorem PointRangeCase.fullPlaneInterpolation {r t : ℕ} {d : ℕ → ℕ}
    (hpoint : PointRangeCase t d) (hr : 2 < r)
    (hord : ∀ ⦃i j⦄, i ≤ j → j < r → d i ≤ d j)
    (hmin : ∀ i < r, 2 ≤ d i) (hact : ∀ i < r, d i < t) :
    FullPlaneInterpolationCase r t d := by
  have hρ : 2 ≤ ciSectionSocle (d 0) (d 1) := by
    unfold ciSectionSocle
    have h₀ := hmin 0 (by omega)
    have h₁ := hmin 1 (by omega)
    omega
  have h₂ := hact 2 hr
  obtain ⟨hd, hy⟩ := hpoint
  refine ⟨by omega, ?_, by omega, by omega, ?_⟩
  · intro i hi h₂i
    exact (by omega : ciSectionSocle (d 0) (d 1) ≤ d 2).trans (hord h₂i hi)
  · intro i hi h₂i j hj h₂j
    exact (by omega : t + 2 ≤ d 2 + d 2).trans (Nat.add_le_add (hord h₂i hi) (hord h₂j hj))

end FrobergFourMixed

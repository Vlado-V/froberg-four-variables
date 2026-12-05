module

public import FrobergFour.Mixed.CutoffGeometry

/-! Assembling the remaining Pfaffian and plane specialization estimates
after the numerical case split. -/

@[expose] public section

noncomputable section

open scoped BigOperators

namespace FrobergFourMixed

universe u

/-- The hypotheses carried by either degree test after degree induction
and the elimination of linear and inactive equations. -/
structure NonlinearDegreeTest {s : ℕ} (D : Fin (4+(s+2)) → ℕ) (t : ℕ) : Prop where
  sorted : Monotone D
  induction : SmallerDegreeFormula D
  cutoff : IsCutoffTest (by omega) D t
  minimum : ∀ i, 2 ≤ D i
  active : ∀ i, D i < t
  afterEarly : 2 * D 0 - 2 ≤ t

/-- Either of the two outcomes of the Pfaffian perturbation is sufficient
for the four-variable Hilbert-function test. -/
theorem NonlinearDegreeTest.upper_of_pfaffian_vanishing {s t : ℕ}
    {D : Fin (4+(s+2)) → ℕ} (h : NonlinearDegreeTest D t)
    (hvanish : genericHilbertFunction 4 D t = 0 ∨ genericFirstKoszulHomology 4 D t = 0) :
    genericHilbertFunction 4 D t ≤ predictedHilbertFunction 4 D t := by
  rw [predictedHilbertFunction_at_cutoff _ D h.cutoff]
  apply genericHilbertFunction_le_signedPositive_of_quotient_or_homology_zero (by decide : 0 < 3) D
    (fun i => (by decide : 0 < 2).trans_le (h.minimum i)) (by omega)
    (fun _ => FrobergFour.Mixed.Ternary.genericHilbertFunction_ternary) t _ hvanish
  rcases h.cutoff with hi | hi <;> omega

/-- In each plane branch only a negative defect at a retained segment
requires an infinitesimal variation of the forms. -/
def PlaneDefectBound {r p : ℕ} (D : Fin r → ℕ) (hp : p ≤ r) (t : ℕ) : Prop :=
  ∀ m (hm : m < r-p),
    NegativePlaneDefect (planeRetainedDegrees D hp) (planeTailDegrees D hp) hm t →
    genericHilbertFunction 4 D t ≤ predictedHilbertFunction 4 D t

private theorem NonlinearDegreeTest.of_plane_defect {s p t : ℕ} {D : Fin (4+(s+2)) → ℕ}
    (h : NonlinearDegreeTest D t) (hp : p ≤ 4+(s+2)) (hp3 : p < 3)
    (hpairs : ∀ i j : Fin ((4+(s+2))-p), i < j →
      t+2 ≤ planeTailDegrees D hp i + planeTailDegrees D hp j)
    (hbound : PlaneDefectBound D hp t) :
    genericHilbertFunction 4 D t ≤ predictedHilbertFunction 4 D t := by
  have hpos : 0 < t := Nat.zero_lt_of_lt (h.active 0)
  rcases cutoff_plane_bound_or_defect D (by omega) hp hp3 h.cutoff h.minimum hpos
    h.induction hpairs with upper | ⟨m, hm, defect⟩
  · exact upper
  · exact hbound m hm defect

theorem NonlinearDegreeTest.of_full_plane_interpolation {s t : ℕ} {D : Fin (4+(s+2)) → ℕ}
    (h : NonlinearDegreeTest D t) (hfull : FullPlaneInterpolationCase (4+(s+2)) t (degreeAt D))
    (hbound : PlaneDefectBound D (by omega : 2 ≤ 4+(s+2)) t) :
    genericHilbertFunction 4 D t ≤ predictedHilbertFunction 4 D t := by
  apply h.of_plane_defect (by omega : 2 ≤ 4+(s+2)) (by decide) _ hbound
  intro i j _
  have hi := i.isLt
  have hj := j.isLt
  rw [tailDegree_eq_degreeAt, tailDegree_eq_degreeAt]
  exact hfull.degree_sum (2+i.val) (by omega) (by omega) (2+j.val) (by omega) (by omega)

/-- The high-degree point chart, the early range, reflection, both elementary
plane bounds and the full ternary theorem have already been applied here. -/
theorem mainStatement_of_remaining_specializations
    (signed : ∀ {s t : ℕ} (D : Fin (4+(s+2)) → ℕ), NonlinearDegreeTest D t →
      SignedPfaffianCase (4+(s+2)) t (degreeAt D) →
      genericHilbertFunction 4 D t ≤ predictedHilbertFunction 4 D t)
    (positive : ∀ {s t k : ℕ} (D : Fin (4+(s+2)) → ℕ), NonlinearDegreeTest D t →
      PositivePfaffianCase (4+(s+2)) t k (degreeAt D) →
      genericHilbertFunction 4 D t ≤ predictedHilbertFunction 4 D t)
    (fullPlane : ∀ {s t : ℕ} (D : Fin (4+(s+2)) → ℕ), NonlinearDegreeTest D t →
      FullPlaneInterpolationCase (4+(s+2)) t (degreeAt D) →
      PlaneDefectBound D (by omega : 2 ≤ 4+(s+2)) t)
    (ordinary : ∀ {s t : ℕ} (D : Fin (4+(s+2)) → ℕ), NonlinearDegreeTest D t →
      2*t ≤ (∑ i : Fin 4, (D (i.castAdd (s+2))-1)) →
      degreeAt D 0 + degreeAt D 1 - 2 ≤ t → PlaneDefectBound D (by omega : 2 ≤ 4+(s+2)) t)
    (curve : ∀ {s t : ℕ} (D : Fin (4+(s+2)) → ℕ), NonlinearDegreeTest D t →
      t < degreeAt D 0 + degreeAt D 1 - 2 → PlaneDefectBound D (by omega : 1 ≤ 4+(s+2)) t) :
    MainStatement.{u} := by
  apply mainStatement_of_plane_and_pfaffian_bounds FrobergFour.Mixed.Ternary.genericHilbertFunction_ternary
  intro s D hsort hind t hcut hmin hact hearly hcases
  have ctx : NonlinearDegreeTest D t := ⟨hsort, hind, hcut, hmin, hact, hearly⟩
  rcases hcases with hsum | hmid
  · rcases pfaffianCases_of_geometricRanges D hsort hmin hsum with
      high | hsigned | ⟨k, hpositive⟩ | hpoint
    · exact genericHilbertFunction_high_at_cutoff D hcut (fun i => by have := hmin i; omega)
        (fun i => (hact i).le) high
    · exact signed D ctx hsigned
    · exact positive D ctx hpositive
    · have hfull := hpoint.fullPlaneInterpolation (by omega : 2 < 4+(s+2))
        (fun {_ _} hij hj => degreeAt_mono hsort hij hj)
        (fun i hi => by simpa only [degreeAt, dite_eq_left hi] using hmin ⟨i, hi⟩)
        (fun i hi => by simpa only [degreeAt, dite_eq_left hi] using hact ⟨i, hi⟩)
      exact ctx.of_full_plane_interpolation hfull (fullPlane D ctx hfull)
  · by_cases stable : degreeAt D 0 + degreeAt D 1 - 2 ≤ t
    · exact ctx.of_plane_defect (by omega : 2 ≤ 4+(s+2)) (by decide)
        (cutoff_midpoint_tail_pairs hsort hmin hmid) (ordinary D ctx hmid stable)
    · exact ctx.of_plane_defect (by omega : 1 ≤ 4+(s+2)) (by decide)
        (cutoff_curve_tail_pairs hsort (lt_of_not_ge stable)) (curve D ctx (lt_of_not_ge stable))

end FrobergFourMixed

module

public import FrobergFour.Mixed.RankThreeCutoff
public import FrobergFour.Mixed.RankThreeShiftsFromCutoff

/-! Combining the middle-degree cutoff with the line-bundle twists of Lemma 4.2. -/

@[expose] public section

noncomputable section

open scoped BigOperators

namespace FrobergFourMixed

universe u

/-- At a nonvanishing middle-degree test the low-degree prefix determines
a rank-three presentation with the required row shifts. -/
theorem NonlinearDegreeTest.rankThreeShifts {s t : ℕ} {D : Fin (4+(s+2)) → ℕ}
    (ctx : NonlinearDegreeTest D t)
    (hcase : RankThreeMiddleCase (4+(s+2)) t (degreeAt D))
    (hnz : genericHilbertFunction 4 D t ≠ 0) :
    ∃ h, 1 ≤ h ∧ h ≤ 4+(s+2) ∧
      (∀ i < h, degreeAt D i ≤ pfaffianHalf t) ∧
      (∀ i < 4+(s+2), h ≤ i → pfaffianHalf t < degreeAt D i) ∧
      RankThree.Shifts (degreeAt D) h t := by
  obtain ⟨h, hpos, hle, hlo, hhi, hweight⟩ := hcase.split
  have hD : (fun i : Fin (4+(s+2)) => degreeAt D i.val) = D := funext (degreeAt_fin D)
  refine ⟨h, hpos, hle, hlo, hhi, RankThree.shifts_at_cutoff (degreeAt D) (by omega) ?_
    ?_ (fun {_ _} hij hj => degreeAt_mono ctx.sorted hij hj) ?_ ?_ ?_
    hpos hle hlo hcase.first_three hweight⟩
  · rw [hD]
    exact ctx.cutoff
  · intro i hi
    change 2 ≤ degreeAt D (⟨i, hi⟩ : Fin (4+(s+2))).val
    rw [degreeAt_fin]
    exact ctx.minimum ⟨i, hi⟩
  · intro i hi
    change degreeAt D (⟨i, hi⟩ : Fin (4+(s+2))).val < t
    rw [degreeAt_fin]
    exact ctx.active ⟨i, hi⟩
  · rw [hD]
    exact Nat.pos_of_ne_zero hnz
  · simpa only [degreeAt_fin, SmallerDegreeFormula] using ctx.induction

/-- It suffices to prove the middle-degree vanishing for the presentations
given by Lemma 4.2 and to prove the three plane incidence bounds. -/
theorem mainStatement_of_rankThreeShifts_and_plane_bounds
    (bundle : ∀ {s t h : ℕ} (D : Fin (4+(s+2)) → ℕ), NonlinearDegreeTest D t →
      RankThreeMiddleCase (4+(s+2)) t (degreeAt D) →
      1 ≤ h → h ≤ 4+(s+2) →
      (∀ i < h, degreeAt D i ≤ pfaffianHalf t) →
      (∀ i < 4+(s+2), h ≤ i → pfaffianHalf t < degreeAt D i) →
      RankThree.Shifts (degreeAt D) h t →
      genericHilbertFunction 4 D t ≠ 0 → genericFirstKoszulHomology 4 D t = 0)
    (fullPlane : ∀ {s t : ℕ} (D : Fin (4+(s+2)) → ℕ), NonlinearDegreeTest D t →
      FullPlaneInterpolationCase (4+(s+2)) t (degreeAt D) →
      PlaneDefectBound D (by omega : 2 ≤ 4+(s+2)) t)
    (ordinary : ∀ {s t : ℕ} (D : Fin (4+(s+2)) → ℕ), NonlinearDegreeTest D t →
      2*t ≤ (∑ i : Fin 4, (D (i.castAdd (s+2))-1)) →
      degreeAt D 0 + degreeAt D 1 - 2 ≤ t → PlaneDefectBound D (by omega : 2 ≤ 4+(s+2)) t)
    (curve : ∀ {s t : ℕ} (D : Fin (4+(s+2)) → ℕ), NonlinearDegreeTest D t →
      t < degreeAt D 0 + degreeAt D 1 - 2 → PlaneDefectBound D (by omega : 1 ≤ 4+(s+2)) t) :
    MainStatement.{u} := by
  refine mainStatement_of_rankThree_and_plane_bounds ?_ fullPlane ordinary curve
  intro s t D ctx hcase hnz
  obtain ⟨h, hpos, hle, hlo, hhi, hshifts⟩ := ctx.rankThreeShifts hcase hnz
  exact bundle D ctx hcase hpos hle hlo hhi hshifts hnz

end FrobergFourMixed

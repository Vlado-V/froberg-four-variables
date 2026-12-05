module

public import FrobergFour.Mixed.CutoffBranches
public import FrobergFour.Mixed.PfaffianSignedLayout

/-! The degree test on the original ordered tuple supplies the exact input
of the two weighted Pfaffian constructions. -/

@[expose] public section

namespace FrobergFourMixed.NonlinearDegreeTest

variable {s t : ℕ} {D : Fin (4+(s+2)) → ℕ} (h : NonlinearDegreeTest D t)

include h

theorem atDegree_sorted {i j : ℕ} (hij : i ≤ j) (hj : j < 4+(s+2)) :
    degreeAt D i ≤ degreeAt D j := degreeAt_mono h.sorted hij hj

theorem atDegree_minimum (i : ℕ) (hi : i < 4+(s+2)) : 2 ≤ degreeAt D i := by
  simpa only [degreeAt, dite_eq_left hi] using h.minimum ⟨i, hi⟩

theorem atDegree_active (i : ℕ) (hi : i < 4+(s+2)) : degreeAt D i < t := by
  simpa only [degreeAt, dite_eq_left hi] using h.active ⟨i, hi⟩

theorem signedLayout (hsigned : SignedPfaffianCase (4+(s+2)) t (degreeAt D)) :
    Nonempty (SignedPfaffianLayout (4+(s+2)) (pfaffianHalf t + 1) (degreeAt D)) :=
  hsigned.exists_layout (by omega) (fun _ _ hij hj => h.atDegree_sorted hij hj)

/-- The signed middle-degree window uses the shift `2*(⌈t/2⌉+1)`. -/
theorem signedTheta_window :
    let θ := 2 * (pfaffianHalf t + 1)
    4 ≤ θ ∧ θ - 4 < t ∧ t ≤ θ - 2 := by
  dsimp only
  have hmin := h.atDegree_minimum 0 (by omega)
  have hact := h.atDegree_active 0 (by omega)
  obtain ⟨hl, hu⟩ := pfaffianHalf_bounds t
  omega

/-- The positive middle-degree window uses the shift `2*⌈t/2⌉+1`. -/
theorem positiveTheta_window :
    let θ := 2 * pfaffianHalf t + 1
    4 ≤ θ ∧ θ - 4 < t ∧ t < θ := by
  dsimp only
  have hmin := h.atDegree_minimum 0 (by omega)
  have hact := h.atDegree_active 0 (by omega)
  obtain ⟨hl, hu⟩ := pfaffianHalf_bounds t
  omega

/-- Both geometric vanishing alternatives apply to the original cutoff
tuple, read by the layouts as natural-indexed degrees. -/
theorem of_degreeAt_pfaffian_vanishing
    (hvanish : genericHilbertFunction 4 (fun i : Fin (4+(s+2)) => degreeAt D i.val) t = 0 ∨
      genericFirstKoszulHomology 4 (fun i : Fin (4+(s+2)) => degreeAt D i.val) t = 0) :
    genericHilbertFunction 4 D t ≤ predictedHilbertFunction 4 D t :=
  h.upper_of_pfaffian_vanishing (by simpa only [degreeAt_fin] using hvanish)

end FrobergFourMixed.NonlinearDegreeTest

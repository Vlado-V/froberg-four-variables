module

public import FrobergFour.Mixed.PfaffianCutoffData
public import FrobergFour.Mixed.PfaffianPositiveGeneric
public import FrobergFour.Mixed.PfaffianSplitGeometry
public import FrobergFour.Mixed.PositivePfaffianMiddleDegree

/-! The positive branch of the four-variable cutoff bound. -/

@[expose] public section

noncomputable section

namespace FrobergFourMixed

open MvPolynomial
open FrobergFour.Pfaffian FrobergFour.PfaffianResolution

/-- The independent homogeneous Pfaffians and columns give a vanishing of
one of the two pieces at the tested degree. -/
theorem PositivePfaffianCase.generic_vanish
    {r t k : ℕ} {d : ℕ → ℕ} (h : PositivePfaffianCase r t k d)
    (hr : 6 ≤ r) (hd : ∀ i < r, 0 < d i) :
    genericHilbertFunction 4 (fun i : Fin r => d i.val) t = 0 ∨
      genericFirstKoszulHomology 4 (fun i : Fin r => d i.val) t = 0 := by
  let B := h.fullGenericRelation h.splitCoefficientMap
  let P := h.fullGenericExtra h.splitCoefficientMap
  have hM := h.fullGenericRelation_hasShifts h.splitCoefficientMap
  have hP := h.fullGenericExtra_hasShifts h.splitCoefficientMap
  have hSkew := h.splitRelation_skew
  have hPf := h.maximalPfaffians_homogeneous_of_shifts B hSkew hM
  have hSpan := h.projectedGeneric_span hr h.splitCoefficientMap h.splitCoefficientMap_injective
  have hChart := fullPositiveSplitPivot_geometry ℚ (positiveCaseOrder t k d) h.order_pos
    h.entryDegrees h.splitEmbedding h.generatorDegree (h.generatorDegree_pos hd)
    (by rw [← h.fullGenericRelation_split]; exact hPf)
  rw [← h.fullGenericRelation_split] at hChart
  exact h.generic_vanish_of_section_and_projection B P hSkew hPf hM hP hChart.1 hChart.2 hSpan

/-- Proposition B.4 supplies the required generic Hilbert upper bound in the
positive branch of the nonlinear degree test. -/
theorem NonlinearDegreeTest.positivePfaffian_upper
    {s t k : ℕ} {D : Fin (4 + (s + 2)) → ℕ} (h : NonlinearDegreeTest D t)
    (hp : PositivePfaffianCase (4 + (s + 2)) t k (degreeAt D)) :
    genericHilbertFunction 4 D t ≤ predictedHilbertFunction 4 D t := by
  exact h.of_degreeAt_pfaffian_vanishing (hp.generic_vanish (by omega)
    (fun i hi => (by decide : 0 < 2).trans_le (h.atDegree_minimum i hi)))

end FrobergFourMixed

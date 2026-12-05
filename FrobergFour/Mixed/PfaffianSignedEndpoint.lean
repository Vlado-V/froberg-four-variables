module

public import FrobergFour.Mixed.PfaffianSignedMiddle
public import FrobergFour.Mixed.PfaffianSplitGeometry

/-! The positive fourth signed weight branch of the nonlinear cutoff test. -/

@[expose] public section
noncomputable section

namespace FrobergFourMixed

open MvPolynomial
open FrobergFour.PfaffianHomotopy FrobergFour.PfaffianResolution

theorem generic_vanish_of_signedPfaffianCase {r t : ℕ} (D : Fin r → ℕ) (hr : 4 ≤ r)
    (hsort : Monotone D) (hpos : ∀ i, 0 < D i)
    (hc : SignedPfaffianCase r t (degreeAt D)) :
    genericHilbertFunction 4 D t = 0 ∨ genericFirstKoszulHomology 4 D t = 0 := by
  obtain ⟨L⟩ := hc.exists_layout hr (fun {_ _} hij hj => degreeAt_mono hsort hij hj)
  let V := WeightedCoefficientIndex 4 L.valueDegree
  let emb : V ↪ V := Function.Embedding.refl _
  let F := SplitPivotField ℚ L.valueDegree emb
  let c : V → F := splitPivotCoefficients ℚ L.valueDegree emb
  let a : OddIndex L.Order → ℕ := fun i => L.degrees (L.valueOrderEquiv.symm i)
  have hdegrees (i : OddIndex L.Order) : 0 < a i := by
    exact L.degrees_pos (fun j => by rw [degreeAt_fin]; exact hpos j)
      (Nat.succ_pos _) (L.valueOrderEquiv.symm i)
  obtain ⟨hSection, hField⟩ := signedSplitPivot_geometry ℚ L.omittedCount L.valueDegree emb
    a hdegrees (L.valuePfaffians_homogeneous c)
  have hSection' : ∃ u : ℕ, 0 < u ∧ hilbertFunction F 3
      (maximalPfaffianIdeal (Poly F 3) L.Order
        ((L.matrix (L.valueAlternating c) (L.valueCross c)).map (coordinateSection 3))) u = 0 := by
    rw [L.valueSectionPfaffianIdeal_eq c]
    exact hSection
  have hField' : IsField (Poly F 3 ⧸
      (maximalPfaffianIdeal (Poly F 4) L.Order (L.matrix (L.valueAlternating c) (L.valueCross c))).map
        (coordinateAtOne 3).toRingHom) := by
    rw [L.valuePfaffianIdeal_eq c]
    exact hField
  have hCross := L.splitPivot_valueCross_surjective (L.deformation_bounds (t := t) rfl).1
  have hvanish := L.generic_vanish_middleDegree_of_section (t := t) rfl
    (L.valueAlternating c) (L.valueCross c) (L.valueAlternating_skew c)
    (L.valueAlternating_isHomogeneous c) (L.valueCross_isHomogeneous c) hCross hSection' hField'
  exact (show (fun i : Fin r => degreeAt D i.val) = D from funext (degreeAt_fin D)) ▸ hvanish

theorem NonlinearDegreeTest.of_signedPfaffianCase {s t : ℕ} {D : Fin (4+(s+2)) → ℕ}
    (h : NonlinearDegreeTest D t) (hc : SignedPfaffianCase (4+(s+2)) t (degreeAt D)) :
    genericHilbertFunction 4 D t ≤ predictedHilbertFunction 4 D t :=
  h.upper_of_pfaffian_vanishing (generic_vanish_of_signedPfaffianCase D (by omega) h.sorted
    (fun i => (by decide : 0 < 2).trans_le (h.minimum i)) hc)

end FrobergFourMixed

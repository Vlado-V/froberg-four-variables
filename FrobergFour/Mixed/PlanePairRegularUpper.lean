module

public import FrobergFour.Mixed.PlanePairRegularRank
public import FrobergFour.Mixed.PlanePairRetainedCoordinates

/-! The ordinary two-equation plane bound via the regular annihilator
and the independent coordinates of the actual retained equations. -/

@[expose] public section

noncomputable section

namespace FrobergFourMixed

open FrobergFour.Mixed PlaneInductionTuple

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
/-- Independent retained coordinates give the revised ordinary plane rank
on the same lowered tuple used in the Hilbert induction. -/
theorem planePair_ordinary_rank_via_regular_quotient {s m t : ℕ}
    (d : Fin 2 → ℕ) (e : Fin (s+2) → ℕ) (hm : m < s+2) (htwo : 2 ≤ t)
    (hretain : 2 ≤ m) (hd : ∀ i, 2 ≤ d i) (hdorder : d 0 ≤ d 1) (hde : d 1 ≤ e 0)
    (he : Monotone e) (ht : ciSectionSocle (d 0) (d 1) ≤ t)
    (hact : ∀ i, e i < t) (hmiddle : 2*t+4 ≤ d 0+d 1+e 0+e 1) :
    PlaneRankAt d e hm.le htwo hact := by
  let a := planeRetainedDegrees e hm.le
  let l := loweredMoving e hm.le
  let pick : Fin 2 ↪ Fin m := Fin.castLEEmb hretain
  have hdpos (i : Fin 2) : 0 < d i := (by decide : 0 < 2).trans_le (hd i)
  let C := planePairMultiplicationCoordinates d a l hdpos
  have hind := planePairRetainedCoordinates_independent d a l hdpos
  refine planePair_ordinary_rank_of_regular_quotient d e hm htwo hretain hd hdorder hde he ht
    hact hmiddle C ?_
  let E : (Σ i : Fin 2, Fin (C.dim ((a ∘ pick) i))) ↪ Σ i : Fin m, Fin (C.dim (a i)) :=
    pick.sigmaMap (fun i => Function.Embedding.refl (Fin (C.dim (a (pick i)))))
  exact hind.comp E E.injective

/-- The revised ordinary plane argument gives the required bound in the
original degree, with the same maximal retained prefix. -/
theorem planePair_ordinary_upper_via_regular_quotient {s m t : ℕ}
    (d : Fin 2 → ℕ) (e : Fin (s+2) → ℕ) (hm : m < s+2)
    (hd : ∀ i, 2 ≤ d i) (hdorder : d 0 ≤ d 1) (hde : d 1 ≤ e 0)
    (he : Monotone e) (ht : ciSectionSocle (d 0) (d 1) ≤ t)
    (hact : ∀ i, e i < t) (hmiddle : 2*t+4 ≤ d 0+d 1+e 0+e 1)
    (hprior : ∀ w < t, 0 < predictionCoefficient 4 (Fin.append d e) w)
    (hind : SmallerDegreeFormula (Fin.append d e)) (hdefect : NegativePlaneDefect d e hm t) :
    genericHilbertFunction 4 (Fin.append d e) t ≤ predictedHilbertFunction 4 (Fin.append d e) t := by
  have htwo : 2 ≤ t := ((hd 1).trans hde).trans (hact 0).le
  have hretain := planePair_retained_count_of_defect d e hm hd hdorder hde he ht hact hmiddle hdefect
  exact planePair_ordinary_upper_of_rank d e hm htwo hd hdorder hde he ht hact hmiddle
    hprior hind hdefect
    (planePair_ordinary_rank_via_regular_quotient d e hm htwo hretain hd hdorder hde he ht hact hmiddle)

end FrobergFourMixed

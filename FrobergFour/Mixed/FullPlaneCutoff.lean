module

public import FrobergFour.Mixed.CutoffBranches
public import FrobergFour.Mixed.PlanePairFullBound

/-! Applying the full-evaluation plane bound to the ordered cutoff tuple. -/

@[expose] public section

noncomputable section

namespace FrobergFourMixed

open FrobergFour.Mixed
open scoped BigOperators

/-- The point range supplies the required negative-defect bound on the
original tuple in the degree induction. -/
theorem NonlinearDegreeTest.fullPlaneDefectBound {s t : ℕ} {D : Fin (4+(s+2)) → ℕ}
    (h : NonlinearDegreeTest D t) (hfull : FullPlaneInterpolationCase (4+(s+2)) t (degreeAt D)) :
    PlaneDefectBound D (by omega : 2 ≤ 4+(s+2)) t := by
  intro m hm hdef
  have hp : 2 ≤ 4+(s+2) := by omega
  let d := planeRetainedDegrees D hp
  let e := planeTailDegrees D hp
  let σ := finCongr (Nat.add_sub_of_le hp)
  have hsplit : Fin.append d e = D ∘ σ := append_planeRetained_tail D hp
  have hsum : (∑ i, Fin.append d e i) = ∑ i, D i := by
    rw [hsplit]
    exact Equiv.sum_comp σ D
  have hin : SmallerDegreeFormula (Fin.append d e) := fun r g hg hl =>
    h.induction r g hg (hl.trans_eq hsum)
  have hprior (v : ℕ) (hv : v < t) : 0 < predictionCoefficient 4 (Fin.append d e) v := by
    rw [hsplit, predictionCoefficient, predictionSeries_reindex]
    apply predictionCoefficient_pos_of_lt_firstNonpositive (by omega : 4 ≤ 4+(s+2)) D
    rcases h.cutoff with hc | hc <;> omega
  have htwo : 2 ≤ t := (h.minimum 0).trans (h.active 0).le
  have hd (i) : 0 < d i := (by decide : 0 < 2).trans_le (h.minimum (i.castLE hp))
  have he (i) : 2 ≤ e i := h.minimum (planeTailIndex hp i)
  have ha (i) : e i < t := h.active (planeTailIndex hp i)
  have hs : Monotone e := fun i j hij => h.sorted (show planeTailIndex hp i ≤ planeTailIndex hp j from
    Nat.add_le_add_left hij 2)
  have hfixed (i : Fin 2) : d i = degreeAt D i.val := (degreeAt_fin D (i.castLE hp)).symm
  have hrho : ciSectionSocle (d 0) (d 1) = ciSectionSocle (degreeAt D 0) (degreeAt D 1) := by
    rw [hfixed 0, hfixed 1]
    rfl
  have hinterp (i) : ciSectionSocle (d 0) (d 1) ≤ e i := by
    dsimp only [e]
    rw [hrho, tailDegree_eq_degreeAt]
    exact hfull.degree_interpolates _ (by have := i.isLt; omega) (by omega)
  have hpair (i j : Fin _) (_ : i < j) : t + 2 ≤ e i + e j := by
    dsimp only [e]
    rw [tailDegree_eq_degreeAt, tailDegree_eq_degreeAt]
    exact hfull.degree_sum _ (by have := i.isLt; omega) (by omega)
      _ (by have := j.isLt; omega) (by omega)
  have hy : t - e ⟨0, Nat.zero_lt_of_lt hm⟩ < ciSectionSocle (d 0) (d 1) := by
    dsimp only [e]
    rw [hrho, tailDegree_eq_degreeAt]
    exact hfull.cofactor_lt_socle
  have hvol : 2 * (t - e ⟨0, Nat.zero_lt_of_lt hm⟩ + 2) + ciSectionSocle (d 0) (d 1) ≤ 2 * t := by
    dsimp only [e]
    rw [hrho, tailDegree_eq_degreeAt]
    exact hfull.volume
  have hh := planeDefect_upper_of_fullEvaluation d e hm htwo hd he ha hs
    (hrho.trans_le hfull.socle_le_test) hinterp hy hpair hvol hprior hin hdef
  rwa [hsplit, genericHilbertFunction_reindex, predictedHilbertFunction_reindex] at hh

end FrobergFourMixed

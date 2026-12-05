module

public import FrobergFour.Mixed.CutoffGeometry
public import FrobergFour.Mixed.PlaneRankBound
public import FrobergFour.Mixed.PlaneRetainedInjectivity

/-! The first-order estimate for a retained segment in the original tuple. -/

@[expose] public section

noncomputable section

namespace FrobergFourMixed

open PlaneInductionTuple
open scoped BigOperators

variable {p m s : ℕ} (d : Fin p → ℕ) (e : Fin s → ℕ)

abbrev loweredMoving (hm : m ≤ s) (j : Fin (s-m)) := planeTailDegrees e hm j - 1

theorem retainedCofactorDegree {t : ℕ} (hm : m ≤ s) (ht : 2 ≤ t) (hact : ∀ i, e i < t)
    (i : Fin m) : planeRetainedDegrees e hm i + (t-1-planeRetainedDegrees e hm i) = 1+(t-2) := by
  have h := hact (i.castLE hm)
  change e (i.castLE hm) + (t-1-e (i.castLE hm)) = 1+(t-2)
  omega

theorem loweredCofactorDegree {t : ℕ} (hm : m ≤ s) (ht : 2 ≤ t) (hact : ∀ i, e i < t)
    (j : Fin (s-m)) : loweredMoving e hm j + (t-1-loweredMoving e hm j) = 1+(t-2) := by
  have h := hact (planeTailIndex hm j)
  change (e (planeTailIndex hm j)-1) + (t-1-(e (planeTailIndex hm j)-1)) = 1+(t-2)
  omega

/-- The rank of the actual deformation map on the retained initial segment. -/
def PlaneRankAt {t : ℕ} (hm : m ≤ s) (ht : 2 ≤ t) (hact : ∀ i, e i < t) : Prop :=
  PlaneRank d (planeRetainedDegrees e hm) (loweredMoving e hm)
    (retainedCofactorDegree e hm ht hact) (loweredCofactorDegree e hm ht hact)

theorem raisedDegrees_split (hm : m ≤ s) (he : ∀ i, 0 < e i) :
    raisedDegrees d (planeRetainedDegrees e hm) (loweredMoving e hm) =
      Fin.append d e ∘ finCongr (by omega : p+(m+(s-m)) = p+s) := by
  have htail : (fun j => 1 + loweredMoving e hm j) = planeTailDegrees e hm := by
    simpa only [loweredMoving, Nat.add_comm 1] using planeTail_lowered_add_one hm he
  rw [raisedDegrees, htail, append_planeRetained_tail e hm, Fin.append_cast_right]
  funext i
  exact congrArg (Fin.append d e) (Fin.ext rfl)

/-- At a negative specialization defect, the preceding signed inequality
and a plane rank witness give the desired bound for the original list. -/
theorem planeDefect_upper_of_split_rank {t : ℕ} (hp : p < 3) (hm : m < s) (ht : 2 ≤ t)
    (hd : ∀ i, 0 < d i) (he : ∀ i, 2 ≤ e i) (hact : ∀ i, e i < t)
    (hpairs : ∀ i j, i < j → t+2 ≤ e i+e j)
    (hprior : ∀ w < t, 0 < predictionCoefficient 4 (Fin.append d e) w)
    (hind : SmallerDegreeFormula (Fin.append d e)) (hdef : NegativePlaneDefect d e hm t)
    (hprev : predictionCoefficient 4 (Fin.append d e) t ≤
      predictionCoefficient 4 (degrees d (planeRetainedDegrees e hm.le) (loweredMoving e hm.le)) (t-2))
    (hrank : PlaneRankAt d e hm.le ht hact) :
    genericHilbertFunction 4 (Fin.append d e) t ≤ predictedHilbertFunction 4 (Fin.append d e) t := by
  let a := planeRetainedDegrees e hm.le
  let l := loweredMoving e hm.le
  have hl (j) : 0 < l j := planeTail_lowered_pos hm.le he j
  have ha (i) : 0 < a i := (by decide : 0 < 2).trans_le (he (i.castLE hm.le))
  have hpos : ∀ i, 0 < e i := fun i => (by decide : 0 < 2).trans_le (he i)
  have hlowPos (i : Fin (p+m+(s-m))) : 0 < degrees d a l i := by
    induction i using Fin.addCases with
    | right j => simpa only [degrees, Fin.append_right] using hl j
    | left i =>
        simp only [degrees, Fin.append_left]
        induction i using Fin.addCases with
        | left j => simpa only [Fin.append_left] using hd j
        | right j => simpa only [Fin.append_right] using ha j
  have hlow := hind _ (degrees d a l) hlowPos (degreeSum_planeSplit_lowered_lt d e hm hpos)
  let σ := finCongr (by omega : p+(m+(s-m)) = p+s)
  have hraised : raisedDegrees d a l = Fin.append d e ∘ σ := raisedDegrees_split d e hm.le hpos
  have hcoeff (w) : predictionCoefficient 4 (raisedDegrees d a l) w =
      predictionCoefficient 4 (Fin.append d e) w := by
    rw [hraised, predictionCoefficient, predictionSeries_reindex, predictionCoefficient]
  obtain ⟨hz, _, hplane, hV⟩ := hdef
  have hprevDegree : 1+(t-2) = t-1 := by omega
  have htarget : 1+(1+(t-2)) = t := by omega
  have hpair (i j : Fin (m+(s-m))) (hij : i<j) : 1+(t-2) < Fin.append a l i+Fin.append a l j := by
    rw [hprevDegree]
    exact planeRetained_append_lowered_noPair hm.le (t := t) (by omega)
      (fun i j hij => by have := hpairs i j hij; omega) i j hij
  have hf := retainedCofactorDegree e hm.le ht hact
  have hg := loweredCofactorDegree e hm.le ht hact
  have hir := retainedPlaneMultiplication_injective d a l hp.le hd ha hf
    (fun i j hij => by
      have h := hpairs (i.castLE hm.le) (j.castLE hm.le) hij
      change 1 + (t-2) < e (i.castLE hm.le) + e (j.castLE hm.le)
      omega)
    (fun u hu => hplane u (by omega))
  have h := generic_upper_of_planeRank d a l hp hd ha (t-2) hf hg hpair
    (by rwa [htarget]) (fun u hu => hplane u (by omega))
    (by rw [htarget, hcoeff]; exact hV) (by rw [htarget, hcoeff]; exact hprev)
    (fun u _ => hlow u) hir hrank
  rw [htarget, hcoeff, hraised, genericHilbertFunction_reindex] at h
  rwa [prediction_eq_toNat_of_priorPositive hprior]

end FrobergFourMixed

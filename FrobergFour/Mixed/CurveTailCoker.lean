module

public import FrobergFour.Mixed.CurveTailIndices
public import FrobergFour.Mixed.CurvePlaneSection

/-! The incidence budget for the actual normalized curve cokernel. -/

@[expose] public section

noncomputable section

namespace FrobergFourMixed

open FrobergFour.Mixed PlaneInductionTuple Module
open scoped BigOperators

variable {r m t a : ℕ} {e : Fin r → ℕ} {hm : m < r}

/-- The normalized retained cokernel has the dimension predicted at the
original deformation degree. -/
theorem curveRetainedCoker_finrank_normalized
    (ht : 2 ≤ t) (hact : ∀ i, e i < t) (he : ∀ i, 0 < e i) (ha : 0 < a)
    (hdef : NegativePlaneDefect (fun _ : Fin 1 => a) e hm t) :
    let d : Fin 1 → ℕ := fun _ => a
    let b := planeRetainedDegrees e hm.le
    let l := loweredMoving e hm.le
    let hf := retainedCofactorDegree e hm.le ht hact
    finrank (F d b l) (sectionGrade d b l (1 + (1 + (t - 2))) ⧸ curveRetainedImage d b l hf) =
      (predictionCoefficient 3 (Fin.append d b) t).toNat := by
  let d : Fin 1 → ℕ := fun _ => a
  let b := planeRetainedDegrees e hm.le
  let l := loweredMoving e hm.le
  let hf := retainedCofactorDegree e hm.le ht hact
  have hprior : ∀ v ≤ 1 + (1 + (t - 2)), 0 < predictionCoefficient 3 (Fin.append d b) v := by
    rw [curveTargetDegree_eq ht]
    exact hdef.2.2.1
  have hz := curveRetainedCoker_finrank d b l hf (fun _ => ha)
    (fun i => he (i.castLE hm.le)) hprior
  calc
    _ = (predictionCoefficient 3 (Fin.append d b) (1 + (1 + (t - 2)))).toNat := by
      simpa only [Int.toNat_natCast] using congrArg Int.toNat hz
    _ = _ := by rw [curveTargetDegree_eq ht]

/-- The dimension of the actual cokernel equals the numerical incidence
budget after subtracting the retained cofactors. -/
theorem CurveDegreeData.retainedCoker_finrank (h : CurveDegreeData e hm a t)
    (ht : 2 ≤ t) (hact : ∀ i, e i < t) (he : ∀ i, 0 < e i) (ha : 0 < a)
    (hdef : NegativePlaneDefect (fun _ : Fin 1 => a) e hm t) :
    let d : Fin 1 → ℕ := fun _ => a
    let b := planeRetainedDegrees e hm.le
    let l := loweredMoving e hm.le
    let hf := retainedCofactorDegree e hm.le ht hact
    finrank (F d b l) (sectionGrade d b l (1 + (1 + (t - 2))) ⧸ curveRetainedImage d b l hf) =
      (predictionCoefficient 3 d t).toNat - ∑ i ∈ Finset.range m, ternaryNat (curveCofactor e t i) :=
  (curveRetainedCoker_finrank_normalized ht hact he ha hdef).trans h.targetSize

end FrobergFourMixed

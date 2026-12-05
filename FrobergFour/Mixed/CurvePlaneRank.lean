module

public import FrobergFour.Mixed.CurveDirectionalConstraints
public import FrobergFour.Mixed.CurvePlaneSection
import Lean.Elab.Tactic.Omega

/-! The curve incidence rank estimate gives the rank required for the actual
universal lowered tuple of the degree induction. -/

@[expose] public section

noncomputable section

namespace FrobergFourMixed.PlaneInductionTuple

open FrobergFourMixed FrobergFour.Mixed Module Matrix Cardinal

variable {m k : ℕ} (d : Fin 1 → ℕ) (a : Fin m → ℕ) (e : Fin k → ℕ)
variable {c : Fin m → ℕ} {b : Fin k → ℕ} {t : ℕ}

/-- The positive-defect strata suffice for the actual curve deformation rank
condition used by the mixed degree induction. -/
theorem planeRank_of_curvePositiveStrata
    (hf : ∀ i, a i + c i = t) (hg : ∀ j, e j + b j = t)
    {r w : Type*} [Fintype r] [DecidableEq r] [Fintype w]
    {ι κ : Fin k → Type*} [∀ j, Fintype (ι j)] [∀ j, Fintype (κ j)]
    (bs : Basis r (F d a e) (curveRetainedImage d a e hf))
    (bu : ∀ j, Basis (ι j) (F d a e) (sectionGrade d a e (1 + e j)))
    (bc : ∀ j, Basis (κ j) (F d a e) (sectionGrade d a e (b j)))
    (bw : Basis w (F d a e) (sectionGrade d a e (1 + t)))
    (hz : 0 < finrank (F d a e) (sectionGrade d a e (1 + t) ⧸ curveRetainedImage d a e hf))
    (hstrata : CurvePositiveStrata d a e hf hg bs bu bc bw) :
    PlaneRank d a e hf hg := by
  let : Infinite (F d a e) := Infinite.of_injective (algebraMap ℚ _) (algebraMap ℚ _).injective
  let X := curveRestrictedRelations d a e hf hg
  let : FiniteDimensional (F d a e) (∀ j, sectionGrade d a e (b j)) :=
    Module.Finite.of_basis (Pi.basis bc)
  let : FiniteDimensional (F d a e) X :=
    FiniteDimensional.of_injective X.subtype X.injective_subtype
  exact exists_graded_rank_direction_of_positive_defect (sectionGrade d a e)
    (curveRaisedCofactorDegree hg) X bu bc bw
    (curveRetainedImage d a e hf) bs hz hstrata

end FrobergFourMixed.PlaneInductionTuple

namespace FrobergFourMixed

open PlaneInductionTuple Module

/-- Specialize the curve rank estimate to the exact retained segment and
lowered moving tail selected by the plane-defect branch. -/
theorem planeRankAt_of_curvePositiveStrata {m s t : ℕ}
    (d : Fin 1 → ℕ) (e : Fin s → ℕ) (hm : m < s) (ht : 2 ≤ t) (hact : ∀ i, e i < t)
    (hd : ∀ i, 0 < d i) (he : ∀ i, 0 < e i) (hdef : NegativePlaneDefect d e hm t) :
    let a := planeRetainedDegrees e hm.le
    let l := loweredMoving e hm.le
    let hf := retainedCofactorDegree e hm.le ht hact
    let hg := loweredCofactorDegree e hm.le ht hact
    ∀ {r w : Type*} [Fintype r] [DecidableEq r] [Fintype w]
      {ι κ : Fin (s - m) → Type*} [∀ j, Fintype (ι j)] [∀ j, Fintype (κ j)]
      (bs : Basis r (F d a l) (curveRetainedImage d a l hf))
      (bu : ∀ j, Basis (ι j) (F d a l) (sectionGrade d a l (1 + l j)))
      (bc : ∀ j, Basis (κ j) (F d a l) (sectionGrade d a l (t - 1 - l j)))
      (bw : Basis w (F d a l) (sectionGrade d a l (1 + (1 + (t - 2))))),
      CurvePositiveStrata d a l hf hg bs bu bc bw → PlaneRankAt d e hm.le ht hact := by
  intro a l hf hg r w _ _ _ ι κ _ _ bs bu bc bw hstrata
  have htarget : 1 + (1 + (t - 2)) = t := by omega
  have hprior : ∀ v ≤ 1 + (1 + (t - 2)),
      0 < predictionCoefficient 3 (Fin.append d a) v := by
    rw [htarget]
    exact hdef.2.2.1
  have hdim := curveRetainedCoker_finrank d a l hf hd (fun i => he (i.castLE hm.le)) hprior
  have hz := hprior _ le_rfl
  rw [← hdim] at hz
  exact planeRank_of_curvePositiveStrata d a l hf hg bs bu bc bw (by exact_mod_cast hz) hstrata

end FrobergFourMixed

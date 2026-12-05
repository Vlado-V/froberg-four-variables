module

public import FrobergFour.Mixed.CurveDeformationBound

/-! Index comparisons for the retained and moving equations in the
canonical curve deformation. -/

@[expose] public section

noncomputable section

namespace FrobergFourMixed

open FrobergFour.Mixed
open scoped BigOperators

variable {r m t a : ℕ}

/-- The original cutoff degree written as the raised universal degree. -/
theorem curveTargetDegree_eq (ht : 2 ≤ t) : 1 + (1 + (t - 2)) = t := by omega

/-- Cofactors of the retained equations in the original test degree. -/
def curveRetainedCofactor (e : Fin r → ℕ) (hm : m ≤ r) (t : ℕ) (i : Fin m) : ℕ :=
  t - planeRetainedDegrees e hm i

/-- Lowering a moving generator and the ambient degree by one leaves
its cofactor degree unchanged. -/
def curveMovingCofactor (e : Fin r → ℕ) (hm : m ≤ r) (t : ℕ) (i : Fin (r - m)) : ℕ :=
  t - planeTailDegrees e hm i

theorem curveRetainedCofactor_eq (e : Fin r → ℕ) (hm : m ≤ r)
    (hact : ∀ i, e i < t) (i : Fin m) :
    curveRetainedCofactor e hm t i = 1 + (t - 1 - planeRetainedDegrees e hm i) := by
  have hi := hact (i.castLE hm)
  change t - e (i.castLE hm) = 1 + (t - 1 - e (i.castLE hm))
  omega

theorem curveMovingCofactor_eq (e : Fin r → ℕ) (hm : m ≤ r)
    (he : ∀ i, 0 < e i) (i : Fin (r - m)) :
    curveMovingCofactor e hm t i = t - 1 - loweredMoving e hm i := by
  have hi := he (planeTailIndex hm i)
  change t - e (planeTailIndex hm i) = t - 1 - (e (planeTailIndex hm i) - 1)
  omega

theorem curveRaisedMoving_eq_tail (e : Fin r → ℕ) (hm : m ≤ r) (he : ∀ i, 0 < e i) :
    (fun i => 1 + loweredMoving e hm i) = planeTailDegrees e hm := by
  funext i
  have hi := he (planeTailIndex hm i)
  change 1 + (e (planeTailIndex hm i) - 1) = e (planeTailIndex hm i)
  omega

theorem curveRetained_degree_add_cofactor (e : Fin r → ℕ) (hm : m ≤ r)
    (hact : ∀ i, e i < t) (i : Fin m) :
    planeRetainedDegrees e hm i + curveRetainedCofactor e hm t i = t :=
  Nat.add_sub_of_le (hact (i.castLE hm)).le

theorem curveMoving_degree_add_cofactor (e : Fin r → ℕ) (hm : m ≤ r)
    (hact : ∀ i, e i < t) (i : Fin (r - m)) :
    planeTailDegrees e hm i + curveMovingCofactor e hm t i = t :=
  Nat.add_sub_of_le (hact (planeTailIndex hm i)).le

theorem curveRetainedCofactor_eq_index (e : Fin r → ℕ) (hm : m ≤ r) (t : ℕ) (i : Fin m) :
    curveRetainedCofactor e hm t i = curveCofactor e t i.val :=
  (curveCofactor_fin e t (i.castLE hm)).symm

theorem curveMovingCofactor_eq_index (e : Fin r → ℕ) (hm : m ≤ r) (t : ℕ) (i : Fin (r - m)) :
    curveMovingCofactor e hm t i = curveCofactor e t (m + i.val) :=
  (curveCofactor_fin e t (planeTailIndex hm i)).symm

theorem sum_curveRetainedCofactors (e : Fin r → ℕ) (hm : m ≤ r) {B : Type*}
    [AddCommMonoid B] (f : ℕ → B) :
    (∑ i : Fin m, f (t - planeRetainedDegrees e hm i)) =
      ∑ i ∈ Finset.range m, f (curveCofactor e t i) := by
  simp_rw [show ∀ i, t - planeRetainedDegrees e hm i = curveCofactor e t i.val
    from curveRetainedCofactor_eq_index e hm t]
  exact Fin.sum_univ_eq_sum_range (fun i => f (curveCofactor e t i)) m

theorem sum_curveTailCofactors (e : Fin r → ℕ) (hm : m ≤ r) {B : Type*}
    [AddCommMonoid B] (f : ℕ → B) :
    (∑ i : Fin (r - m), f (t - planeTailDegrees e hm i)) =
      ∑ i ∈ Finset.range r \ Finset.range m, f (curveCofactor e t i) := by
  let g (i : ℕ) := f (curveCofactor e t i)
  simp_rw [show ∀ i, t - planeTailDegrees e hm i = curveCofactor e t (m + i.val)
    from curveMovingCofactor_eq_index e hm t]
  rw [Fin.sum_univ_eq_sum_range (fun i => g (m + i))]
  classical
  have hs : Finset.range r \ Finset.range m =
      (Finset.range (r - m)).map (⟨fun i => m + i, fun _ _ hi => Nat.add_left_cancel hi⟩ : ℕ ↪ ℕ) := by
    ext i
    simp only [Finset.mem_sdiff, Finset.mem_range, Finset.mem_map]
    change (i < r ∧ ¬ i < m) ↔ ∃ j, j < r - m ∧ m + j = i
    constructor
    · rintro ⟨hi, hj⟩
      exact ⟨i - m, by omega, by omega⟩
    · rintro ⟨j, hj, rfl⟩
      exact ⟨by omega, by omega⟩
  rw [hs, Finset.sum_map]
  rfl

variable {e : Fin r → ℕ} {hm : m < r}

theorem CurveDegreeData.retainedCofactor_ge_split (h : CurveDegreeData e hm a t) (i : Fin m) :
    curveCofactor e t m ≤ curveRetainedCofactor e hm.le t i := by
  rw [curveRetainedCofactor_eq_index]
  exact h.decreasing i.isLt.le hm

theorem CurveDegreeData.movingCofactor_le_split (h : CurveDegreeData e hm a t) (i : Fin (r - m)) :
    curveMovingCofactor e hm.le t i ≤ curveCofactor e t m := by
  rw [curveMovingCofactor_eq_index]
  exact h.decreasing (Nat.le_add_right _ _) (planeTailIndex hm.le i).isLt

theorem CurveDegreeData.splitCofactor_bounds (h : CurveDegreeData e hm a t) :
    1 ≤ curveCofactor e t m ∧ curveCofactor e t m + 3 ≤ a ∧ curveCofactor e t m ≤ t := by
  have hx := curveCofactor_fin e t ⟨m, hm⟩
  exact ⟨h.positive m hm, h.small m hm, hx.trans_le (Nat.sub_le _ _)⟩

end FrobergFourMixed

module

public import FrobergFour.Mixed.FourVariableReduction
public import FrobergFour.Mixed.PfaffianCases
public import FrobergFour.Mixed.PlaneDescentCases
public import FrobergFour.Mixed.PlaneSplitIndex
public import FrobergFour.Mixed.PointChartBound

/-! Applying the stable three-equation point chart and plane section arguments
to the ordered tuple at the two degree tests of Proposition 2.1. -/

@[expose] public section

noncomputable section

open scoped BigOperators

namespace FrobergFourMixed

theorem predictedHilbertFunction_at_cutoff {r t : ℕ} (hr : 4 ≤ r)
    (D : Fin r → ℕ) (htest : IsCutoffTest hr D t) :
    predictedHilbertFunction 4 D t = (predictionCoefficient 4 D t).toNat := by
  apply prediction_eq_toNat_of_priorPositive
  intro v hv
  apply predictionCoefficient_pos_of_lt_firstNonpositive hr D
  rcases htest with h | h <;> omega

/-- The three fixed equations in Lemma 3.1 are the original first three
degrees, even when the length was expressed using the four-equation prefix. -/
theorem genericHilbertFunction_high_at_cutoff {s t : ℕ} (D : Fin (4+(s+2)) → ℕ)
    (htest : IsCutoffTest (by omega) D t) (hpos : ∀ i, 0 < D i)
    (hact : ∀ i, D i ≤ t) (hhigh : D 0+D 1+D 2 ≤ t+3) :
    genericHilbertFunction 4 D t ≤ predictedHilbertFunction 4 D t := by
  have hlen : 3 ≤ 4+(s+2) := by omega
  let d := planeRetainedDegrees D hlen
  let e := planeTailDegrees D hlen
  have hsoc : pointSocleDegree d ≤ t := by
    have heq : pointSocleDegree d = (D 0 - 1)+(D 1 - 1)+(D 2 - 1) := by
      simp only [pointSocleDegree, Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty,
        add_zero]
      have hd0 : d 0 = D 0 := rfl
      have hd1 : d (Fin.succ (0 : Fin 2)) = D 1 := by
        exact congrArg D (Fin.ext (by rfl))
      have hd2 : d (Fin.succ (Fin.succ (0 : Fin 1))) = D 2 := by
        apply congrArg D
        apply Fin.ext
        change 2 = 2 % (4+(s+2))
        rw [Nat.mod_eq_of_lt (by omega)]
      rw [hd0, hd1, hd2, Nat.add_assoc]
    rw [heq]
    have := hpos 0
    have := hpos 1
    have := hpos 2
    omega
  have hh := genericHilbertFunction_four_point_chart_bound d e t
    (fun i => hpos (i.castLE hlen)) hsoc (fun j => hact (planeTailIndex hlen j))
  have happ : Fin.append d e = D ∘ finCongr (Nat.add_sub_of_le hlen) :=
    append_planeRetained_tail D hlen
  rw [happ, genericHilbertFunction_reindex, predictionCoefficient, predictionSeries_reindex] at hh
  rw [predictedHilbertFunction_at_cutoff _ D htest]
  exact hh

/-- The induction hypothesis used after lowering any nonempty moving tail. -/
def SmallerDegreeFormula {r : ℕ} (D : Fin r → ℕ) : Prop :=
  ∀ (k : ℕ) (g : Fin k → ℕ), (∀ i, 0 < g i) → (∑ i, g i) < (∑ i, D i) →
    ∀ v, genericHilbertFunction 4 g v = predictedHilbertFunction 4 g v

/-- The plane quotient by the retained equations has positive dimension.
The next moving equation crosses its remaining dimension, and the full
four-variable signed coefficient lies strictly below that dimension. -/
def NegativePlaneDefect {p s m : ℕ} (d : Fin p → ℕ) (e : Fin s → ℕ)
    (hm : m < s) (t : ℕ) : Prop :=
  let retained := planeRetainedDegrees e hm.le
  let z := predictionCoefficient 3 (Fin.append d retained) t
  0 < z ∧ z ≤ shiftedSequence (predictionCoefficient 3 d) (e ⟨m, hm⟩) t ∧
    (∀ v ≤ t, 0 < predictionCoefficient 3 (Fin.append d retained) v) ∧
    predictionCoefficient 4 (Fin.append d e) t < z

theorem cutoff_plane_bound_or_defect {r p t : ℕ} (D : Fin r → ℕ)
    (hr : 4 ≤ r) (hp : p ≤ r) (hp3 : p < 3)
    (htest : IsCutoffTest hr D t) (hmin : ∀ i, 2 ≤ D i) (ht : 0 < t)
    (hind : SmallerDegreeFormula D)
    (hpairs : ∀ i j : Fin (r-p), i < j →
      t+2 ≤ planeTailDegrees D hp i + planeTailDegrees D hp j) :
    genericHilbertFunction 4 D t ≤ predictedHilbertFunction 4 D t ∨
      ∃ m, ∃ hm : m < r-p,
        NegativePlaneDefect (planeRetainedDegrees D hp) (planeTailDegrees D hp) hm t := by
  let d := planeRetainedDegrees D hp
  let e := planeTailDegrees D hp
  let σ := finCongr (Nat.add_sub_of_le hp)
  have hsplit : Fin.append d e = D ∘ σ := append_planeRetained_tail D hp
  have hsum : (∑ i, Fin.append d e i) = ∑ i, D i := by
    rw [hsplit]
    exact Equiv.sum_comp σ D
  have hprior (v : ℕ) (hv : v < t) : 0 < predictionCoefficient 4 (Fin.append d e) v := by
    rw [hsplit, predictionCoefficient, predictionSeries_reindex]
    apply predictionCoefficient_pos_of_lt_firstNonpositive hr D
    rcases htest with h | h <;> omega
  have hh := plane_upper_or_negative_specialization_defect hp3 d e t ht
    (fun i => by have := hmin (i.castLE hp); change 0 < D _; omega)
    (fun j => hmin (planeTailIndex hp j)) hpairs hprior
    (fun k g hg hlt => hind k g hg (hlt.trans_eq hsum))
  rcases hh with bound | defect
  · left
    rwa [hsplit, genericHilbertFunction_reindex, predictedHilbertFunction_reindex] at bound
  · exact Or.inr defect

theorem firstFour_sum_at {s : ℕ} (D : Fin (4+(s+2)) → ℕ)
    (hmin : ∀ i, 2 ≤ D i) :
    (∑ i : Fin 4, (D (i.castAdd (s+2)) - 1)) + 4 =
      degreeAt D 0 + degreeAt D 1 + degreeAt D 2 + degreeAt D 3 := by
  have hm (i : Fin 4) : (D (i.castAdd (s+2)) - 1) + 1 = D (i.castAdd (s+2)) :=
    Nat.sub_add_cancel (by have := hmin (i.castAdd (s+2)); omega)
  rw [show (∑ i : Fin 4, (D (i.castAdd (s+2))-1))+4 =
      ∑ i : Fin 4, ((D (i.castAdd (s+2))-1)+1) by simp [Finset.sum_add_distrib]]
  simp only [hm, Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty, add_zero]
  simp only [Nat.add_assoc]
  exact congrArg₂ (·+·) (degreeAt_fin D _).symm (congrArg₂ (·+·) (degreeAt_fin D _).symm
    (congrArg₂ (·+·) (degreeAt_fin D _).symm (degreeAt_fin D _).symm))

theorem tailDegree_eq_degreeAt {r p : ℕ} (D : Fin r → ℕ) (hp : p ≤ r)
    (j : Fin (r-p)) : planeTailDegrees D hp j = degreeAt D (p+j.val) :=
  (degreeAt_fin D (planeTailIndex hp j)).symm

theorem cutoff_midpoint_tail_pairs {s t : ℕ} {D : Fin (4+(s+2)) → ℕ} (hSort : Monotone D)
    (hmin : ∀ i, 2 ≤ D i) (hmid : 2*t ≤ (∑ i : Fin 4, (D (i.castAdd (s+2)) - 1))) :
    ∀ i j : Fin ((4+(s+2))-2), i < j →
      t+2 ≤ planeTailDegrees D (by omega : 2 ≤ 4+(s+2)) i +
        planeTailDegrees D (by omega : 2 ≤ 4+(s+2)) j := by
  intro i j hij
  have hi := i.isLt
  have hj := j.isLt
  have hij' : i.val < j.val := hij
  have hfour := firstFour_sum_at D hmin
  have h02 := degreeAt_mono hSort (by decide : 0 ≤ 2) (by omega : 2 < 4+(s+2))
  have h13 := degreeAt_mono hSort (by decide : 1 ≤ 3) (by omega : 3 < 4+(s+2))
  have hci := degreeAt_mono hSort (show 2 ≤ 2+i.val by omega) (by omega)
  have hdj := degreeAt_mono hSort (show 3 ≤ 2+j.val by omega) (by omega)
  rw [tailDegree_eq_degreeAt, tailDegree_eq_degreeAt]
  omega

theorem cutoff_curve_tail_pairs {s t : ℕ} {D : Fin (4+(s+2)) → ℕ} (hSort : Monotone D)
    (hcurve : t < degreeAt D 0 + degreeAt D 1 - 2) :
    ∀ i j : Fin ((4+(s+2))-1), i < j →
      t+2 ≤ planeTailDegrees D (by omega : 1 ≤ 4+(s+2)) i +
        planeTailDegrees D (by omega : 1 ≤ 4+(s+2)) j := by
  intro i j _
  have hi := i.isLt
  have hj := j.isLt
  have hai := degreeAt_mono hSort (show 0 ≤ 1+i.val by omega) (by omega)
  have hbj := degreeAt_mono hSort (show 1 ≤ 1+j.val by omega) (by omega)
  rw [tailDegree_eq_degreeAt, tailDegree_eq_degreeAt]
  omega

end FrobergFourMixed

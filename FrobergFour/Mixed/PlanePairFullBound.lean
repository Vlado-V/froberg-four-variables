module

public import FrobergFour.Mixed.PlaneDimensionFormula
public import FrobergFour.Mixed.PlaneDescentCases
public import FrobergFour.Mixed.PlaneSplitIndex
public import FrobergFour.Mixed.PlanePairFullRank
public import FrobergFour.Mixed.PlaneSplitRank
import Mathlib.Tactic.NormNum
import Lean.Elab.Tactic.Omega

/-! The complete-intersection plane bound for the point range at the end of
Section 5. -/

@[expose] public section

noncomputable section

open scoped BigOperators

namespace FrobergFourMixed

open FrobergFour.Mixed

private theorem planeSectionHilbert_ci_le_length {a b : ℕ}
    (ha : 0 < a) (hb : 0 < b) (u : ℕ) :
    planeSectionHilbert (fun i => ciSectionDifference a b i) u ≤ (a : ℚ) * b := by
  by_cases hu : ciSectionSocle a b ≤ u
  · exact (ci_section_hilbert_stable ha hb hu).le
  · rw [← ci_section_length ha hb]
    unfold planeSectionHilbert
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · exact Finset.range_mono (by omega)
    · intro i _ _
      exact Nat.cast_nonneg _

/-- If the four-variable signed count falls below the length of the plane
section, the summed plane contributions exceed twice that length. -/
theorem planePair_fullEvaluation_volume_excess {a b s t : ℕ}
    (ha : 0 < a) (hb : 0 < b) (e : Fin (s + 1) → ℕ)
    (ht : ciSectionSocle a b ≤ t) (hmono : Monotone e)
    (hy : t - e 0 < ciSectionSocle a b)
    (hvolume : 2 * (t - e 0 + 2) + ciSectionSocle a b ≤ 2 * t)
    (hV : surfaceCIHilbert (fun i => ciSectionDifference a b i) t -
      (∑ i, surfaceCIHilbert (fun j => ciSectionDifference a b j) (t - e i)) < (a : ℚ) * b) :
    2 * ((a : ℚ) * b) <
      ∑ i, planeSectionHilbert (fun j => ciSectionDifference a b j) (t - e i) := by
  let D (i : ℕ) : ℚ := ciSectionDifference a b i
  let B := surfaceCIHilbert D
  let P := planeSectionHilbert D
  let N := (a : ℚ) * b
  let y (i : Fin (s+1)) := t - e i
  change B t - (∑ i, B (y i)) < N at hV
  change 2 * N < ∑ i, P (y i)
  let yN (i : ℕ) := if h : i < s + 1 then y ⟨i, h⟩ else 0
  have hys (i : ℕ) (hi : i < s+1) : yN i ≤ y 0 := by
    dsimp only [yN]
    rw [dite_eq_left hi]
    exact Nat.sub_le_sub_left (hmono (Fin.zero_le _)) _
  have hsum (f : ℕ → ℚ) : (∑ i : Fin (s+1), f (y i)) = ∑ i ∈ Finset.range (s+1), f (yN i) := by
    rw [← Fin.sum_univ_eq_sum_range]
    apply Finset.sum_congr rfl
    intro i _
    unfold yN
    rw [dite_eq_left i.isLt]
  rw [hsum B] at hV
  rw [hsum P]
  exact plane_section_exception_excess ha hb ht hys hy.le hvolume hV

/-- The same volume comparison written in terms of the actual signed
predictions of the two fixed equations and the full list. -/
theorem planePair_signed_fullEvaluation_excess {s t : ℕ}
    (d : Fin 2 → ℕ) (hd : ∀ i, 0 < d i) (e : Fin (s + 1) → ℕ)
    (ht : ciSectionSocle (d 0) (d 1) ≤ t) (hdeg : ∀ i, e i ≤ t)
    (hmono : Monotone e)
    (hy : t - e 0 < ciSectionSocle (d 0) (d 1))
    (hpairs : ∀ i j, i < j → t + 2 ≤ e i + e j)
    (hvolume : 2 * (t - e 0 + 2) + ciSectionSocle (d 0) (d 1) ≤ 2 * t)
    (hV : predictionCoefficient 4 (Fin.append d e) t < predictionCoefficient 3 d t) :
    2 * predictionCoefficient 3 d t <
      ∑ i, shiftedSequence (predictionCoefficient 3 d) (e i) t := by
  let D (i : ℕ) : ℚ := ciSectionDifference (d 0) (d 1) i
  have hb (v : ℕ) : (predictionCoefficient 4 d v : ℚ) = surfaceCIHilbert D v :=
    predictionCoefficient_four_eq_surfaceCIHilbert d hd v
  have hp (v : ℕ) : (predictionCoefficient 3 d v : ℚ) = planeSectionHilbert D v :=
    predictionCoefficient_three_eq_planeSectionHilbert d hd v
  have hp0 : (predictionCoefficient 3 d t : ℚ) = (d 0 : ℚ) * d 1 :=
    (hp t).trans (ci_section_hilbert_stable (hd 0) (hd 1) ht)
  have hBShift (i : Fin (s + 1)) :
      (shiftedSequence (predictionCoefficient 4 d) (e i) t : ℚ) =
        surfaceCIHilbert D (t - e i) := by
    rw [shiftedSequence, ite_eq_left (hdeg i), hb]
  have hPShift (i : Fin (s + 1)) :
      (shiftedSequence (predictionCoefficient 3 d) (e i) t : ℚ) =
        planeSectionHilbert D (t - e i) := by
    rw [shiftedSequence, ite_eq_left (hdeg i), hp]
  have hVQ : (predictionCoefficient 4 (Fin.append d e) t : ℚ) < (d 0 : ℚ) * d 1 := by
    rw [← hp0]
    exact_mod_cast hV
  rw [predictionCoefficient_append_eq_sub_of_no_pairs 4 d e
      (fun i j hij => by have := hpairs i j hij; omega), Int.cast_sub,
      Int.cast_sum, hb] at hVQ
  simp only [hBShift] at hVQ
  have h := planePair_fullEvaluation_volume_excess (hd 0) (hd 1) e ht hmono hy hvolume hVQ
  have hcast : ((∑ i, shiftedSequence (predictionCoefficient 3 d) (e i) t : ℤ) : ℚ) =
      ∑ i, planeSectionHilbert D (t - e i) := by
    rw [Int.cast_sum]
    exact Finset.sum_congr rfl (fun i _ => hPShift i)
  change 2 * ((d 0 : ℚ) * d 1) < ∑ i, planeSectionHilbert D (t - e i) at h
  rw [← hp0, ← hcast] at h
  exact_mod_cast h

/-- The signed count of a retained prefix at either deformation degree
cannot exceed the length of the original point section. -/
theorem predictionCoefficient_planeRetained_le_length {s m t v : ℕ}
    (d : Fin 2 → ℕ) (hd : ∀ i, 0 < d i) (e : Fin s → ℕ) (hm : m ≤ s)
    (ht : ciSectionSocle (d 0) (d 1) ≤ t) (hvt : v ≤ t)
    (hpair : ∀ i j, i < j → t < e i + e j) :
    predictionCoefficient 3 (Fin.append d (planeRetainedDegrees e hm)) v ≤
      predictionCoefficient 3 d t := by
  let R := planeRetainedDegrees e hm
  have hret (i j : Fin m) (hij : i < j) : v < R i + R j :=
    hvt.trans_lt (hpair (i.castLE hm) (j.castLE hm) hij)
  have hsum : 0 ≤ ∑ i : Fin m, shiftedSequence (predictionCoefficient 3 d) (R i) v := by
    apply Finset.sum_nonneg
    intro i _
    unfold shiftedSequence
    split
    · exact (predictionCoefficient_pos_of_lt (by decide : 2 < 3) d hd _).le
    · exact le_refl 0
  have hbase : predictionCoefficient 3 d v ≤ predictionCoefficient 3 d t := by
    suffices (predictionCoefficient 3 d v : ℚ) ≤ (predictionCoefficient 3 d t : ℚ) by
      exact_mod_cast this
    rw [predictionCoefficient_three_eq_planeSectionHilbert d hd,
      predictionCoefficient_three_eq_planeSectionHilbert d hd,
      ci_section_hilbert_stable (hd 0) (hd 1) ht]
    exact planeSectionHilbert_ci_le_length (hd 0) (hd 1) v
  rw [predictionCoefficient_append_eq_sub_of_no_pairs 3 d R hret]
  omega

/-- In the full-evaluation range the negative specialization defect forces
the preceding lowered count to be at least the original signed count. -/
theorem planePair_fullEvaluation_previousLowered_ge {s m t : ℕ}
    (d : Fin 2 → ℕ) (hd : ∀ i, 0 < d i) (e : Fin (s + 1) → ℕ) (hm : m ≤ s + 1)
    (htwo : 2 ≤ t) (ht : ciSectionSocle (d 0) (d 1) ≤ t)
    (he : ∀ i, 2 ≤ e i) (hdeg : ∀ i, e i ≤ t)
    (hmono : Monotone e)
    (hy : t - e 0 < ciSectionSocle (d 0) (d 1))
    (hpairs : ∀ i j, i < j → t + 2 ≤ e i + e j)
    (hvolume : 2 * (t - e 0 + 2) + ciSectionSocle (d 0) (d 1) ≤ 2 * t)
    (hV : predictionCoefficient 4 (Fin.append d e) t <
      predictionCoefficient 3 (Fin.append d (planeRetainedDegrees e hm)) t) :
    predictionCoefficient 4 (Fin.append d e) t ≤
      predictionCoefficient 4 (Fin.append (Fin.append d (planeRetainedDegrees e hm))
        (fun j => planeTailDegrees e hm j - 1)) (t - 2) := by
  have hpair (i j : Fin (s + 1)) (hij : i < j) : t < e i + e j :=
    (Nat.lt_add_of_pos_right (by decide : 0 < 2)).trans_le (hpairs i j hij)
  have hZ := predictionCoefficient_planeRetained_le_length d hd e hm ht (v := t) le_rfl hpair
  have hZ' := predictionCoefficient_planeRetained_le_length d hd e hm ht (v := t-1) (by omega) hpair
  have hvol := planePair_signed_fullEvaluation_excess d hd e ht hdeg hmono hy hpairs hvolume
    (hV.trans_le hZ)
  have hr := (predictionCoefficient_planeSplit_lowered_at 3 d e hm t htwo
    (fun i => show 0 < e i by have := he i; omega)
    (fun i j hij => show t+1 < e i+e j from hpairs i j hij)).2
  simp only [show (3 : ℕ) + 1 = 4 from rfl] at hr
  rw [predictionCoefficient_append_eq_sub_of_no_pairs 3 d e hpair] at hr
  omega

/-- The generic Hilbert upper bound in the point range. -/
theorem planeDefect_upper_of_fullEvaluation {s m t : ℕ}
    (d : Fin 2 → ℕ) (e : Fin s → ℕ) (hm : m < s) (htwo : 2 ≤ t)
    (hd : ∀ i, 0 < d i) (he : ∀ i, 2 ≤ e i) (hact : ∀ i, e i < t)
    (hmono : Monotone e) (ht : ciSectionSocle (d 0) (d 1) ≤ t)
    (hdegree : ∀ i, ciSectionSocle (d 0) (d 1) ≤ e i)
    (hy : t - e ⟨0, Nat.zero_lt_of_lt hm⟩ < ciSectionSocle (d 0) (d 1))
    (hpairs : ∀ i j, i < j → t + 2 ≤ e i + e j)
    (hvolume : 2 * (t - e ⟨0, Nat.zero_lt_of_lt hm⟩ + 2) + ciSectionSocle (d 0) (d 1) ≤ 2 * t)
    (hprior : ∀ v < t, 0 < predictionCoefficient 4 (Fin.append d e) v)
    (hind : SmallerDegreeFormula (Fin.append d e)) (hdef : NegativePlaneDefect d e hm t) :
    genericHilbertFunction 4 (Fin.append d e) t ≤ predictedHilbertFunction 4 (Fin.append d e) t := by
  cases s
  · omega
  have hprev := planePair_fullEvaluation_previousLowered_ge d hd e hm.le htwo ht he
    (fun i => (hact i).le) hmono hy hpairs hvolume hdef.2.2.2
  apply planeDefect_upper_of_split_rank d e (by decide) hm htwo hd he hact hpairs hprior hind hdef hprev
  unfold PlaneRankAt
  apply PlaneInductionTuple.planeRank_of_fullEvaluation d _ _ hd
  · have htarget : 1 + (1 + (t - 2)) = t := by omega
    rwa [htarget]
  · intro j
    have h := hdegree (planeTailIndex hm.le j)
    have hj := he (planeTailIndex hm.le j)
    change ciSectionSocle (d 0) (d 1) ≤ 1 + (e (planeTailIndex hm.le j) - 1)
    omega

end FrobergFourMixed

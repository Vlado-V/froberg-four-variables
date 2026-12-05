module

public import FrobergFour.Mixed.PlaneDimensionFormula
public import FrobergFour.Mixed.RetainedPlaneSegment

/-! The first two moving generators belong to the retained segment in Lemma 5.1. -/

@[expose] public section

open scoped BigOperators

namespace FrobergFour.Mixed

theorem ciSectionDifference_pos {a b i : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hi : i ≤ ciSectionSocle a b) : 0 < ciSectionDifference a b i := by
  simp only [ciSectionDifference, lt_min_iff]
  omega

theorem planeSectionHilbert_strict_on_support {a b v w : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hvw : v < w) (hw : w ≤ ciSectionSocle a b) :
    planeSectionHilbert (fun i => ciSectionDifference a b i) v <
      planeSectionHilbert (fun i => ciSectionDifference a b i) w := by
  let E (i : ℕ) := (ciSectionDifference a b i : ℚ)
  have hstep : planeSectionHilbert E v < planeSectionHilbert E (v+1) := by
    have hpos : 0 < E (v+1) := by
      change 0 < (ciSectionDifference a b (v+1) : ℚ)
      exact_mod_cast ciSectionDifference_pos ha hb (show v+1 ≤ ciSectionSocle a b from hvw.trans_le hw)
    unfold planeSectionHilbert
    rw [Finset.sum_range_succ E (v+1)]
    exact lt_add_of_pos_right _ hpos
  apply hstep.trans_le
  unfold planeSectionHilbert
  apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.succ_le_succ hvw))
  intro i _ _
  exact Nat.cast_nonneg _

theorem planePair_complement {a b y : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hy : y < ciSectionSocle a b) :
    let P := planeSectionHilbert (fun i => ciSectionDifference a b i)
    P y + P (ciSectionSocle a b - 1 - y) = (a : ℚ)*b := by
  let ρ := ciSectionSocle a b
  let v := ρ - 1 - y
  let E (i : ℕ) := (ciSectionDifference a b i : ℚ)
  change planeSectionHilbert E y + planeSectionHilbert E v = (a : ℚ)*b
  rw [← ci_section_length ha hb]
  change planeSectionHilbert E y + planeSectionHilbert E v = planeSectionHilbert E ρ
  have hsum : y+1 + (v+1) = ρ+1 := by dsimp [v, ρ]; omega
  have hr : ∑ i ∈ Finset.range (v+1), E (v-i) = ∑ i ∈ Finset.range (v+1), E i := by
    simpa using Finset.sum_range_reflect E (v+1)
  unfold planeSectionHilbert
  rw [← hsum, Finset.sum_range_add E (y+1) (v+1), ← hr]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  have hiv : i ≤ v := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  have hindex : v - i = ρ - (y + 1 + i) := by omega
  rw [hindex]
  change (ciSectionDifference a b (ciSectionSocle a b-(y+1+i)) : ℚ) = ciSectionDifference a b (y+1+i)
  exact_mod_cast ciSectionDifference_symm (a := a) (b := b) (i := y+1+i) (by omega)

/-- Both cofactor dimensions fit strictly under the plateau of the point
section. This guarantees that the first two moving equations are retained. -/
theorem planePair_first_two_fit {a b y w t : ℕ}
    (ha : 0 < a) (hb : 0 < b) (ht : ciSectionSocle a b ≤ t)
    (hy : y + w + 2 ≤ ciSectionSocle a b) :
    let P := planeSectionHilbert (fun i => ciSectionDifference a b i)
    P y + P w < P t := by
  let ρ := ciSectionSocle a b
  let P := planeSectionHilbert (fun i => ciSectionDifference a b i)
  have hlt : w < ρ-1-y := by dsimp [ρ]; omega
  have hle : ρ-1-y ≤ ρ := by omega
  have hp : P w < P (ρ-1-y) := planeSectionHilbert_strict_on_support ha hb hlt hle
  have he : P y + P (ρ-1-y) = (a : ℚ)*b := planePair_complement ha hb (by omega)
  have ht' : P t = (a : ℚ)*b := ci_section_hilbert_stable ha hb ht
  change P y + P w < P t
  linarith


open FrobergFourMixed

/-- In the midpoint range the shifted dimensions of the third and fourth
equations fit strictly, as dimensions in the actual ternary prediction. -/
theorem planePair_first_two_prediction_lt {s : ℕ} (d : Fin 2 → ℕ)
    (e : Fin (s+2) → ℕ) (hd : ∀ i, 0 < d i) (t : ℕ)
    (hdeg : ∀ i, e i ≤ t) (ht : ciSectionSocle (d 0) (d 1) ≤ t)
    (hmiddle : 2*t + 4 ≤ d 0 + d 1 + e 0 + e 1) :
    shiftedSequence (predictionCoefficient 3 d) (e 0) t +
        shiftedSequence (predictionCoefficient 3 d) (e 1) t <
      predictionCoefficient 3 d t := by
  simp only [shiftedSequence, hdeg _, ite_true]
  have h := planePair_first_two_fit (hd 0) (hd 1) (y := t-e 0) (w := t-e 1) ht (by
    unfold ciSectionSocle
    have h₀ := hdeg 0
    have h₁ := hdeg 1
    omega)
  dsimp only at h
  rw [← predictionCoefficient_three_eq_planeSectionHilbert d hd,
    ← predictionCoefficient_three_eq_planeSectionHilbert d hd,
    ← predictionCoefficient_three_eq_planeSectionHilbert d hd] at h
  exact_mod_cast h

/-- Any positive residual that crosses the threshold at the next generator
must retain both of the first generators when their dimensions fit strictly. -/
theorem retained_at_least_two_of_pair_fits {s m : ℕ} (w : Fin (s+2) → ℤ)
    (hm : m < s+2) {T : ℤ} (hw : 0 ≤ w 1) (hfit : w 0 + w 1 < T)
    (hcross : T - initialWeight w m hm.le ≤ w ⟨m, hm⟩) : 2 ≤ m := by
  by_contra! h
  have hcases : m = 0 ∨ m = 1 := by omega
  rcases hcases with rfl | rfl
  · have hz : initialWeight w 0 hm.le = 0 := by simp [initialWeight]
    change T - initialWeight w 0 hm.le ≤ w 0 at hcross
    omega
  · have hone : initialWeight w 1 hm.le = w 0 := by
      rw [initialWeight_succ w (m := 0) (by omega)]
      simp only [initialWeight, Finset.univ_eq_empty, Finset.sum_empty, zero_add]
      rfl
    change T - initialWeight w 1 hm.le ≤ w 1 at hcross
    omega

/-- An explicit retained initial segment for the ordinary two-equation
case of Section 5. Its retained quotient is positive in every prior degree. -/
theorem exists_planePair_retained_segment {s : ℕ} (d : Fin 2 → ℕ)
    (e : Fin (s+2) → ℕ) (hd : ∀ i, 0 < d i) (t : ℕ) (hdeg : ∀ i, e i ≤ t)
    (ht : ciSectionSocle (d 0) (d 1) ≤ t) (hmiddle : 2*t+4 ≤ d 0+d 1+e 0+e 1)
    (hpair : ∀ i j, i < j → t < e i+e j)
    (hexcess : predictionCoefficient 3 d t ≤ ∑ i, shiftedSequence (predictionCoefficient 3 d) (e i) t) :
    ∃ m, ∃ hm : m < s+2, 2 ≤ m ∧
      let retained (i : Fin m) := e (i.castLE hm.le)
      let z := predictionCoefficient 3 (Fin.append d retained) t
      0 < z ∧ z ≤ shiftedSequence (predictionCoefficient 3 d) (e ⟨m, hm⟩) t ∧
        ∀ v ≤ t, 0 < predictionCoefficient 3 (Fin.append d retained) v := by
  obtain ⟨m, hm, hz, hnext, hprior⟩ := exists_positive_retained_plane_segment
    (by decide : 2 < 3) d e hd t hpair hexcess
  refine ⟨m, hm, ?_, hz, hnext, hprior⟩
  let w (i : Fin (s+2)) := shiftedSequence (predictionCoefficient 3 d) (e i) t
  have hw : 0 ≤ w 1 := by
    simp only [w, shiftedSequence, hdeg _, ite_true]
    exact (predictionCoefficient_pos_of_lt (by decide : 2 < 3) d hd _).le
  apply retained_at_least_two_of_pair_fits w hm hw
    (planePair_first_two_prediction_lt d e hd t hdeg ht hmiddle)
  have hf : ∀ i j : Fin m, i < j → t < e (i.castLE hm.le)+e (j.castLE hm.le) :=
    fun i j hij => hpair _ _ hij
  rw [predictionCoefficient_append_eq_sub_of_no_pairs _ _ _ hf] at hnext
  exact hnext

end FrobergFour.Mixed

module

public import FrobergFour.Mixed.PredictionCutoff
public import FrobergFour.Mixed.SectionNumerics
public import FrobergFour.Mixed.TwoDegreeReduction
public import Mathlib.Data.Nat.Find
public import Mathlib.Tactic.IntervalCases

/-! Branch split for the signed Pfaffian weights and the two-equation repair. -/

@[expose] public section

namespace FrobergFour.Mixed

open scoped BigOperators

/-- Under the signed weight hypotheses, either the first four weights are
positive, or exactly the first two are positive and their degree sum is at most
the half-shift. The second branch uses the two-equation plane argument. -/
theorem signed_weight_split {r n : ℕ} {d : ℕ → ℕ}
    (hr : 4 ≤ r) (hn : 0 < n) (hd : ∀ i < r, 0 < d i)
    (hord : ∀ ⦃i j⦄, i ≤ j → j < r → d i ≤ d j)
    (hthree : 2 * n < d 0 + d 1 + d 2)
    (hweight : n ≤ ∑ i ∈ Finset.range r, (n - d i)) :
    d 3 < n ∨ (d 1 < n ∧ d 0 + d 1 ≤ n ∧ n < d 2) := by
  by_cases h4 : d 3 < n
  · exact Or.inl h4
  · right
    have hsum : (∑ i ∈ Finset.range 3, (n - d i)) =
        ∑ i ∈ Finset.range r, (n - d i) := by
      apply Finset.sum_subset (Finset.range_mono (by omega))
      intro i hi hi'
      have hiR := Finset.mem_range.mp hi
      have hi3 : 3 ≤ i := by simpa using hi'
      exact Nat.sub_eq_zero_of_le (le_trans (by omega) (hord hi3 hiR))
    rw [← hsum] at hweight
    norm_num [Finset.sum_range_succ] at hweight
    have h0 := hd 0 (by omega)
    have h01 := hord (show 0 ≤ 1 by decide) (by omega : 1 < r)
    have h12 := hord (show 1 ≤ 2 by decide) (by omega : 2 < r)
    omega

/-- Bounds needed to replace the two-positive-weight branch by plane descent. -/
theorem signed_weight_two_plane_bounds {a b d n t : ℕ}
    (ha : 2 ≤ a) (hb : 2 ≤ b) (hab : a + b ≤ n) (hthree : 2 * n < a + b + d)
    (hdt : d ≤ t) (ht : t ≤ 2 * n - 2) :
    n + 1 ≤ d ∧ ciSectionSocle a b ≤ d ∧ ciSectionSocle a b ≤ t ∧
      t - d < ciSectionSocle a b ∧ 2 * (t - d + 2) + ciSectionSocle a b ≤ 2 * t := by
  unfold ciSectionSocle
  omega

/-- When only two of the signed weights are positive, the two-equation
plane section supplies the excess required in Proposition 4.2. -/
theorem signed_weight_two_plane_excess {a b d n t r : ℕ} {ds : ℕ → ℕ} {z z' : ℚ}
    (ha : 2 ≤ a) (hb : 2 ≤ b) (hab : a + b ≤ n) (hthree : 2 * n < a + b + d)
    (hdt : d ≤ t) (ht : t ≤ 2 * n - 2) (hd : ∀ i < r, d ≤ ds i)
    (hz : z ≤ (a : ℚ) * b) (hz' : z' ≤ (a : ℚ) * b)
    (hV : surfaceCIHilbert (fun i => ciSectionDifference a b i) t -
      (∑ i ∈ Finset.range r, surfaceCIHilbert (fun j => ciSectionDifference a b j)
        (t - ds i)) < z) :
    (a : ℚ) * b + z' < ∑ i ∈ Finset.range r,
      planeSectionHilbert (fun j => ciSectionDifference a b j) (t - ds i) := by
  obtain ⟨_, _, hρt, hyρ, hvolume⟩ := signed_weight_two_plane_bounds ha hb hab hthree hdt ht
  have h₂ := plane_section_exception_excess (a := a) (b := b) (t := t) (y := t - d)
    (n := r) (ys := fun i => t - ds i) (by omega) (by omega) hρt
    (fun i hi => Nat.sub_le_sub_left (hd i hi) _) hyρ.le hvolume (hV.trans_le hz)
  linarith only [h₂, hz']

/-- The degree list exposing the need for the second branch. -/
def signedWeightWitness : Fin 6 → ℕ := fun i => if i.val < 2 then 5 else 11

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
theorem signedWeightWitness_cutoff :
    FrobergFourMixed.firstNonpositive (by decide : 4 ≤ 6) signedWeightWitness = 18 := by
  unfold FrobergFourMixed.firstNonpositive
  apply (Nat.find_eq_iff _).mpr
  constructor
  · rw [FrobergFourMixed.predictionCoefficient_eq_alternating_koszul 4 (by decide)]
    decide
  · intro i hi
    rw [FrobergFourMixed.predictionCoefficient_eq_alternating_koszul 4 (by decide)]
    interval_cases i <;> decide

theorem signedWeightWitness_conditions :
    20 < signedWeightWitness 0 + signedWeightWitness 1 + signedWeightWitness 2 ∧
      10 ≤ (∑ i : Fin 6, (10 - signedWeightWitness i)) ∧
      10 ≤ signedWeightWitness 3 ∧
      (∑ i : Fin 6, signedWeightWitness i) ≤ 3 * 18 + 4 ∧
      (∀ i, 2 ≤ signedWeightWitness i ∧ signedWeightWitness i < 18) := by decide

set_option maxRecDepth 4000 in
theorem signedWeightWitness_test_coefficients :
    FrobergFourMixed.predictionCoefficient 4 signedWeightWitness 17 = 46 ∧
      FrobergFourMixed.predictionCoefficient 4 signedWeightWitness 18 = -25 := by
  constructor <;> rw [FrobergFourMixed.predictionCoefficient_eq_alternating_koszul 4
    (by decide)] <;> decide

end FrobergFour.Mixed

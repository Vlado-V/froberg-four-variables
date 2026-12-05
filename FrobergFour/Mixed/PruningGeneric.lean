module

public import FrobergFour.Mixed.GenericFibre
public import FrobergFour.Mixed.HighDegree
public import FrobergFour.Mixed.TwoDegreeReduction
import Lean.Elab.Tactic.Omega

/-! Removing high-degree generators from the generic Hilbert function. -/

@[expose] public section

noncomputable section

open scoped BigOperators

namespace FrobergFourMixed

theorem genericHilbertFunction_attained_rat {n r : ℕ} (d : Fin r → ℕ) (t : ℕ) :
    ∃ f : (i : Fin r) → Forms ℚ n (d i),
      hilbertFunction ℚ n (degreeIdeal ℚ n d f) t = genericHilbertFunction n d t := by
  obtain ⟨D, hD, hopen⟩ := genericHilbertFunction_principal_open.{0} (n := n) d t
  obtain ⟨a, ha⟩ := exists_eval₂_rat_ne_zero (K := ℚ) hD
  exact ⟨coefficientForms ℚ n d a, hopen ℚ a ha⟩

/-- The degree-\(t\) dimension ignores the larger degrees and subtracts one
dimension for each degree-\(t\) generator until the retained quotient is zero. -/
theorem genericHilbertFunction_prune {n r : ℕ} (d : Fin r → ℕ) (t : ℕ) :
    genericHilbertFunction n d t =
      genericHilbertFunction n (lowerDegrees d t) t - Fintype.card {i // d i = t} := by
  apply le_antisymm
  · obtain ⟨g, hg⟩ := genericHilbertFunction_attained_rat (n := n) (lowerDegrees d t) t
    let f := extendLowerForms t g
    obtain ⟨f', _, hf'⟩ := exists_exactDegree_replacement f t
    rw [lowerDegreeIdeal_eq_restrict, restrictLowerForms_extend, hg] at hf'
    exact (genericHilbertFunction_le_tuple f' t).trans_eq hf'
  · obtain ⟨f, hf⟩ := genericHilbertFunction_attained_rat (n := n) d t
    have h := hilbertFunction_lower_sub_card_le f t
    rw [lowerDegreeIdeal_eq_restrict, hf] at h
    exact (Nat.sub_le_sub_right (genericHilbertFunction_le_tuple (restrictLowerForms f t) t) _).trans h

/-- Positive truncation at the tested degree is ordinary truncation at zero
when the strictly earlier coefficients are positive. -/
theorem prediction_eq_toNat_of_priorPositive {n r : ℕ} {d : Fin r → ℕ} {t : ℕ}
    (hprior : ∀ v < t, 0 < predictionCoefficient n d v) :
    predictedHilbertFunction n d t = (predictionCoefficient n d t).toNat := by
  classical
  by_cases ht : 0 < predictionCoefficient n d t
  · unfold predictedHilbertFunction positiveTruncation
    apply ite_eq_left
    intro v hv
    have hvt : v ≤ t := Nat.le_of_lt_succ (Finset.mem_range.mp hv)
    rcases lt_or_eq_of_le hvt with h | rfl
    · exact hprior v h
    · exact ht
  · have hnonpos := le_of_not_gt ht
    rw [predictedHilbertFunction, positiveTruncation_zero_of_nonpositive le_rfl hnonpos]
    exact (Int.toNat_of_nonpos hnonpos).symm

/-- Lemma 2.3 of the paper. At a tested degree up to the first nonpositive
coefficient, a generator of degree at least that test degree can be handled
by induction on the total generator degree. -/
theorem genericHilbertFunction_test_degree_of_prune {n r : ℕ} (hn : 0 < n)
    (d : Fin r → ℕ) (hd : ∀ i, 0 < d i) (t : ℕ)
    (hprior : ∀ v < t, 0 < predictionCoefficient n d v)
    (hdrop : ∃ i, t ≤ d i)
    (hind : ∀ (s : ℕ) (e : Fin s → ℕ), (∀ i, 0 < e i) →
      (∑ i, e i) < (∑ i, d i) →
      ∀ v, genericHilbertFunction n e v = predictedHilbertFunction n e v) :
    genericHilbertFunction n d t = predictedHilbertFunction n d t := by
  have hcoeff (v : ℕ) (hv : v ≤ t) :
      predictionCoefficient n d v = predictionCoefficient n (lowerDegrees d t) v -
        if v = t then (Fintype.card {i // d i = t} : ℤ) else 0 := by
    exact predictionCoefficient_prune_high_degrees n hn d hd t (lowerDegreeIndex d t) hv
  have hlowPrior (v : ℕ) (hv : v < t) : 0 < predictionCoefficient n (lowerDegrees d t) v := by
    have h := hcoeff v hv.le
    rw [ite_eq_right (Nat.ne_of_lt hv), sub_zero] at h
    exact h ▸ hprior v hv
  have hlow := hind _ (lowerDegrees d t)
    (fun i => hd (lowerDegreeIndex d t i).val) (lowerDegrees_sum_lt hd hdrop) t
  rw [genericHilbertFunction_prune, hlow, prediction_eq_toNat_of_priorPositive hprior,
    prediction_eq_toNat_of_priorPositive hlowPrior, hcoeff t le_rfl, ite_eq_left rfl]
  omega

end FrobergFourMixed

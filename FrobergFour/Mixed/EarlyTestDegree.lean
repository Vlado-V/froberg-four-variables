module

public import FrobergFour.Mixed.EarlyRank
public import FrobergFour.Mixed.PruningGeneric
public import FrobergFour.Mixed.TwoDegreeReduction
import Lean.Elab.Tactic.Omega

/-! Appendix A supplies the tested Hilbert value throughout the early range. -/

@[expose] public section

noncomputable section

open scoped BigOperators

namespace FrobergFourMixed.Early

/-- The maximal-rank dimension in Appendix A is the nonnegative part of the
signed coefficient, since two generators cost more than the target degree. -/
theorem genericHilbertFunction_early_eq_toNat {r t a : ℕ} {d : Fin r → ℕ}
    (ha : 0 < a) (hd : ∀ i, a ≤ d i) (ht : t ≤ 2 * a - 3) :
    genericHilbertFunction 4 d t = (predictionCoefficient 4 d t).toNat := by
  have hpairs (i j : Fin r) (_ : i < j) : t < d i + d j := by
    have hi := hd i
    have hj := hd j
    omega
  have hcoeff (u : ℕ) : PowerSeries.coeff u (PowerSeries.invOneSubPow ℤ 4).val =
      ((4 + u - 1).choose u : ℤ) := by
    rw [PowerSeries.invOneSubPow_val_eq_mk_sub_one_add_choose_of_pos ℤ 4 (by decide),
      PowerSeries.coeff_mk]
    have hchoose : (4 - 1 + u).choose (4 - 1) = (4 + u - 1).choose u := by
      rw [Nat.choose_symm_add (a := 4 - 1) (b := u)]
      congr 1
      omega
    exact congrArg (fun m : ℕ => (m : ℤ)) hchoose
  have hcast (i : Fin r) :
      (if d i ≤ t then ((4 + (t - d i) - 1).choose (t - d i) : ℤ) else 0) =
        ((if d i ≤ t then (4 + (t - d i) - 1).choose (t - d i) else 0 : ℕ) : ℤ) := by
    split_ifs <;> simp
  rw [genericHilbertFunction_early a hd ht, predictionCoefficient, predictionSeries,
    coefficient_mul_degree_factors_of_no_pairs d _ t hpairs]
  simp_rw [hcoeff, hcast, ← Nat.cast_sum, Int.toNat_sub]

/-- The early branch proves either of the paper's two tested degrees. -/
theorem genericHilbertFunction_early_test {r t a : ℕ} {d : Fin r → ℕ}
    (ha : 0 < a) (hd : ∀ i, a ≤ d i) (ht : t ≤ 2 * a - 3)
    (hsteps : ∀ v < t, 0 < predictionCoefficient 4 d v) :
    genericHilbertFunction 4 d t = predictedHilbertFunction 4 d t := by
  rw [prediction_eq_toNat_of_priorPositive hsteps]
  exact genericHilbertFunction_early_eq_toNat ha hd ht

/-- The actual generic dimension agrees with positive truncation in every
early degree, including all degrees following an earlier zero. -/
theorem genericHilbertFunction_early_eq_predicted {r t a : ℕ} {d : Fin r → ℕ}
    (ha : 0 < a) (hd : ∀ i, a ≤ d i) (ht : t ≤ 2 * a - 3) :
    genericHilbertFunction 4 d t = predictedHilbertFunction 4 d t := by
  classical
  by_cases hprior : ∀ v < t, 0 < predictionCoefficient 4 d v
  · exact genericHilbertFunction_early_test ha hd ht hprior
  obtain ⟨v, hv⟩ := not_forall.mp hprior
  have hvt : v < t := by
    by_contra h
    exact hv (fun h' => (h h').elim)
  have hv0 : predictionCoefficient 4 d v ≤ 0 :=
    le_of_not_gt (fun h => hv (fun _ => h))
  have hz := (genericHilbertFunction_early_eq_toNat ha hd (hvt.le.trans ht)).trans
    (Int.toNat_of_nonpos hv0)
  rw [predictedHilbertFunction, positiveTruncation_zero_of_nonpositive hvt.le hv0]
  exact hilbertFunction_zero_of_le _ hvt.le hz

end FrobergFourMixed.Early

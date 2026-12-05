module

public import FrobergFour.Mixed.Statement
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Algebra.Ring.GeomSum

/-! The signed prediction for at least as many forms as variables has a finite
first nonpositive coefficient. -/

@[expose] public section

noncomputable section

open scoped BigOperators

namespace FrobergFourMixed

def geometricPolynomial (e : ℕ) : Polynomial ℤ :=
  ∑ j ∈ Finset.range e, Polynomial.X ^ j

private theorem geometricPolynomial_natDegree_le (e : ℕ) :
    (geometricPolynomial e).natDegree ≤ e - 1 := by
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro i hi
  rw [Polynomial.natDegree_X_pow]
  exact Nat.le_sub_one_of_lt (Finset.mem_range.mp hi)

/-- Cancellation of one factor of (1-X) for each variable. -/
theorem predictionSeries_eq_polynomial {n r : ℕ} (hn : n ≤ r) (d : Fin r → ℕ) :
    predictionSeries n d =
      (((∏ i, geometricPolynomial (d i)) * (1 - Polynomial.X) ^ (r - n) :
        Polynomial ℤ) : PowerSeries ℤ) := by
  symm
  change Polynomial.coeToPowerSeries.ringHom _ = _
  unfold geometricPolynomial predictionSeries
  rw [map_mul, map_prod, map_pow, map_sub, map_one]
  simp only [map_sum, map_pow, Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_X]
  have hgeom (i : Fin r) : (1 : PowerSeries ℤ) - PowerSeries.X ^ d i =
      (∑ j ∈ Finset.range (d i), PowerSeries.X ^ j) * (1 - PowerSeries.X) :=
    (geom_sum_mul_neg PowerSeries.X (d i)).symm
  simp only [hgeom, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, mul_assoc]
  have hcancel := PowerSeries.one_sub_pow_add_mul_invOneSubPow_val_eq_one_sub_pow ℤ (r - n) n
  rw [Nat.sub_add_cancel hn] at hcancel
  rw [hcancel]

theorem predictionCoefficient_zero_above_degree {n r : ℕ} (hn : n ≤ r)
    (d : Fin r → ℕ) {t : ℕ} (ht : (∑ i, (d i - 1)) + (r - n) < t) :
    predictionCoefficient n d t = 0 := by
  rw [predictionCoefficient, predictionSeries_eq_polynomial hn, Polynomial.coeff_coe]
  apply Polynomial.coeff_eq_zero_of_natDegree_lt
  refine (Polynomial.natDegree_mul_le.trans (Nat.add_le_add ?_ ?_)).trans_lt ht
  · exact (Polynomial.natDegree_prod_le _ _).trans
      (Finset.sum_le_sum fun i _ => geometricPolynomial_natDegree_le (d i))
  · have h : (1 - Polynomial.X : Polynomial ℤ).natDegree ≤ 1 := by
      exact (Polynomial.natDegree_sub_le 1 Polynomial.X).trans (by simp)
    simpa using Polynomial.natDegree_pow_le_of_le (r - n) h

theorem exists_nonpositive_predictionCoefficient {n r : ℕ} (hn : n ≤ r)
    (d : Fin r → ℕ) : ∃ t, predictionCoefficient n d t ≤ 0 := by
  refine ⟨(∑ i, (d i - 1)) + (r - n) + 1, ?_⟩
  rw [predictionCoefficient_zero_above_degree hn d (Nat.lt_succ_self _)]

/-- The first nonpositive coefficient of the prediction. -/
def firstNonpositive {n r : ℕ} (hn : n ≤ r) (d : Fin r → ℕ) : ℕ :=
  Nat.find (exists_nonpositive_predictionCoefficient hn d)

theorem firstNonpositive_spec {n r : ℕ} (hn : n ≤ r) (d : Fin r → ℕ) :
    predictionCoefficient n d (firstNonpositive hn d) ≤ 0 :=
  Nat.find_spec (exists_nonpositive_predictionCoefficient hn d)

theorem predictionCoefficient_pos_of_lt_firstNonpositive {n r : ℕ}
    (hn : n ≤ r) (d : Fin r → ℕ) {t : ℕ} (ht : t < firstNonpositive hn d) :
    0 < predictionCoefficient n d t :=
  lt_of_not_ge (Nat.find_min (exists_nonpositive_predictionCoefficient hn d) ht)

end FrobergFourMixed

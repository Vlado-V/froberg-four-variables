module

public import FrobergFour.Mixed.NoPairRatio

/-! The exact signed coefficients of the lower-degree specialization and the
retained plane section, in the degrees used by Section 4. -/

@[expose] public section

noncomputable section

open scoped BigOperators

namespace FrobergFourMixed

/-- Removing a variable takes the first difference of the Hilbert series. -/
theorem predictionSeries_plane_section {r : ℕ} (n : ℕ) (d : Fin r → ℕ) :
    predictionSeries n d = predictionSeries (n+1) d * (1 - PowerSeries.X) := by
  unfold predictionSeries
  rw [mul_assoc, mul_comm (PowerSeries.invOneSubPow ℤ (n+1)).val _]
  congr 1
  simpa only [pow_one] using
    (PowerSeries.one_sub_pow_mul_invOneSubPow_val_add_eq_invOneSubPow_val ℤ n 1).symm

theorem predictionCoefficient_plane_section {r : ℕ} (n : ℕ) (d : Fin r → ℕ) (v : ℕ) :
    predictionCoefficient n d (v+1) =
      predictionCoefficient (n+1) d (v+1) - predictionCoefficient (n+1) d v := by
  simp only [predictionCoefficient, predictionSeries_plane_section (n := n) d, mul_sub,
    mul_one, map_sub, PowerSeries.coeff_succ_mul_X]

theorem shiftedSequence_succ_succ (a : ℕ → ℤ) (e v : ℕ) :
    shiftedSequence a (e+1) (v+1) = shiftedSequence a e v := by
  simp [shiftedSequence]

/-- The original signed count minus the adjacent lowered count is the retained
plane section. The fixed degree list can include arbitrarily many retained
forms. Only pairs among the moving equations enter the error term. -/
theorem predictionCoefficient_lowered_tail {p q : ℕ} (n : ℕ)
    (d : Fin p → ℕ) (e : Fin q → ℕ) (v : ℕ)
    (hpairs : ∀ i j, i < j → v < e i + e j) :
    predictionCoefficient (n+1) (Fin.append d e) v =
      predictionCoefficient (n+1) (Fin.append d (fun i => e i + 1)) (v+1) -
        predictionCoefficient n d (v+1) := by
  rw [predictionCoefficient_append_eq_sub_of_no_pairs _ d e hpairs,
    predictionCoefficient_append_eq_sub_of_no_pairs _ d (fun i => e i+1)
      (fun i j hij => by have := hpairs i j hij; omega),
    predictionCoefficient_plane_section n d v]
  simp only [shiftedSequence_succ_succ]
  omega

/-- Both equalities of (4.1), using signed plane coefficients throughout. -/
theorem predictionCoefficient_lowered_tail_two_degrees {p q : ℕ} (n : ℕ)
    (d : Fin p → ℕ) (e : Fin q → ℕ) (v : ℕ)
    (hpairs : ∀ i j, i < j → v+1 < e i + e j) :
    let original := Fin.append d (fun i => e i + 1)
    let lowered := Fin.append d e
    predictionCoefficient (n+1) lowered (v+1) =
        predictionCoefficient (n+1) original (v+2) - predictionCoefficient n d (v+2) ∧
      predictionCoefficient (n+1) lowered v =
        predictionCoefficient (n+1) original (v+2) - predictionCoefficient n original (v+2) -
          predictionCoefficient n d (v+1) := by
  dsimp only
  constructor
  · exact predictionCoefficient_lowered_tail n d e (v+1) hpairs
  · change _ = predictionCoefficient (n+1) (Fin.append d (fun i => e i+1)) (v+1+1) -
        predictionCoefficient n (Fin.append d (fun i => e i+1)) (v+1+1) - _
    rw [predictionCoefficient_plane_section n (Fin.append d (fun i => e i+1)) (v+1)]
    have hl := predictionCoefficient_lowered_tail n d e v
      (fun i j hij => Nat.lt_trans (Nat.lt_succ_self _) (hpairs i j hij))
    omega

end FrobergFourMixed

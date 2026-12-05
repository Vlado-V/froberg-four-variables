module

public import FrobergFour.Mixed.GenericTwoDegreeReduction
public import FrobergFour.Mixed.GeometricRanges

/-! The four-variable theorem after Koszul reduction, degree induction,
elimination, the early multiplication range, and reflection. -/

@[expose] public section

noncomputable section

open scoped BigOperators

namespace FrobergFourMixed

universe u

theorem mainStatement_of_plane_and_pfaffian_bounds
    (hthree : ∀ {r : ℕ} (d : Fin r → ℕ), (∀ i, 0 < d i) → ∀ t,
      genericHilbertFunction 3 d t = predictedHilbertFunction 3 d t)
    (hbound : ∀ {s : ℕ} (d : Fin (4+(s+2)) → ℕ), Monotone d →
      (∀ (k : ℕ) (g : Fin k → ℕ), (∀ i, 0 < g i) → (∑ i, g i) < (∑ i, d i) →
        ∀ v, genericHilbertFunction 4 g v = predictedHilbertFunction 4 g v) →
      ∀ t, IsCutoffTest (by omega) d t → (∀ i, 2 ≤ d i) → (∀ i, d i < t) →
        2 * d 0 - 2 ≤ t →
        ((∑ i : Fin 4, d (i.castAdd (s+2))) + d (Fin.natAdd 4 (0 : Fin (s+2))) +
           d (Fin.natAdd 4 (1 : Fin (s+2))) ≤ 3*t+4 ∨
         2*t ≤ (∑ i : Fin 4, (d (i.castAdd (s+2)) - 1))) →
        genericHilbertFunction 4 d t ≤ predictedHilbertFunction 4 d t) :
    MainStatement.{u} := by
  apply mainStatement_of_genericHilbertFunction
  apply genericHilbertFunction_four_variables_of_tests hthree
  · intro r h6 d hd htests
    have h4 : 4 ≤ r := by omega
    let T := firstNonpositive h4 d
    have ht : 0 < T := firstNonpositive_pos h4 (by decide : 0 < 4) d hd
    apply genericHilbertFunction_of_two_degree_tests (n := 3) (by decide) d hd h4
      (fun _ => hthree)
    · have hp := predictionCoefficient_pos_of_lt_firstNonpositive h4 d
        (show T-1 < firstNonpositive h4 d by change T-1 < T; omega)
      have hh := htests (T-1) (Or.inl rfl)
      rw [prediction_eq_toNat_of_priorPositive (fun w hw =>
        predictionCoefficient_pos_of_lt_firstNonpositive h4 d (show w < T by omega))] at hh
      change (genericHilbertFunction 4 d (T-1) : ℤ) ≤ predictionCoefficient 4 d (T-1)
      omega
    · have hh := htests T (Or.inr rfl)
      change genericHilbertFunction 4 d T ≤ positiveTruncation (predictionCoefficient 4 d) T at hh
      rw [positiveTruncation_zero_of_nonpositive le_rfl (firstNonpositive_spec h4 d)] at hh
      exact Nat.eq_zero_of_le_zero hh
  · intro r h6 d hsort hind t ht hmin hmax
    obtain ⟨s, hs⟩ : ∃ s, r = 4+(s+2) := ⟨r-6, by omega⟩
    subst r
    exact geometric_test_of_pfaffian_and_plane d hsort t ht hmin hmax hind
      (fun h hs => hbound d hsort hind t ht hmin hmax h (Or.inl hs))
      (fun h hm => hbound d hsort hind t ht hmin hmax h (Or.inr hm))

end FrobergFourMixed

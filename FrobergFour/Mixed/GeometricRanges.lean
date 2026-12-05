module

public import FrobergFour.Mixed.DegreeInduction
public import FrobergFour.Mixed.ReflectionBound
public import FrobergFour.Mixed.EarlyTestDegree

/-! Numerical ranges at the two cutoff tests and the absence of two-generator
terms before and after the plane specialization. -/

@[expose] public section

noncomputable section

open scoped BigOperators

namespace FrobergFourMixed

/-- Four consecutive degrees satisfying the midpoint inequality force every
pair after the first two equations above the target, even after the deformation. -/
theorem planePair_degree_sum_of_midpoint {a b c d t : ℕ}
    (hac : a ≤ c) (hbd : b ≤ d) (hmid : 2*t + 4 ≤ a+b+c+d) :
    t+2 ≤ c+d := by omega

/-- In the lower (curve) range, fixing only the first equation is sufficient. -/
theorem planeCurve_degree_sum {a b c t : ℕ} (hab : a ≤ b) (hbc : b ≤ c)
    (ht : t < a + b - 2) : t + 3 ≤ b + c := by omega

/-- Both the exceptional midpoint and the two-positive-weight case have this
degree bound on the remaining equations. -/
theorem planePair_degree_sum_of_half {c d t p : ℕ}
    (hp : t ≤ 2*p) (hc : p+1 ≤ c) (hd : p+1 ≤ d) : t+2 ≤ c+d := by omega

theorem no_pairs_after_plane_lowering {r t : ℕ} (d d' : Fin r → ℕ)
    (hsum : ∀ i j, i < j → t+2 ≤ d i + d j)
    (hd : ∀ i, d i ≤ d' i + 1) (ht : 0 < t) :
    (∀ i j, i < j → t < d i + d j) ∧
      (∀ i j, i < j → t-1 < d' i + d' j) := by
  constructor
  · intro i j hij
    have := hsum i j hij
    omega
  · intro i j hij
    have := hsum i j hij
    have := hd i
    have := hd j
    omega

/-- The checked reflection estimate in the original sorted coefficient list;
the induction and degree tests use precisely this list. -/
theorem reflection_upper_at_cutoff {s : ℕ} (D : Fin (4+(s+2)) → ℕ)
    (hpos : ∀ i, 0 < D i) (hSort : Monotone D) (t : ℕ)
    (htest : IsCutoffTest (by omega) D t) (hact : ∀ i, D i < t)
    (hlarge : 3*t+5 ≤ (∑ i : Fin 4, D (i.castAdd (s+2))) +
      D (Fin.natAdd 4 (0 : Fin (s+2))) + D (Fin.natAdd 4 (1 : Fin (s+2))))
    (hmid : (∑ i : Fin 4, (D (i.castAdd (s+2)) - 1)) < 2*t)
    (hind : ∀ (k : ℕ) (g : Fin k → ℕ), (∀ i, 0 < g i) →
      (∑ i, g i) < (∑ i, D i) → ∀ v, genericHilbertFunction 4 g v = predictedHilbertFunction 4 g v) :
    genericHilbertFunction 4 D t ≤ predictedHilbertFunction 4 D t := by
  let d (i : Fin 4) := D (i.castAdd (s+2))
  let e (i : Fin (s+2)) := D (i.natAdd 4)
  have happ : Fin.append d e = D := Fin.append_castAdd_natAdd
  have he : Monotone e := fun i j hij => hSort (show i.natAdd 4 ≤ j.natAdd 4 from
    Nat.add_le_add_left hij 4)
  have hh := genericHilbertFunction_reflection_bound d e t (fun i => hpos _)
    (fun i => hpos _) (fun i => (hact _).le) he hlarge hmid (by rwa [happ])
  rw [happ] at hh
  rw [prediction_eq_toNat_of_priorPositive]
  · exact hh
  · intro v hv
    apply predictionCoefficient_pos_of_lt_firstNonpositive (by omega : 4 ≤ 4+(s+2)) D
    rcases htest with h | h <;> omega


/-- After the nonlinear early-range and reflection theorems, only the
small first-six sum or the lower half of the complete intersection remains. -/
theorem geometric_test_of_pfaffian_and_plane {s : ℕ} (D : Fin (4+(s+2)) → ℕ)
    (hSort : Monotone D) (t : ℕ) (htest : IsCutoffTest (by omega) D t)
    (hmin : ∀ i, 2 ≤ D i) (hact : ∀ i, D i < t)
    (hind : ∀ (k : ℕ) (g : Fin k → ℕ), (∀ i, 0 < g i) →
      (∑ i, g i) < (∑ i, D i) → ∀ v, genericHilbertFunction 4 g v = predictedHilbertFunction 4 g v)
    (hpfaffian : 2 * D 0 - 2 ≤ t →
      (∑ i : Fin 4, D (i.castAdd (s+2))) + D (Fin.natAdd 4 (0 : Fin (s+2))) +
        D (Fin.natAdd 4 (1 : Fin (s+2))) ≤ 3*t+4 →
      genericHilbertFunction 4 D t ≤ predictedHilbertFunction 4 D t)
    (hplane : 2 * D 0 - 2 ≤ t →
      2*t ≤ (∑ i : Fin 4, (D (i.castAdd (s+2)) - 1)) →
      genericHilbertFunction 4 D t ≤ predictedHilbertFunction 4 D t) :
    genericHilbertFunction 4 D t ≤ predictedHilbertFunction 4 D t := by
  by_cases hEarly : t ≤ 2 * D 0 - 3
  · exact (Early.genericHilbertFunction_early_eq_predicted (by have := hmin 0; omega)
      (fun i => hSort (Fin.zero_le i)) hEarly).le
  have ht : 2 * D 0 - 2 ≤ t := by omega
  by_cases hsum : (∑ i : Fin 4, D (i.castAdd (s+2))) + D (Fin.natAdd 4 (0 : Fin (s+2))) +
      D (Fin.natAdd 4 (1 : Fin (s+2))) ≤ 3*t+4
  · exact hpfaffian ht hsum
  by_cases hmid : 2*t ≤ ∑ i : Fin 4, (D (i.castAdd (s+2)) - 1)
  · exact hplane ht hmid
  · exact reflection_upper_at_cutoff D (fun i => by have := hmin i; omega)
      hSort t htest hact (by omega) (lt_of_not_ge hmid) hind

end FrobergFourMixed

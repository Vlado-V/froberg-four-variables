module

public import FrobergFour.Mixed.Multiplication
public import Mathlib.Algebra.MvPolynomial.Funext

/-! A finite collection of degreewise principal opens suffices for the entire
Hilbert function once its first vanishing degree is included. -/

@[expose] public section

noncomputable section

open scoped BigOperators

namespace FrobergFourMixed

universe u

theorem positiveTruncation_zero_of_nonpositive {a : ℕ → ℤ} {s t : ℕ}
    (hst : s ≤ t) (hs : a s ≤ 0) : positiveTruncation a t = 0 := by
  classical
  have h : ¬ ∀ v ∈ Finset.range (t + 1), 0 < a v := by
    intro hp
    exact (not_lt_of_ge hs) (hp s (Finset.mem_range.mpr (Nat.lt_succ_of_le hst)))
  unfold positiveTruncation
  exact ite_eq_right h

/-- A rational nonzero polynomial defines a nonempty open over every
characteristic-zero field. -/
theorem exists_eval₂_rat_ne_zero {σ : Type*} {K : Type*} [Field K] [CharZero K]
    {D : MvPolynomial σ ℚ} (hD : D ≠ 0) :
    ∃ a : σ → K, MvPolynomial.eval₂ (algebraMap ℚ K) a D ≠ 0 := by
  classical
  let : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  by_contra! h
  apply hD
  apply MvPolynomial.map_injective (algebraMap ℚ K) (RingHom.injective (algebraMap ℚ K))
  apply MvPolynomial.funext
  intro a
  simpa only [MvPolynomial.eval_map, map_zero] using h a

/-- Intersect the degreewise opens through a nonpositive coefficient, then
use propagation of vanishing in standard-graded quotients. -/
theorem rationalGenericHilbertAll_of_finite_open {n r T : ℕ} {d : Fin r → ℕ}
    (hcut : predictionCoefficient n d T ≤ 0)
    (hfinite : ∀ t ≤ T, ∃ D : MvPolynomial (CoefficientIndex n d) ℚ, D ≠ 0 ∧
      ∀ (K : Type u) [Field K] [CharZero K] (a : CoefficientIndex n d → K),
        MvPolynomial.eval₂ (algebraMap ℚ K) a D ≠ 0 →
        hilbertFunction K n (degreeIdeal K n d (coefficientForms K n d a)) t =
          predictedHilbertFunction n d t) : RationalGenericHilbertAll.{u} n d := by
  classical
  choose D hD hval using fun v : Fin (T + 1) => hfinite v (Nat.le_of_lt_succ v.isLt)
  let P := ∏ v : Fin (T + 1), D v
  have hP : P ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun v _ => hD v)
  refine ⟨P, hP, ?_⟩
  intro K _ _
  refine ⟨exists_eval₂_rat_ne_zero hP, ?_⟩
  intro a ha
  let ev := MvPolynomial.eval₂Hom (algebraMap ℚ K) a
  change ev P ≠ 0 at ha
  have hpiece (t : ℕ) (ht : t ≤ T) :
      hilbertFunction K n (degreeIdeal K n d (coefficientForms K n d a)) t =
        predictedHilbertFunction n d t := by
    let v : Fin (T + 1) := ⟨t, Nat.lt_succ_of_le ht⟩
    change ev (∏ v : Fin (T + 1), D v) ≠ 0 at ha
    rw [map_prod] at ha
    have hv : ev (D v) ≠ 0 := (Finset.prod_ne_zero_iff.mp ha) v (Finset.mem_univ v)
    exact hval v K a hv
  intro t
  by_cases ht : t ≤ T
  · exact hpiece t ht
  · have hT : T ≤ t := le_of_lt (lt_of_not_ge ht)
    have hzero (v : ℕ) (hv : T ≤ v) : predictedHilbertFunction n d v = 0 :=
      positiveTruncation_zero_of_nonpositive hv hcut
    have hbase := (hpiece T le_rfl).trans (hzero T le_rfl)
    rw [hzero t hT]
    exact hilbertFunction_zero_of_le _ hT hbase

end FrobergFourMixed

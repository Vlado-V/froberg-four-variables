module

public import FrobergFour.Mixed.GenericPointChartResidue
public import FrobergFour.Mixed.NoPairRatio
public import FrobergFour.Mixed.ReflectionGeneric
import Mathlib.Algebra.CharP.Algebra

/-! The generic upper bound beyond the stabilization degree of the first point scheme. -/

@[expose] public section

noncomputable section

namespace FrobergFourMixed

open scoped BigOperators

attribute [local instance] MvPolynomial.gradedAlgebra genericPointGradedAlgebra homogeneousAwayAlgebra

/-- The dimensions of the evaluated homogeneous pieces are nondecreasing. -/
theorem genericPointHilbert_monotone {n : ℕ} (d : Fin n → ℕ)
    (hreg : genericChartCoordinate d ∈ nonZeroDivisors (GenericPointRing d)) :
    Monotone (genericHilbertFunction (n + 1) d) := by
  let _ := genericPointChart_moduleFinite d hreg
  intro u v huv
  rw [← finrank_genericPointPiece d hreg u, ← finrank_genericPointPiece d hreg v]
  exact Submodule.finrank_mono (dehomogeneousPiece_mono _ _ (by exact_mod_cast huv))

/-- The specialization argument in the stable range of the point scheme.
When the cofactor images do not fill the scheme, there are no pair terms from
the last generators in the tested signed coefficient. -/
theorem genericHilbertFunction_point_chart_bound {n r : ℕ} (hn : 0 < n)
    (d : Fin n → ℕ) (e : Fin r → ℕ) (t : ℕ) (hd : ∀ i, 0 < d i)
    (hreg : genericChartCoordinate d ∈ nonZeroDivisors (GenericPointRing d))
    (ht : pointSocleDegree d ≤ t) (he : ∀ i, e i ≤ t) :
    genericHilbertFunction (n + 1) (Fin.append d e) t ≤
      (predictionCoefficient (n + 1) (Fin.append d e) t).toNat := by
  classical
  let L := GenericField (n + 1) d
  let _ : CharZero L := charZero_of_injective_algebraMap (algebraMap ℚ L).injective
  obtain ⟨f, hf⟩ := exists_genericPointChart_hilbertFunction hn d hd hreg e t ht he
  have hbound := genericHilbertFunction_le_tuple (concatForms (ambientPointForms d) f) t
  rw [degreeIdeal_concatForms] at hbound
  change genericHilbertFunction (n + 1) (Fin.append d e) t ≤
    hilbertFunction L (n + 1) (genericPointIdeal d ⊔ Ideal.span (Set.range fun i => (f i).val)) t at hbound
  rw [hf] at hbound
  let N := ∏ i, d i
  let B := genericHilbertFunction (n + 1) d
  let C := ∑ i, B (t - e i)
  change genericHilbertFunction (n + 1) (Fin.append d e) t ≤ N - C at hbound
  by_cases hfill : N ≤ C
  · exact hbound.trans (by simp [Nat.sub_eq_zero_of_le hfill])
  have hpairs : ∀ i j : Fin r, i < j → t < e i + e j := by
    intro i j hij
    by_contra! hpair
    have he' : e j ≤ t - e i := by have := he i; omega
    have hmono := genericPointHilbert_monotone d hreg he'
    have hlarge := genericPointHilbert_complement_exceeds hn d hd hreg (e j) t ht
    change N < B (e j) + B (t - e j) at hlarge
    have htwo : B (t - e i) + B (t - e j) ≤ C := by
      have hsum := Finset.sum_le_sum_of_subset (f := fun k => B (t - e k))
        (Finset.subset_univ ({i, j} : Finset (Fin r)))
      simpa [hij.ne, C] using hsum
    change B (e j) ≤ B (t - e i) at hmono
    omega
  have hsigned : predictionCoefficient (n + 1) (Fin.append d e) t = ((N - C : ℕ) : ℤ) := by
    rw [predictionCoefficient_append_eq_sub_of_no_pairs (n + 1) d e hpairs,
      predictionCoefficient_pointChart_eq_product d t ht, Nat.cast_sub (Nat.le_of_lt (lt_of_not_ge hfill))]
    congr 1
    unfold C
    push_cast
    apply Finset.sum_congr rfl
    intro i _
    simp only [shiftedSequence, ite_eq_left (he i), B]
    exact (genericHilbertFunction_eq_coefficient_of_le (Nat.succ_pos _) (Nat.le_succ _) d _).symm
  simpa only [hsigned, Int.toNat_natCast] using hbound

/-- Lemma 3.1 for the three smallest degrees of the four-variable tuple. -/
theorem genericHilbertFunction_four_point_chart_bound {r : ℕ}
    (d : Fin 3 → ℕ) (e : Fin r → ℕ) (t : ℕ) (hd : ∀ i, 0 < d i)
    (ht : pointSocleDegree d ≤ t) (he : ∀ i, e i ≤ t) :
    genericHilbertFunction 4 (Fin.append d e) t ≤ (predictionCoefficient 4 (Fin.append d e) t).toNat :=
  genericHilbertFunction_point_chart_bound (by decide : 0 < 3) d e t hd
    (genericCoordinate_nonZeroDivisor_four d hd) ht he

end FrobergFourMixed

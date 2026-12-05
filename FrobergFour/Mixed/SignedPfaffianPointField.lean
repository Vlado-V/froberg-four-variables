module

public import FrobergFour.Mixed.SignedPfaffianValueCharts
public import FrobergFour.Mixed.PfaffianGenericCover
public import FrobergFour.Mixed.SignedCrossRank
public import FrobergFour.Mixed.SignedPfaffianWitness

/-! The balanced signed Pfaffian fibre admits a unit cover by the
principal pivots containing every negative index. -/

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace FrobergFourMixed

open Matrix MvPolynomial
open FrobergFour.Pfaffian FrobergFour.PfaffianHomotopy

variable {K : Type*} [Field K] [CharZero K]

abbrev SignedWeightedPfaffianFibre (h : ℕ)
    (tail : SignedValueIndex h → MvPolynomial (Fin 3) K) :=
  WeightedPfaffianFibre (d := h+1) tail (signedValueMatrix K h)

omit [CharZero K] in
theorem signedValueMatrix_skew (h : ℕ) :
    ∀ i j, signedValueMatrix K h i j = -signedValueMatrix K h j i :=
  fun i j => congrArg (fun B => B j i) (signedMatrix_skew h X)

theorem signedWeightedPfaffianFibre_pivots_cover (h : ℕ)
    (tail : SignedValueIndex h → MvPolynomial (Fin 3) K) :
    Ideal.span (Set.range (fun e : SignedPfaffianPivot h =>
      weightedGenericPivot (d := h+1) tail (signedValueMatrix K h) (signedValuePivot K h e))) = ⊤ := by
  apply weightedPfaffianFibre_pivots_cover (d := h+1) tail (signedValueMatrix K h)
    (fun (e : SignedPfaffianPivot h) (i : Fin (2*h)) => (signedPivotOrdering h e).symm (.inl i))
    (signedValueMatrix_skew h)
  intro E _ _ _ a ha x M _
  obtain ⟨e, he⟩ := weightedSignedCross_has_pivot h a ha tail x (by simp)
  refine ⟨e, ?_⟩
  dsimp only [M, signedValueMatrix]
  rw [map_signedMatrix]
  let v := fun i => a i + aeval x (tail i)
  have hv : (eval₂Hom (algebraMap K E) v : MvPolynomial (SignedValueIndex h) K → E) ∘ X = v := by
    funext i
    exact eval₂Hom_X' (algebraMap K E) v i
  rw [hv]
  exact signedMatrix_pivot_det_ne_zero h e v he

theorem signedValueCharts_overlap (h : ℕ) (e e' : SignedPfaffianPivot h) :
    algebraMap (MvPolynomial (SignedValueIndex h) K ⧸ signedValueIdeal K h)
      (Localization.Away (Ideal.Quotient.mk (signedValueIdeal K h) (signedValuePivot K h e)))
      (Ideal.Quotient.mk (signedValueIdeal K h) (signedValuePivot K h e')) ≠ 0 := by
  let a := signedChartWitness K h
  let ev : MvPolynomial (SignedValueIndex h) K →+* K := MvPolynomial.eval a
  have hEval : (signedValueMatrix K h).map ev = signedMatrix h a := by
    rw [signedValueMatrix, map_signedMatrix]
    congr 1
    funext i
    exact eval_X i
  let q : (MvPolynomial (SignedValueIndex h) K ⧸ signedValueIdeal K h) →+* K :=
    Ideal.Quotient.lift _ ev (by
      change signedValueIdeal K h ≤ RingHom.ker ev
      apply Ideal.span_le.mpr
      rintro _ ⟨i, rfl⟩
      change ev (signedMaximalPfaffians _ (h+1) (signedValueMatrix K h) i) = 0
      rw [map_signedMaximalPfaffians _ ev (h+1) _ (signedValueMatrix_skew h) i]
      change signedMaximalPfaffians K (h+1) ((signedValueMatrix K h).map ev) i = 0
      rw [hEval]
      exact signedChartWitness_maximalPfaffians_zero K h i)
  have hq (p : SignedPfaffianPivot h) :
      q (Ideal.Quotient.mk (signedValueIdeal K h) (signedValuePivot K h p)) ≠ 0 := by
    change ev (signedValuePivot K h p) ≠ 0
    rw [signedValuePivot, ev.map_det]
    let f := fun i : Fin (2*h) => (signedPivotOrdering h p).symm (.inl i)
    change (((signedValueMatrix K h).map ev).submatrix f f).det ≠ 0
    rw [hEval]
    exact signedChartWitness_pivot_det_ne_zero K h p
  exact chartImage_ne_zero_of_witness q _ _ (isUnit_iff_ne_zero.mpr (hq e)) (hq e')

/-- The finite nonempty generic balanced signed fibre is a field. Its
principal chart, overlap, and cover hypotheses follow from independent
upper-positive and cross-block constants. -/
theorem signedWeightedPfaffianFibre_isField (h : ℕ)
    (tail : SignedValueIndex h → MvPolynomial (Fin 3) K)
    [Nontrivial (SignedWeightedPfaffianFibre h tail)]
    [Module.Finite (WeightedPfaffianField (SignedValueIndex h) K) (SignedWeightedPfaffianFibre h tail)] :
    IsField (SignedWeightedPfaffianFibre h tail) := by
  apply weightedPfaffianFibre_isField_of_charts (d := h+1) tail (signedValueMatrix K h)
    (signedValuePivot K h) (signedValueMatrix_skew h)
  · exact signedWeightedPfaffianFibre_pivots_cover h tail
  · exact signedValueChart_isDomain K h
  · exact signedValueCharts_overlap h

end FrobergFourMixed

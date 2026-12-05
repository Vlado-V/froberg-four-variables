module

public import FrobergFour.Mixed.AffineChart
public import FrobergFour.Mixed.PointChartEvaluation
public import FrobergFour.Mixed.PfaffianConormal

/-! The coefficient evaluation in Appendix B.1 on a projective point chart. -/

@[expose] public section

noncomputable section

namespace FrobergFour.Mixed.PointChart

open FrobergFourMixed HomogeneousLocalization MvPolynomial

attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance] FrobergFourMixed.homogeneousAwayAlgebra
attribute [local instance] PointChart.gradedAlgebra

variable {K : Type*} [Field K] {n r : ℕ} {d₀ : Fin r → ℕ}
variable (f₀ : (i : Fin r) → Forms K n (d₀ i))
variable {L : CoordinateRing f₀} (hL : L ∈ grade f₀ 1)

private theorem chartEval_mk_form (v : ℕ) (p : Forms K n v) :
    chartEval (grade f₀) hL (Ideal.Quotient.mk (degreeIdeal K n d₀ f₀) p.val) =
      evaluation f₀ hL v p :=
  chartEval_homogeneous (grade f₀) hL (quotientGradeMap (Forms K n) _ v p)

/-- Evaluate a polynomial by reducing modulo the ideal and dividing each
homogeneous summand by the corresponding power of `L`. -/
def algEvaluation : Poly K n →ₐ[K] Chart f₀ L where
  toRingHom := (chartEval (grade f₀) hL).comp (Ideal.Quotient.mk (degreeIdeal K n d₀ f₀))
  commutes' c := by
    let oneForm : Forms K n 0 := ⟨1, isHomogeneous_one (Fin n) K⟩
    let p := c • oneForm
    have hp : p.val = C c := by simp [p, oneForm, Algebra.smul_def]
    change chartEval (grade f₀) hL (Ideal.Quotient.mk (degreeIdeal K n d₀ f₀) (C c)) = _
    rw [← hp, chartEval_mk_form f₀ hL 0 p]
    simp only [p, LinearMap.map_smul, oneForm, evaluation_one, Algebra.smul_def, mul_one]

theorem algEvaluation_form (v : ℕ) (p : Forms K n v) :
    algEvaluation f₀ hL p.val = evaluation f₀ hL v p := chartEval_mk_form f₀ hL v p

theorem algEvaluation_section (l : Forms K n 1)
    (hl : Ideal.Quotient.mk (degreeIdeal K n d₀ f₀) l.val = L) :
    algEvaluation f₀ hL l.val = 1 := by
  change chartEval (grade f₀) hL (Ideal.Quotient.mk (degreeIdeal K n d₀ f₀) l.val) = _
  rw [hl, chartEval_section]

theorem algEvaluation_form_eq_zero_iff (hregular : L ∈ nonZeroDivisors (CoordinateRing f₀))
    (v : ℕ) (p : Forms K n v) :
    algEvaluation f₀ hL p.val = 0 ↔ p.val ∈ degreeIdeal K n d₀ f₀ := by
  rw [algEvaluation_form, ← LinearMap.mem_ker, ker_evaluation f₀ hL hregular v, LinearMap.mem_ker]
  exact Ideal.Quotient.eq_zero_iff_mem

theorem evaluation_surjective_of_piece_eq_top (v : ℕ) (hfull : piece f₀ hL v = ⊤) :
    Function.Surjective (evaluation f₀ hL v) :=
  LinearMap.range_eq_top.mp ((range_evaluation f₀ hL v).trans hfull)

section Coordinate

variable (m : ℕ) {d : Fin r → ℕ} (f : (i : Fin r) → Forms K (m + 1) (d i))

/-- The first variable as a linear form in the homogeneous coordinate ring. -/
abbrev chartCoordinate : CoordinateRing f :=
  Ideal.Quotient.mk (degreeIdeal K (m + 1) d f) (X 0)

theorem chartCoordinate_mem_grade : chartCoordinate m f ∈ grade f 1 :=
  Submodule.mem_map_of_mem (isHomogeneous_X K (0 : Fin (m + 1)))

/-- The quotient by the dehomogenized equations is the projective chart at
the first coordinate, with its coefficient-field algebra structure. -/
def coordinateAtOneChartEquiv :
    (Poly K m ⧸ (degreeIdeal K (m + 1) d f).map (coordinateAtOne m).toRingHom) ≃ₐ[K]
      Chart f (chartCoordinate m f) := by
  let I := degreeIdeal K (m + 1) d f
  let L := chartCoordinate m f
  let e := (coordinateAtOneReductionEquiv m I).symm.toRingEquiv.trans
    (awayEquivAffineSection (grade f) (chartCoordinate_mem_grade m f)).symm
  refine AlgEquiv.ofRingEquiv (f := e) (fun c => ?_)
  change e (Ideal.Quotient.mk _ (C c)) = algebraMap K (Chart f L) c
  change (awayEquivAffineSection (grade f) (chartCoordinate_mem_grade m f)).symm
    ((coordinateAtOneReductionEquiv m I).symm (Ideal.Quotient.mk _ (C c))) = _
  have h : (coordinateAtOneReductionEquiv m I).symm (Ideal.Quotient.mk _ (C c)) =
      Ideal.Quotient.mk _ (Ideal.Quotient.mk I (C c)) := by
    apply (coordinateAtOneReductionEquiv m I).injective
    rw [AlgEquiv.apply_symm_apply, coordinateAtOneReductionEquiv_apply_mk,
      show coordinateAtOne m (C c) = C c from (coordinateAtOne m).commutes c]
  rw [h]
  exact (algEvaluation f (chartCoordinate_mem_grade m f)).commutes c

theorem coordinateAtOneChartEquiv_apply_mk (p : Poly K (m + 1)) :
    coordinateAtOneChartEquiv m f (Ideal.Quotient.mk _ (coordinateAtOne m p)) =
      algEvaluation f (chartCoordinate_mem_grade m f) p := by
  change (awayEquivAffineSection (grade f) (chartCoordinate_mem_grade m f)).symm
    ((coordinateAtOneReductionEquiv m (degreeIdeal K (m + 1) d f)).symm
      (Ideal.Quotient.mk _ (coordinateAtOne m p))) = _
  rw [← coordinateAtOneReductionEquiv_apply_mk, AlgEquiv.symm_apply_apply]
  rfl

theorem polynomialChartEvaluation_coordinateAtOne
    (hField : IsField (Chart f (chartCoordinate m f))) :
    letI : Field (Chart f (chartCoordinate m f)) := hField.toField
    polynomialChartEvaluation (coordinateAtOne m) _ (coordinateAtOneChartEquiv m f) =
      algEvaluation f (chartCoordinate_mem_grade m f) := by
  let : Field (Chart f (chartCoordinate m f)) := hField.toField
  apply AlgHom.ext
  intro p
  exact coordinateAtOneChartEquiv_apply_mk m f p

end Coordinate

end FrobergFour.Mixed.PointChart

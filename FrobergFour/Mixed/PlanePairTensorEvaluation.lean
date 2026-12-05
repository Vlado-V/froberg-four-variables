module

public import FrobergFour.Mixed.PlanePairBaseData
public import FrobergFour.Mixed.PlaneChartEvaluationRange
public import FrobergFour.Mixed.PlanePairContractions

/-! Evaluation on the simultaneous universal plane pair as the scalar extension
of evaluation over the field of its fixed coefficients. -/

@[expose] public section

noncomputable section

namespace FrobergFour.Mixed

open FrobergFourMixed
open scoped TensorProduct

attribute [local instance] homogeneousAwayAlgebra

theorem tensorPlaneCIChartEquiv_comp_baseChange {K L : Type*} [Field K] [Field L] [Algebra K L]
    {α β : ℕ} (p : Forms K 3 α) (q : Forms K 3 β) (p' : Forms L 3 α) (q' : Forms L 3 β)
    (hp : MvPolynomial.map (algebraMap K L) p.val = p'.val)
    (hq : MvPolynomial.map (algebraMap K L) q.val = q'.val) :
    (tensorPlaneCIChartEquiv p q p' q' hp hq).toAlgHom.comp
      (planeEvaluationBaseChange (F := L) (planeCIChartEval p q)) = planeCIChartEval p' q' := by
  apply MvPolynomial.algHom_ext
  intro i
  rw [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, planeEvaluationBaseChange, AlgHom.comp_apply,
    AlgEquiv.coe_toAlgHom, MvPolynomial.algebraTensorAlgEquiv_symm_X,
    Algebra.TensorProduct.map_tmul, AlgHom.id_apply, tensorPlaneCIChartEquiv_tmul_eval,
    map_one, one_mul, MvPolynomial.map_X]

end FrobergFour.Mixed

namespace FrobergFourMixed.PlaneInductionTuple

open FrobergFourMixed FrobergFour.Mixed
open scoped TensorProduct

attribute [local instance] MvPolynomial.gradedAlgebra homogeneousAwayAlgebra

variable {m k : ℕ} (d : Fin 2 → ℕ) (a : Fin m → ℕ) (e : Fin k → ℕ)

def planePairBaseTensorEquiv :
    F d a e ⊗[PlanePairBase d a e] PlanePairBaseChart d a e ≃ₐ[F d a e]
      PlaneCIChart (planeFixed d a e 0) (planeFixed d a e 1) :=
  tensorPlaneCIChartEquiv (planePairBaseFixed d a e 0) (planePairBaseFixed d a e 1)
    (planeFixed d a e 0) (planeFixed d a e 1)
    (planePairBaseFixed_map d a e 0) (planePairBaseFixed_map d a e 1)

def planePairTensorEquiv :
    F d a e ⊗[PlanePairBase d a e] PlanePairBaseChart d a e ≃ₐ[F d a e] PlanePairChart d a e :=
  (planePairBaseTensorEquiv d a e).trans (planePairChartEquiv d a e).symm

def planePairTensorEval :
    sectionRing d a e →ₐ[F d a e] F d a e ⊗[PlanePairBase d a e] PlanePairBaseChart d a e :=
  (planePairTensorEquiv d a e).symm.toAlgHom.comp
    (chartEvalAlgHom (sectionGrade d a e) (planeChartCoordinate_mem d a e))

abbrev planePairTensorEvalAt (v : ℕ) :=
  (planePairTensorEval d a e).toLinearMap.comp (sectionGrade d a e v).subtype

abbrev planePairBaseEval : Poly (PlanePairBase d a e) 3 →ₐ[PlanePairBase d a e] PlanePairBaseChart d a e :=
  planeCIChartEval (planePairBaseFixed d a e 0) (planePairBaseFixed d a e 1)

private theorem planePairChartEquiv_eval (x : sectionRing d a e) :
    planePairChartEquiv d a e (chartEvalAlgHom (sectionGrade d a e) (planeChartCoordinate_mem d a e) x) =
      chartEvalAlgHom (planeCIGrade (planeFixed d a e 0) (planeFixed d a e 1))
        (planeCISection_mem (planeFixed d a e 0) (planeFixed d a e 1)) (planePairEquiv d a e x) := by
  let f := planeFixed d a e 0
  let g := planeFixed d a e 1
  let _ := quotientGradedAlgebra (Forms (F d a e) 3) (planeCIIdeal f g)
    (planeCIIdeal_homogeneous f g)
  exact gradedChartEquiv_chartEval (sectionGrade d a e) (planeCIGrade f g)
    (planePairEquiv d a e) (planePairEquiv_planeChartCoordinate d a e)
    (planeChartCoordinate_mem d a e) (planeCISection_mem f g) x

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem planePairTensorEval_ternary_mk (p : Poly (F d a e) 3) :
    planePairTensorEval d a e ((planePairEquiv d a e).symm
      (Ideal.Quotient.mk (planeCIIdeal (planeFixed d a e 0) (planeFixed d a e 1)) p)) =
      planeEvaluationBaseChange (F := F d a e) (planePairBaseEval d a e) p := by
  let f := planeFixed d a e 0
  let g := planeFixed d a e 1
  let T := planePairBaseTensorEquiv d a e
  let C := planePairChartEquiv d a e
  let S := planePairTensorEquiv d a e
  let x := (planePairEquiv d a e).symm (Ideal.Quotient.mk (planeCIIdeal f g) p)
  apply T.injective
  have hS (y) : C (S y) = T y := by
    change C (C.symm (T y)) = T y
    exact C.apply_symm_apply (T y)
  calc
    T (planePairTensorEval d a e x) = C (S (planePairTensorEval d a e x)) := (hS _).symm
    _ = C (chartEvalAlgHom (sectionGrade d a e) (planeChartCoordinate_mem d a e) x) :=
      congrArg C (S.apply_symm_apply _)
    _ = planeCIChartEval f g p := by
      rw [planePairChartEquiv_eval]
      exact congrArg (chartEvalAlgHom (planeCIGrade f g) (planeCISection_mem f g))
        ((planePairEquiv d a e).apply_symm_apply _)
    _ = T (planeEvaluationBaseChange (F := F d a e) (planePairBaseEval d a e) p) :=
      (DFunLike.congr_fun (tensorPlaneCIChartEquiv_comp_baseChange
        (planePairBaseFixed d a e 0) (planePairBaseFixed d a e 1) f g
        (planePairBaseFixed_map d a e 0) (planePairBaseFixed_map d a e 1)) p).symm

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
/-- Extending the base evaluation on the three polynomial coordinates is exactly
evaluation in the simultaneous universal chart and its tensor model. -/
theorem planePairTensorEval_comp_ternary :
    (planePairTensorEval d a e).comp ((planePairEquiv d a e).symm.toAlgHom.comp
      (Ideal.Quotient.mkₐ (F d a e) (planeCIIdeal (planeFixed d a e 0) (planeFixed d a e 1)))) =
      planeEvaluationBaseChange (F := F d a e) (planePairBaseEval d a e) :=
  AlgHom.ext (planePairTensorEval_ternary_mk d a e)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
theorem planePairTensorEval_at_poly (x : Poly (F d a e) 4) :
    planePairTensorEval d a e (Ideal.Quotient.mk _ (Ideal.Quotient.mk _ x)) =
      planeEvaluationBaseChange (F := F d a e) (planePairBaseEval d a e)
        (coordinateSection 3 x) := by
  have h := (planePairEquiv d a e).symm_apply_eq.mpr (planePairEquiv_apply_mk d a e x).symm
  exact (congrArg (planePairTensorEval d a e) h.symm).trans
    (planePairTensorEval_ternary_mk d a e (coordinateSection 3 x))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
/-- Every canonical graded piece has precisely the base-changed evaluation
image of the corresponding ternary graded piece. -/
theorem planePairTensorEvalAt_range (v : ℕ) :
    (planePairTensorEvalAt d a e v).range =
      (planeCIPiece (planePairBaseFixed d a e 0) (planePairBaseFixed d a e 1) (v : ℤ)).baseChange
        (F d a e) := by
  let I := planeCIIdeal (planeFixed d a e 0) (planeFixed d a e 1)
  let q := (planePairGradeEquiv d a e v).symm.toLinearMap.comp
    (quotientGradeMap (Forms (F d a e) 3) I v)
  have hq : Function.Surjective q := (planePairGradeEquiv d a e v).symm.surjective.comp
    (quotientGradeMap_surjective (Forms (F d a e) 3) I v)
  have hmap :
      (planePairTensorEvalAt d a e v).comp q =
        (planeEvaluationBaseChange (F := F d a e) (planePairBaseEval d a e)).toLinearMap.comp
          (Forms (F d a e) 3 v).subtype := by
    apply LinearMap.ext
    intro x
    have hx : (q x).val = (planePairEquiv d a e).symm (Ideal.Quotient.mk I x.val) := by
      apply (planePairEquiv d a e).injective
      rw [AlgEquiv.apply_symm_apply]
      change (planePairGradeEquiv d a e v (q x)).val = _
      exact congrArg Subtype.val ((planePairGradeEquiv d a e v).apply_symm_apply
        (quotientGradeMap (Forms (F d a e) 3) I v x))
    change planePairTensorEval d a e (q x).val = _
    exact (congrArg (planePairTensorEval d a e) hx).trans
      (planePairTensorEval_ternary_mk d a e x.val)
  rw [← Submodule.map_top, ← LinearMap.range_eq_top.mpr hq, ← LinearMap.range_comp,
    hmap, range_planeEvaluationBaseChange, planeCIChartEval_range]

theorem planePairTensorEvalAt_apply (v : ℕ) (x : sectionGrade d a e v) :
    planePairTensorEvalAt d a e v x = (planePairTensorEquiv d a e).symm
      (dehomogenize (sectionGrade d a e) (planeChartCoordinate_mem d a e) v x) :=
  congrArg (planePairTensorEquiv d a e).symm
    (chartEvalAlgHom_homogeneous (sectionGrade d a e) (planeChartCoordinate_mem d a e) x)

theorem planePairTensorEvalAt_injective (hd : ∀ i, 0 < d i) (v : ℕ) :
    Function.Injective (planePairTensorEvalAt d a e v) := by
  intro x y h
  simp only [planePairTensorEvalAt_apply] at h
  exact dehomogenize_injective (sectionGrade d a e) (planeChartCoordinate_mem d a e)
    (planePairChart_data d a e hd).2.1 v ((planePairTensorEquiv d a e).symm.injective h)

theorem planePairTensorEvalAt_surjective (hd : ∀ i, 0 < d i) {v : ℕ}
    (hv : d 0 + d 1 - 2 ≤ v) :
    Function.Surjective (planePairTensorEvalAt d a e v) := by
  have hdeh : Function.Surjective (dehomogenize (sectionGrade d a e) (planeChartCoordinate_mem d a e) v) :=
    dehomogenize_surjective_of_reduction_zero (sectionGrade d a e) (planeChartCoordinate_mem d a e)
      (planePairChart_data d a e hd).2.2 hv
  intro y
  obtain ⟨x, hx⟩ := hdeh (planePairTensorEquiv d a e y)
  exact ⟨x, (planePairTensorEvalAt_apply d a e v x).trans
    ((congrArg (planePairTensorEquiv d a e).symm hx).trans
      ((planePairTensorEquiv d a e).symm_apply_apply y))⟩

end FrobergFourMixed.PlaneInductionTuple

module

public import FrobergFour.Mixed.BinaryCIResidue
public import FrobergFour.Mixed.CoordinateAtOne
public import FrobergFour.Mixed.GradedChartTransport
public import Mathlib.RingTheory.TensorProduct.MvPolynomial
public import Mathlib.RingTheory.TensorProduct.Quotient

/-! Scalar extension commutes with the affine chart of the plane pair, including
evaluation of each homogeneous form in the chart. -/

@[expose] public section

noncomputable section

namespace FrobergFour.Mixed

open FrobergFourMixed MvPolynomial
open Algebra.TensorProduct
open scoped TensorProduct

attribute [local instance] MvPolynomial.gradedAlgebra homogeneousAwayAlgebra

variable {k F : Type*} [Field k] [Field F] [Algebra k F]

private theorem algebraTensorAlgEquiv_comp_includeRight {n : ℕ} :
    (MvPolynomial.algebraTensorAlgEquiv k F (σ := Fin n)).toRingHom.comp
      (Algebra.TensorProduct.includeRight (R := k) (A := F) (B := Poly k n)).toRingHom =
      MvPolynomial.map (algebraMap k F) := by
  apply RingHom.ext
  intro p
  change MvPolynomial.algebraTensorAlgEquiv k F ((1 : F) ⊗ₜ[k] p) = _
  rw [MvPolynomial.algebraTensorAlgEquiv_tmul, one_smul]

/-- The base change of a polynomial quotient has the mapped defining ideal. -/
def tensorPolynomialQuotientEquiv {n : ℕ} (I : Ideal (Poly k n)) :
    F ⊗[k] (Poly k n ⧸ I) ≃ₐ[F] Poly F n ⧸ I.map (MvPolynomial.map (algebraMap k F)) :=
  (Algebra.TensorProduct.tensorQuotientEquiv F (Poly k n) F I).trans
    (Ideal.quotientEquivAlg _ _ (MvPolynomial.algebraTensorAlgEquiv k F)
      (by
        change I.map (MvPolynomial.map (algebraMap k F)) =
          (I.map (Algebra.TensorProduct.includeRight (R := k) (A := F)
            (B := Poly k n)).toRingHom).map
              (MvPolynomial.algebraTensorAlgEquiv k F (σ := Fin n)).toRingHom
        rw [Ideal.map_map, algebraTensorAlgEquiv_comp_includeRight]))

@[simp] theorem tensorPolynomialQuotientEquiv_tmul {n : ℕ} (I : Ideal (Poly k n))
    (a : F) (p : Poly k n) :
    tensorPolynomialQuotientEquiv I (a ⊗ₜ[k] Ideal.Quotient.mk I p) =
      algebraMap F (Poly F n ⧸ I.map (MvPolynomial.map (algebraMap k F))) a *
        Ideal.Quotient.mk _ (MvPolynomial.map (algebraMap k F) p) := by
  rw [tensorPolynomialQuotientEquiv, AlgEquiv.trans_apply, tensorQuotientEquiv_apply_tmul]
  change Ideal.Quotient.mk _ (MvPolynomial.algebraTensorAlgEquiv k F (a ⊗ₜ[k] p)) = _
  rw [MvPolynomial.algebraTensorAlgEquiv_tmul]
  exact ((Ideal.Quotient.mkₐ F _).toLinearMap.map_smul a _).trans (Algebra.smul_def a _)

section PlanePair

variable {a b : ℕ} (f : Forms k 3 a) (g : Forms k 3 b)

abbrev planeCIChartAffineIdeal := (planeCIIdeal f g).map (coordinateAtOne 2).toRingHom

/-- The degree-zero chart is the affine polynomial quotient of the plane pair. -/
def planeCIChartAffineEquiv :
    PlaneCIChart f g ≃ₐ[k] Poly k 2 ⧸ planeCIChartAffineIdeal f g :=
  (awayEquivAffineSectionAlg (planeCIGrade f g) (planeCISection_mem f g)).trans
    (coordinateAtOneReductionEquiv 2 (planeCIIdeal f g))

def planeCIChartEval : Poly k 3 →ₐ[k] PlaneCIChart f g :=
  (chartEvalAlgHom (planeCIGrade f g) (planeCISection_mem f g)).comp
    (Ideal.Quotient.mkₐ k (planeCIIdeal f g))

@[simp] theorem planeCIChartAffineEquiv_eval (p : Poly k 3) :
    planeCIChartAffineEquiv f g (planeCIChartEval f g p) =
      Ideal.Quotient.mk _ (coordinateAtOne 2 p) := by
  change coordinateAtOneReductionEquiv 2 (planeCIIdeal f g)
    (chartToAffine (planeCIGrade f g) (planeCISection f g)
      (chartEval (planeCIGrade f g) (planeCISection_mem f g) (Ideal.Quotient.mk _ p))) = _
  have h := (awayEquivAffineSection (planeCIGrade f g) (planeCISection_mem f g)).apply_symm_apply
    (Ideal.Quotient.mk (Ideal.span {planeCISection f g - 1}) (Ideal.Quotient.mk (planeCIIdeal f g) p))
  change chartToAffine (planeCIGrade f g) (planeCISection f g)
    (chartEval (planeCIGrade f g) (planeCISection_mem f g) (Ideal.Quotient.mk _ p)) = _ at h
  rw [h]
  exact coordinateAtOneReductionEquiv_apply_mk 2 (planeCIIdeal f g) p

variable (f' : Forms F 3 a) (g' : Forms F 3 b)
  (hf : MvPolynomial.map (algebraMap k F) f.val = f'.val)
  (hg : MvPolynomial.map (algebraMap k F) g.val = g'.val)

include hf hg in
theorem planeCIChartAffineIdeal_map :
    (planeCIChartAffineIdeal f g).map (MvPolynomial.map (algebraMap k F)) =
      planeCIChartAffineIdeal f' g' := by
  unfold planeCIChartAffineIdeal planeCIIdeal
  simp only [Ideal.map_span, Set.image_insert_eq, Set.image_singleton]
  change Ideal.span {MvPolynomial.map (algebraMap k F) (coordinateAtOne 2 f.val),
    MvPolynomial.map (algebraMap k F) (coordinateAtOne 2 g.val)} =
      Ideal.span {coordinateAtOne 2 f'.val, coordinateAtOne 2 g'.val}
  rw [← coordinateAtOne_map (algebraMap k F) 2 f.val, ← coordinateAtOne_map (algebraMap k F) 2 g.val,
    hf, hg]

/-- Scalar extension of the degree-zero chart is the chart of the mapped pair. -/
def tensorPlaneCIChartEquiv : F ⊗[k] PlaneCIChart f g ≃ₐ[F] PlaneCIChart f' g' :=
  (Algebra.TensorProduct.congr AlgEquiv.refl (planeCIChartAffineEquiv f g)).trans
    ((tensorPolynomialQuotientEquiv (planeCIChartAffineIdeal f g)).trans
      ((Ideal.quotientEquivAlgOfEq F (planeCIChartAffineIdeal_map f g f' g' hf hg)).trans
        (planeCIChartAffineEquiv f' g').symm))

@[simp] theorem tensorPlaneCIChartEquiv_tmul_eval (r : F) (p : Poly k 3) :
    tensorPlaneCIChartEquiv f g f' g' hf hg (r ⊗ₜ[k] planeCIChartEval f g p) =
      algebraMap F (PlaneCIChart f' g') r *
        planeCIChartEval f' g' (MvPolynomial.map (algebraMap k F) p) := by
  apply (planeCIChartAffineEquiv f' g').injective
  rw [tensorPlaneCIChartEquiv, AlgEquiv.trans_apply, AlgEquiv.trans_apply,
    AlgEquiv.trans_apply, AlgEquiv.apply_symm_apply, Algebra.TensorProduct.congr_apply,
    Algebra.TensorProduct.map_tmul, AlgEquiv.refl_toAlgHom, AlgHom.id_apply,
    AlgEquiv.coe_toAlgHom, planeCIChartAffineEquiv_eval, tensorPolynomialQuotientEquiv_tmul]
  rw [map_mul, map_mul, AlgEquiv.commutes, AlgEquiv.commutes,
    planeCIChartAffineEquiv_eval, Ideal.quotientEquivAlgOfEq_mk, coordinateAtOne_map]

end PlanePair

end FrobergFour.Mixed

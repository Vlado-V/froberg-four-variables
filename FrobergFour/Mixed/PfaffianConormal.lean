module

public import FrobergFour.Mixed.PfaffianPerturbation
public import FrobergFour.Mixed.CoordinateAtOne
public import FrobergFour.Mixed.AffineChart
public import FrobergFour.Mixed.QuotientGrading
public import Mathlib.RingTheory.Ideal.Cotangent

/-! The affine conormal kernel and relation evaluations in Appendix B.1. -/

@[expose] public section

noncomputable section

open scoped BigOperators

namespace FrobergFour.Mixed

open FrobergFourMixed

section Cotangent

variable {R ι : Type*} [CommRing R] [Fintype ι] (J : Ideal R)

/-- Send each standard basis vector to the conormal class of its equation. -/
def idealConormalMap (P : ι → J) : (ι → R ⧸ J) →ₗ[R ⧸ J] J.Cotangent where
  toFun a := ∑ i, a i • J.toCotangent (P i)
  map_add' a b := by simp [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c a := by simp [Pi.smul_apply, mul_smul, Finset.smul_sum]

theorem idealConormalMap_mk_eq_zero_iff (P : ι → J) (a : ι → R) :
    idealConormalMap J P (fun i => Ideal.Quotient.mk J (a i)) = 0 ↔
      (∑ i, a i * (P i : R)) ∈ J ^ 2 := by
  have hsmul (a : R) (p : J) :
      Ideal.Quotient.mk J a • J.toCotangent p = J.toCotangent (a • p) := rfl
  simp only [idealConormalMap, LinearMap.coe_mk, AddHom.coe_mk, hsmul, ← map_sum,
    Ideal.toCotangent_eq_zero, Submodule.coe_sum, Submodule.coe_smul_of_tower, smul_eq_mul]

variable {E : Type*} [CommRing E]

/-- The kernel of the conormal map with scalars identified with the chart ring. -/
def chartConormalSubmodule (e : R ⧸ J ≃+* E) (P : ι → J) : Submodule E (ι → E) where
  carrier := {v | idealConormalMap J P (fun i => e.symm (v i)) = 0}
  zero_mem' := by
    change idealConormalMap J P (fun _ => e.symm 0) = 0
    simp only [map_zero]
    exact map_zero (idealConormalMap J P)
  add_mem' := by
    intro u v hu hv
    change idealConormalMap J P (fun i => e.symm ((u + v) i)) = 0
    simp only [Pi.add_apply, map_add]
    change idealConormalMap J P ((fun i => e.symm (u i)) + (fun i => e.symm (v i))) = 0
    rw [map_add, hu, hv, zero_add]
  smul_mem' c u hu := by
    change idealConormalMap J P (fun i => e.symm ((c • u) i)) = 0
    simp only [Pi.smul_apply, smul_eq_mul, map_mul]
    change idealConormalMap J P (e.symm c • (fun i => e.symm (u i))) = 0
    rw [map_smul, hu, smul_zero]

theorem chartConormalSubmodule_mem_iff_mk (e : R ⧸ J ≃+* E) (P : ι → J) (a : ι → R) :
    (fun i => e (Ideal.Quotient.mk J (a i))) ∈ chartConormalSubmodule J e P ↔
      (∑ i, a i * (P i : R)) ∈ J ^ 2 := by
  change idealConormalMap J P (fun i => e.symm (e (Ideal.Quotient.mk J (a i)))) = 0 ↔ _
  simp only [RingEquiv.symm_apply_apply, idealConormalMap_mk_eq_zero_iff]

end Cotangent

section Chart

variable {K R E : Type*} [Field K] [CommRing R] [Algebra K R] [Field E] [Algebra K E]
  {n r : ℕ} {d : Fin r → ℕ}
  (φ : Poly K n →ₐ[K] R) (J : Ideal R) (e : (R ⧸ J) ≃ₐ[K] E)

/-- Evaluate on the affine chart and identify its quotient ring with the point field. -/
def polynomialChartEvaluation : Poly K n →ₐ[K] E :=
  e.toAlgHom.comp ((Ideal.Quotient.mkₐ K J).comp φ)

@[simp] theorem polynomialChartEvaluation_apply (p : Poly K n) :
    polynomialChartEvaluation φ J e p = e (Ideal.Quotient.mk J (φ p)) := rfl

variable (f : (i : Fin r) → Forms K n (d i)) (hf : ∀ i, φ (f i).val ∈ J)

/-- The affine conormal kernel `H` for the old list of equations. -/
def polynomialChartConormal : Submodule E (Fin r → E) :=
  chartConormalSubmodule J e.toRingEquiv (fun i => ⟨φ (f i).val, hf i⟩)

theorem polynomialChartConormal_mem_iff_affineSquare (t : ℕ)
    (b : (i : Fin r) → Multipliers K n (d i) t) :
    (fun i => polynomialChartEvaluation φ J e (b i).val) ∈ polynomialChartConormal φ J e f hf ↔
      φ ((multiplication f t b).val) ∈ J ^ 2 := by
  change (fun i => e.toRingEquiv (Ideal.Quotient.mk J (φ (b i).val))) ∈
      chartConormalSubmodule J e.toRingEquiv (fun i => ⟨φ (f i).val, hf i⟩) ↔ _
  rw [chartConormalSubmodule_mem_iff_mk, multiplication_val, map_sum]
  simp only [map_mul, mul_comm]

/-- Old relation evaluations lie in the conormal kernel. -/
theorem chartRelationImage_le_polynomialChartConormal (t : ℕ) :
    ChartRelationImage (polynomialChartEvaluation φ J e) f t ≤
      (polynomialChartConormal φ J e f hf).restrictScalars K := by
  rintro v ⟨b, rfl⟩
  change (fun i => polynomialChartEvaluation φ J e (b.val i).val) ∈
    polynomialChartConormal φ J e f hf
  rw [polynomialChartConormal_mem_iff_affineSquare]
  simp [LinearMap.mem_ker.mp b.property]

end Chart

section HomogeneousSquare

open MvPolynomial

attribute [local instance] MvPolynomial.gradedAlgebra

variable {K E : Type*} [Field K] [Field E] [Algebra K E] {n r : ℕ} {d : Fin r → ℕ}

/-- Setting the chart coordinate to one detects membership of homogeneous
elements when multiplication by that coordinate is injective on the quotient. -/
theorem coordinateAtOne_mem_map_iff_of_regular (I : Ideal (Poly K (n + 1)))
    (hI : I.IsHomogeneous (Forms K (n + 1)))
    (hreg : ∀ p : Poly K (n + 1), X 0 * p ∈ I → p ∈ I)
    {t : ℕ} (p : Forms K (n + 1) t) :
    coordinateAtOne n p.val ∈ I.map (coordinateAtOne n).toRingHom ↔ p.val ∈ I := by
  constructor
  · intro h
    let G := quotientGrade (Forms K (n + 1)) I
    let _ : GradedAlgebra G := quotientGradedAlgebra _ _ hI
    let L : G 1 := quotientGradeMap (Forms K (n + 1)) I 1 ⟨X 0, isHomogeneous_X K 0⟩
    let q : G t := quotientGradeMap (Forms K (n + 1)) I t p
    have hnonzero : L.val ∈ nonZeroDivisors (Poly K (n + 1) ⧸ I) := by
      apply mem_nonZeroDivisors_iff_left.mpr
      intro y hy
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
      change Ideal.Quotient.mk I (X 0 * a) = 0 at hy
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (hreg a (Ideal.Quotient.eq_zero_iff_mem.mp hy))
    have hsection : Ideal.Quotient.mk (Ideal.span {L.val - 1}) q.val = 0 := by
      apply (coordinateAtOneReductionEquiv n I).injective
      change coordinateAtOneReductionEquiv n I
        (Ideal.Quotient.mk _ (Ideal.Quotient.mk I p.val)) = coordinateAtOneReductionEquiv n I 0
      rw [coordinateAtOneReductionEquiv_apply_mk, map_zero, Ideal.Quotient.eq_zero_iff_mem]
      exact h
    have hchart : dehomogenize G L.property t q = 0 := by
      apply (awayEquivAffineSection G L.property).injective
      rw [map_zero]
      exact (chartToAffine_dehomogenize G L.property t q).trans hsection
    have hq : q = 0 := dehomogenize_injective G L.property hnonzero t
      (hchart.trans (map_zero _).symm)
    exact Ideal.Quotient.eq_zero_iff_mem.mp (congrArg Subtype.val hq)
  · exact fun h => Ideal.mem_map_of_mem (coordinateAtOne n).toRingHom h

variable (Q : Ideal (Poly K (n + 1)))
  (e : (Poly K n ⧸ Q.map (coordinateAtOne n).toRingHom) ≃ₐ[K] E)
  (f : (i : Fin r) → Forms K (n + 1) (d i)) (hf : ∀ i, (f i).val ∈ Q)

theorem polynomialChartConormal_mem_iff_homogeneousSquare
    (hQ : Q.IsHomogeneous (Forms K (n + 1)))
    (hreg : ∀ p : Poly K (n + 1), X 0 * p ∈ Q ^ 2 → p ∈ Q ^ 2)
    (t : ℕ) (b : (i : Fin r) → Multipliers K (n + 1) (d i) t) :
    (fun i => polynomialChartEvaluation (coordinateAtOne n) _ e (b i).val) ∈
        polynomialChartConormal (coordinateAtOne n) _ e f
          (fun i => Ideal.mem_map_of_mem (coordinateAtOne n).toRingHom (hf i)) ↔
      (multiplication f t b).val ∈ Q ^ 2 := by
  rw [polynomialChartConormal_mem_iff_affineSquare, ← Ideal.map_pow]
  apply coordinateAtOne_mem_map_iff_of_regular (Q ^ 2) _ hreg
  rw [pow_two]
  exact hQ.mul hQ

end HomogeneousSquare

end FrobergFour.Mixed

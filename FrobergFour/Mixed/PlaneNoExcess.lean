module

public import FrobergFour.Mixed.PlaneDescent
public import FrobergFour.Mixed.PlaneCoefficientOpen
public import FrobergFour.Mixed.NoPairRatio
import Mathlib.Algebra.CharP.Algebra
import Lean.Elab.Tactic.Omega

/-! The no-excess branch of the plane-section argument. -/

@[expose] public section

noncomputable section

open scoped BigOperators

namespace FrobergFourMixed

open FrobergFour.Mixed MvPolynomial Module

section GradeBridges

variable {K : Type*} [Field K] {n q : ℕ}

theorem finrank_quotientGrade_forms (I : Ideal (Poly K n)) (t : ℕ) :
    finrank K (quotientGrade (Forms K n) I t) = hilbertFunction K n I t := by
  change finrank K ((Forms K n t).map (Ideal.Quotient.mkₐ K I).toLinearMap) =
    finrank K ((Ideal.Quotient.mkₐ K I).toLinearMap.comp (Forms K n t).subtype).range
  rw [LinearMap.range_comp, Submodule.range_subtype]

attribute [local instance] MvPolynomial.gradedAlgebra

/-- The iterated quotient by the tail equations has the homogeneous
dimensions of the quotient by the two sets of generators together. -/
theorem finrank_quotientGrade_forms_adjoin {e : Fin q → ℕ}
    (I : Ideal (Poly K n)) (g : (i : Fin q) → Forms K n (e i)) (t : ℕ) :
    finrank K (quotientGrade (quotientGrade (Forms K n) I)
      (gradedFamilyIdeal (quotientGrade (Forms K n) I)
        (fun i => quotientGradeMap (Forms K n) I (e i) (g i))) t) =
      hilbertFunction K n (I ⊔ degreeIdeal K n e g) t := by
  let G := Forms K n
  let J := degreeIdeal K n e g
  have hJ :
      gradedFamilyIdeal (quotientGrade G I) (fun i => quotientGradeMap G I (e i) (g i)) =
        J.map (Ideal.Quotient.mkₐ K I) := by
    change Ideal.span (Set.range (fun i => Ideal.Quotient.mk I (g i).val)) = _
    unfold J degreeIdeal
    rw [Ideal.map_span, ← Set.range_comp]
    rfl
  rw [hJ]
  let C := quotientGrade (quotientGrade G I) (J.map (Ideal.Quotient.mkₐ K I)) t
  let E := (DoubleQuot.quotQuotEquivQuotSupₐ K I J).toLinearEquiv
  have hC : C.map E.toLinearMap = QuotientPiece (I ⊔ J) t := by
    ext z
    constructor
    · rintro ⟨_, ⟨_, ⟨p, hp, rfl⟩, rfl⟩, rfl⟩
      exact ⟨⟨p, hp⟩, rfl⟩
    · rintro ⟨p, rfl⟩
      exact ⟨_, ⟨_, ⟨p.val, p.property, rfl⟩, rfl⟩, rfl⟩
  exact (E.ofSubmodules C _ hC).finrank_eq

end GradeBridges

private theorem cast_sum_active_eq_shifted {q : ℕ} (d : Fin q → ℕ) (t : ℕ)
    (a : ℕ → ℕ) (b : ℕ → ℤ) (hab : ∀ v, (a v : ℤ) = b v) :
    ((∑ i : ActiveGenerators d t, a (t-d i.val) : ℕ) : ℤ) =
      ∑ i, shiftedSequence b (d i) t := by
  classical
  have hs :
      (∑ i ∈ (Finset.univ : Finset (Fin q)).filter (fun i => d i ≤ t), b (t-d i)) =
        ∑ i : ActiveGenerators d t, b (t-d i.val) :=
    Finset.sum_subtype _ (fun i => Finset.mem_filter_univ i) _
  push_cast
  simp only [hab, ← hs, Finset.sum_filter, shiftedSequence]

attribute [local instance] MvPolynomial.gradedAlgebra

set_option maxHeartbeats 800000 in
/-- When the summed cofactor dimensions fit in the plane target, the actual
generic four-variable multiplication is injective after quotienting by
the complete-intersection prefix. Only the ternary formula for the restricted
full list is needed. -/
theorem genericHilbertFunction_plane_no_excess {p q : ℕ}
    (hp : p < 3) (d : Fin p → ℕ) (e : Fin q → ℕ) (hd : ∀ i, 0 < d i) (t : ℕ)
    (hpairs : ∀ i j : Fin q, i < j → t < e i + e j)
    (hplaneFit : (∑ i, shiftedSequence (predictionCoefficient 3 d) (e i) t) ≤
      predictionCoefficient 3 d t)
    (hAnick : ∀ v, genericHilbertFunction 3 (Fin.append d e) v =
      predictedHilbertFunction 3 (Fin.append d e) v) :
    genericHilbertFunction 4 (Fin.append d e) t =
      (predictionCoefficient 4 (Fin.append d e) t).toNat := by
  let D := Fin.append d e
  let F := GenericField 4 D
  let a := genericCoefficients 4 D
  let f₀ := coefficientForms F 4 D a
  let ep : Fin p ↪ Fin (p+q) := Fin.castAddEmb q
  let es : Fin q ↪ Fin (p+q) := Fin.natAddEmb p
  have hpr : ∀ i, D (ep i) = d i := Fin.append_left d e
  have hsu : ∀ i, D (es i) = e i := Fin.append_right d e
  let f (i : Fin p) : Forms F 4 (d i) := formOfDegreeEq (hpr i) (f₀ (ep i))
  let g (i : Fin q) : Forms F 4 (e i) := formOfDegreeEq (hsu i) (f₀ (es i))
  let I := degreeIdeal F 4 d f
  let G := Forms F 4
  let C := quotientGrade G I
  have hI : I.IsHomogeneous G := gradedFamilyIdeal_isHomogeneous G f
  let _ := quotientGradedAlgebra G I hI
  let H₀ : G 1 := ⟨X 0, isHomogeneous_X F 0⟩
  let H : C 1 := quotientGradeMap G I 1 H₀
  let L : Ideal (Poly F 4 ⧸ I) := Ideal.span {Ideal.Quotient.mk I (X 0)}
  let P : ℕ → Submodule F ((Poly F 4 ⧸ I) ⧸ L) := quotientGrade C L
  let _ := quotientGradedAlgebra C L (span_singleton_isHomogeneous C H)
  let gC (i : Fin q) : C (e i) := quotientGradeMap G I (e i) (g i)
  let gP (i : Fin q) : P (e i) := quotientGradeMap C L (e i) (gC i)
  let _ : ∀ v, Module.Finite F (C v) := fun v =>
    Module.Finite.of_surjective (quotientGradeMap G I v)
      (quotientGradeMap_surjective G I v)
  let _ : ∀ v, Module.Finite F (P v) := fun v =>
    Module.Finite.of_surjective (quotientGradeMap C L v)
      (quotientGradeMap_surjective C L v)
  have hC (v : ℕ) : (finrank F (C v) : ℤ) = predictionCoefficient 4 d v := by
    change (finrank F (quotientGrade (Forms F 4) I v) : ℤ) = _
    rw [finrank_quotientGrade_forms,
      genericHilbertFunction_of_coefficient_sublist (n := 4) D d ep hpr]
    exact genericHilbertFunction_eq_coefficient_of_le (by decide) (by omega) d v
  have hP (v : ℕ) : (finrank F (P v) : ℤ) = predictionCoefficient 3 d v := by
    change (finrank F (quotientGrade (quotientGrade (Forms F (3+1)) I)
      (Ideal.span {Ideal.Quotient.mk I (X 0)}) v) : ℤ) = _
    rw [finrank_coordinateReduction_grade, coordinateSection_map_degreeIdeal,
      genericHilbertFunction_coordinateSection_sublist 3 D d ep hpr]
    exact genericHilbertFunction_eq_coefficient_of_le (by decide) hp.le d v
  have hconcat : concatForms f g = f₀ := by
    funext i
    induction i using Fin.addCases with
    | left j =>
      apply Subtype.ext
      rw [concatForms_val_castAdd]
      rfl
    | right j =>
      apply Subtype.ext
      rw [concatForms_val_natAdd]
      rfl
  have hreduced : concatForms
      (fun i => coordinateSectionForms 3 (d i) (f i))
      (fun i => coordinateSectionForms 3 (e i) (g i)) =
      (fun i => coordinateSectionForms 3 (D i) (f₀ i)) := by
    funext i
    induction i using Fin.addCases with
    | left j =>
      apply Subtype.ext
      rw [concatForms_val_castAdd, coordinateSectionForms_val, coordinateSectionForms_val]
      rfl
    | right j =>
      apply Subtype.ext
      rw [concatForms_val_natAdd, coordinateSectionForms_val, coordinateSectionForms_val]
      rfl
  have hPquot (v : ℕ) :
      finrank F (quotientGrade (R := F) (A := (Poly F 4 ⧸ I) ⧸ L)
        P (coordinateReducedTailIdeal 3 I g) v) =
        genericHilbertFunction 3 D v := by
    rw [finrank_coordinateReduction_grade_tail, coordinateSection_map_degreeIdeal,
      ← degreeIdeal_concatForms, hreduced]
    exact genericHilbertFunction_coordinateSection 3 D v
  have hreg : H.val ∈ nonZeroDivisors (Poly F 4 ⧸ I) :=
    genericCoordinate_nonZeroDivisor_of_coefficientSublist 3 D d ep hpr (by decide) hp.le
  have hH : Function.Injective (H.val * ·) := by
    apply (injective_iff_map_eq_zero (LinearMap.mulLeft F H.val)).mpr
    exact (mem_nonZeroDivisors_iff_left.mp hreg)
  have hPlane (v : ℕ) (hvt : v ≤ t) : Function.Injective (planeMultiplication C H gC v) := by
    change Function.Injective
      (activeMultiplication (K := F) (A := (Poly F 4 ⧸ I) ⧸ L) P (d := e) gP v)
    apply activeMultiplication_injective_of_dimensions
    have hPairsV (i j : Fin q) (hij : i < j) : v < e i + e j :=
      hvt.trans_lt (hpairs i j hij)
    have hFitV := sum_shiftedSequence_le_of_le hp d e hd hvt hplaneFit
    have hT := predictedHilbertFunction_append_partialCI_eq_toNat_of_no_pairs hp d e hd hPairsV
    have hA := hAnick v
    rw [hT, predictionCoefficient_append_eq_sub_of_no_pairs 3 d e hPairsV] at hA
    have hAI : (genericHilbertFunction 3 D v : ℤ) =
        predictionCoefficient 3 d v - ∑ i, shiftedSequence (predictionCoefficient 3 d) (e i) v := by
      change (genericHilbertFunction 3 (Fin.append d e) v : ℤ) = _
      rw [hA, Int.toNat_of_nonneg (sub_nonneg.mpr hFitV)]
    have hSum := cast_sum_active_eq_shifted e v (fun w => finrank F (P w))
      (predictionCoefficient 3 d) hP
    change (∑ i : ActiveGenerators e v, finrank F (P (v-e i.val))) +
      finrank F (quotientGrade (R := F) (A := (Poly F 4 ⧸ I) ⧸ L)
        P (coordinateReducedTailIdeal 3 I g) v) = finrank F (P v)
    rw [hPquot]
    apply Int.ofNat_inj.mp
    rw [Int.natCast_add, hSum, hAI, hP v]
    omega
  have hInjective := activeMultiplication_injective_of_plane C H
    (fun v => gradedMultiply_injective C H v hH) gC t hPlane
  have hRank := activeMultiplication_rank_add_quotient C gC t
  rw [LinearMap.finrank_range_of_inj hInjective, Module.finrank_pi_fintype] at hRank
  have hCquot :
      finrank F (quotientGrade C (gradedFamilyIdeal C (d := e) gC) t) =
        genericHilbertFunction 4 D t := by
    change finrank F (quotientGrade (quotientGrade (Forms F 4) I)
      (gradedFamilyIdeal (quotientGrade (Forms F 4) I)
        (fun i => quotientGradeMap (Forms F 4) I (e i) (g i))) t) = _
    rw [finrank_quotientGrade_forms_adjoin]
    change hilbertFunction F 4 (degreeIdeal F 4 d f ⊔ degreeIdeal F 4 e g) t = _
    rw [← degreeIdeal_concatForms, hconcat]
    rfl
  rw [hCquot] at hRank
  have hSum := cast_sum_active_eq_shifted e t (fun w => finrank F (C w))
    (predictionCoefficient 4 d) hC
  have hRankI := congrArg (fun x : ℕ => (x : ℤ)) hRank
  rw [Int.natCast_add, hSum, hC t] at hRankI
  rw [predictionCoefficient_append_eq_sub_of_no_pairs 4 d e hpairs]
  have hAnswer : (genericHilbertFunction 4 D t : ℤ) =
      predictionCoefficient 4 d t - ∑ i, shiftedSequence (predictionCoefficient 4 d) (e i) t := by
    omega
  exact (Int.toNat_natCast _).symm.trans (congrArg Int.toNat hAnswer)

end FrobergFourMixed

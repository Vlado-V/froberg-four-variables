module

public import FrobergFour.Mixed.PlanePairMultiplicationCoordinates

/-! Projecting the retained universal forms to the actual graded pieces
of the plane preserves independent coordinates over the fixed-pair field. -/

@[expose] public section

noncomputable section

namespace FrobergFourMixed.PlaneInductionTuple

open FrobergFourMixed FrobergFour.Mixed Module MvPolynomial Matrix
open scoped TensorProduct BigOperators

attribute [local instance] homogeneousAwayAlgebra
set_option maxRecDepth 2048
set_option synthInstance.maxHeartbeats 100000

variable {m k : ℕ} (d : Fin 2 → ℕ) (a : Fin m → ℕ) (e : Fin k → ℕ)

abbrev planePairRetainedForm (i : Fin m) : sectionGrade d a e (a i) :=
  quotientGradeMap (grade d a e) (sectionIdeal d a e) (a i) (f d a e i)

set_option maxHeartbeats 1200000 in
theorem planePairRetainedForm_eval (i : Fin m) :
    planePairTensorEvalAt d a e (a i) (planePairRetainedForm d a e i) =
      planeEvaluationBaseChange (F := F d a e) (planePairBaseEval d a e)
        (coefficientForms (F d a e) 3 a (retainedPlaneCoefficients d a e) i).val := by
  have hv : (planePairRetainedForm d a e i).val = Ideal.Quotient.mk (sectionIdeal d a e)
      (Ideal.Quotient.mk (fixedIdeal d a e) (retained d a e i).val) := rfl
  have hp : coordinateSection 3 (retained d a e i).val =
      (coefficientForms (F d a e) 3 a (retainedPlaneCoefficients d a e) i).val :=
    congrArg Subtype.val (congrFun (retainedPlaneForms_eq_coefficientForms d a e) i)
  change planePairTensorEval d a e (planePairRetainedForm d a e i).val = _
  rw [hv, planePairTensorEval_at_poly, hp]

theorem planePairBaseEval_range (v : ℕ) :
    ((planePairBaseEval d a e).toLinearMap.comp (Forms (PlanePairBase d a e) 3 v).subtype).range =
      planePairPiece d a e v :=
  planeCIChartEval_range (planePairBaseFixed d a e 0) (planePairBaseFixed d a e 1) v

def planePairFormProjection (v : ℕ) : Forms (PlanePairBase d a e) 3 v →ₗ[PlanePairBase d a e]
    planePairPiece d a e v :=
  ((planePairBaseEval d a e).toLinearMap.comp (Forms (PlanePairBase d a e) 3 v).subtype).codRestrict
    (planePairPiece d a e v) fun p => (planePairBaseEval_range d a e v) ▸ LinearMap.mem_range_self _ p

theorem planePairFormProjection_surjective (v : ℕ) :
    Function.Surjective (planePairFormProjection d a e v) := by
  intro z
  let Q := (planePairBaseEval d a e).toLinearMap.comp (Forms (PlanePairBase d a e) 3 v).subtype
  have h : z.val ∈ Q.range :=
    (congrArg (fun P => z.val ∈ P) (planePairBaseEval_range d a e v)).mpr z.property
  obtain ⟨p, hp⟩ := h
  exact ⟨p, Subtype.ext hp⟩

private theorem sum_tmul_eq_of_projection {H L V J : Type*} [Field H] [Field L] [Algebra H L]
    [AddCommGroup V] [Module H V] [Fintype J] (P : Submodule H V)
    (p : L ⊗[H] P) (x : J → L) (y : J → P)
    (hp : (P.subtype.baseChange L) p = ∑ j, x j • ((1 : L) ⊗ₜ[H] (y j).val)) :
    p = ∑ j, x j • ((1 : L) ⊗ₜ[H] y j) := by
  have h := Submodule.toBaseChange_injective (A := L) P
  apply h
  apply Subtype.ext
  change (P.subtype.baseChange L) p = (P.subtype.baseChange L) _
  rw [hp, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul]
  rfl

set_option maxHeartbeats 2000000 in
private theorem retained_tensor (hd : ∀ i, 0 < d i) (i : Fin m) :
    planePairGradeTensorEquiv d a e hd (a i) (planePairRetainedForm d a e i) =
      ∑ j : Sym (Fin 3) (a i), retainedPlaneCoefficients d a e ⟨i, j⟩ •
        ((1 : F d a e) ⊗ₜ[PlanePairBase d a e]
          planePairFormProjection d a e (a i) (formsBasis (PlanePairBase d a e) 3 (a i) j)) := by
  let K := PlanePairBase d a e
  let L := F d a e
  let P := planePairPiece d a e (a i)
  let E := Submodule.toBaseChange.toLinearEquiv L P
  let z := planePairRetainedForm d a e i
  let p := planePairGradeTensorEquiv d a e hd (a i) z
  let q (j : Sym (Fin 3) (a i)) :=
    planePairFormProjection d a e (a i) (formsBasis K 3 (a i) j)
  let u := fun j : Sym (Fin 3) (a i) => retainedPlaneCoefficients d a e ⟨i, j⟩
  have hz : (E p).val = (planePairPieceEquiv d a e hd (a i) z).val :=
    congrArg Subtype.val (E.apply_symm_apply (planePairPieceEquiv d a e hd (a i) z))
  have h₁ : (E p).val = planePairTensorEvalAt d a e (a i) z :=
    hz.trans (planePairPieceEquiv_apply d a e hd (a i) z)
  have h₂ : planeEvaluationBaseChange (F := L) (planePairBaseEval d a e)
       (coefficientForms L 3 a (retainedPlaneCoefficients d a e) i).val =
        ∑ j, u j • ((1 : L) ⊗ₜ[K] (q j).val) :=
    planeEvaluationBaseChange_apply_coefficientForms (planePairBaseEval d a e)
      (retainedPlaneCoefficients d a e) i
  exact sum_tmul_eq_of_projection (H := K) (L := L) P p u q
    (h₁.trans ((planePairRetainedForm_eval d a e i).trans h₂))

private theorem baseChange_repr_sum_tmul {H L V J ι : Type*} [Field H] [Field L] [Algebra H L]
    [AddCommGroup V] [Module H V] [Fintype J] (b : Basis ι H V)
    (u : J → L) (x : J → V) (r : ι) :
    (b.baseChange L).repr (∑ j, u j • ((1 : L) ⊗ₜ[H] x j)) r =
      ∑ j, algebraMap H L (b.repr (x j) r) * u j := by
  rw [map_sum, Finsupp.finsetSum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, Finsupp.smul_apply, Basis.baseChange_repr_tmul]
  rw [smul_eq_mul, Algebra.smul_def, mul_one, mul_comm]

set_option maxHeartbeats 4000000 in
private theorem retained_repr (hd : ∀ i, 0 < d i) (i : Fin m)
    (r : Fin (finrank (PlanePairBase d a e) (planePairPiece d a e (a i)))) :
    (planePairGradeBasis d a e hd (a i)).repr (planePairRetainedForm d a e i) r =
      ∑ j : Sym (Fin 3) (a i), algebraMap (PlanePairBase d a e) (F d a e)
        ((planePairPieceBasis d a e hd (a i)).repr
          (planePairFormProjection d a e (a i) (formsBasis (PlanePairBase d a e) 3 (a i) j)) r) *
        retainedPlaneCoefficients d a e ⟨i, j⟩ := by
  let R := ((planePairPieceBasis d a e hd (a i)).baseChange (F d a e)).repr
  let x := planePairRetainedForm d a e i
  let H := PlanePairBase d a e
  let L := F d a e
  let P := planePairPiece d a e (a i)
  let B := planePairPieceBasis d a e hd (a i)
  let u (j : Sym (Fin 3) (a i)) := retainedPlaneCoefficients d a e ⟨i, j⟩
  let q (j : Sym (Fin 3) (a i)) := planePairFormProjection d a e (a i) (formsBasis H 3 (a i) j)
  have h₁ : (planePairGradeBasis d a e hd (a i)).repr x r =
      R (planePairGradeTensorEquiv d a e hd (a i) x) r :=
    planePairGradeBasis_repr d a e hd (a i) x r
  have h₂ : R (planePairGradeTensorEquiv d a e hd (a i) x) r =
      R (∑ j, u j • ((1 : L) ⊗ₜ[H] q j)) r :=
    congrArg (fun y : L ⊗[H] P => R y r) (retained_tensor d a e hd i)
  have h₃ := baseChange_repr_sum_tmul (H := H) (L := L) (V := P)
    (J := Sym (Fin 3) (a i)) (ι := Fin (finrank H P)) B u q r
  exact h₁.trans (h₂.trans h₃)

set_option maxHeartbeats 1000000 in
private theorem independent_projection
    {H L I : Type*} [Field H] [Field L] [Algebra H L] [Fintype I]
    {U V : I → Type*} [∀ i, AddCommGroup (U i)] [∀ i, Module H (U i)]
    [∀ i, AddCommGroup (V i)] [∀ i, Module H (V i)]
    {σ τ : I → Type*} [∀ i, Fintype (σ i)] [∀ i, Fintype (τ i)]
    (b : ∀ i, Basis (σ i) H (U i)) (B : ∀ i, Basis (τ i) H (V i))
    (q : ∀ i, U i →ₗ[H] V i) (hq : ∀ i, Function.Surjective (q i))
    (x : (Σ i, σ i) → L) (hx : AlgebraicIndependent H x) :
    AlgebraicIndependent H (fun r : Σ i, τ i =>
      ∑ j : σ r.1, algebraMap H L ((B r.1).repr (q r.1 (b r.1 j)) r.2) * x ⟨r.1, j⟩) := by
  classical
  let src := Pi.basis b
  let dst := Pi.basis B
  let Q : (∀ i, U i) →ₗ[H] (∀ i, V i) :=
    LinearMap.pi (fun i => (q i).comp (LinearMap.proj i))
  let M := LinearMap.toMatrix src dst Q
  have hQ : Function.Surjective Q := by
    intro z
    choose y hy using fun i => hq i (z i)
    exact ⟨y, funext hy⟩
  have hM : Function.Surjective M.mulVecLin := by
    intro y
    obtain ⟨x, hx⟩ := hQ (dst.equivFun.symm y)
    refine ⟨src.repr x, ?_⟩
    change M *ᵥ src.repr x = y
    rw [show M = _ from rfl, LinearMap.toMatrix_mulVec_repr]
    change dst.equivFun (Q x) = y
    rw [hx, LinearEquiv.apply_symm_apply]
  have hOut :
      M.map (algebraMap H L) *ᵥ x = fun r : Σ i, τ i =>
        ∑ j : σ r.1, algebraMap H L ((B r.1).repr (q r.1 (b r.1 j)) r.2) * x ⟨r.1, j⟩ := by
    funext r
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_sigma, Matrix.map_apply]
    rw [Finset.sum_eq_single r.1]
    · apply Finset.sum_congr rfl
      intro j _
      simp only [M, LinearMap.toMatrix_apply, dst, Pi.basis_repr, Q, LinearMap.pi_apply,
        LinearMap.comp_apply, LinearMap.proj_apply, src, Pi.basis_apply, Pi.single_eq_same]
    · intro i _ hi
      apply Finset.sum_eq_zero
      intro j _
      simp only [M, LinearMap.toMatrix_apply, dst, Pi.basis_repr, Q, LinearMap.pi_apply,
        LinearMap.comp_apply, LinearMap.proj_apply, src, Pi.basis_apply,
        Pi.single_eq_of_ne hi.symm, map_zero, Finsupp.zero_apply, zero_mul]
    · simp
  rw [← hOut]
  exact algebraicIndependent_mulVec_of_surjective M hM x hx

set_option maxHeartbeats 3000000 in
/-- All retained forms have jointly independent coordinates in the
descended graded multiplication bases. -/
theorem planePairRetainedCoordinates_independent (hd : ∀ i, 0 < d i) :
    AlgebraicIndependent (PlanePairBase d a e)
      (retainedGradedCoefficients (planePairMultiplicationCoordinates d a e hd) a
        (planePairRetainedForm d a e)) := by
  let K := PlanePairBase d a e
  let L := F d a e
  let b := fun i : Fin m => formsBasis K 3 (a i)
  let B := fun i : Fin m => planePairPieceBasis d a e hd (a i)
  let q := fun i : Fin m => planePairFormProjection d a e (a i)
  let u := retainedPlaneCoefficients d a e
  have h := independent_projection (H := K) (L := L) (I := Fin m)
    (U := fun i => Forms K 3 (a i)) (V := fun i => planePairPiece d a e (a i))
    (σ := fun i => Sym (Fin 3) (a i))
    (τ := fun i => Fin (finrank K (planePairPiece d a e (a i)))) b B q
    (fun i => planePairFormProjection_surjective d a e (a i)) u
    (retainedPlaneCoefficients_independent d a e)
  let C := planePairMultiplicationCoordinates d a e hd
  have he : retainedGradedCoefficients C a (planePairRetainedForm d a e) =
      fun r : Σ i : Fin m, Fin (C.dim (a i)) =>
        ∑ j : Sym (Fin 3) (a r.1),
          algebraMap K L ((B r.1).repr (q r.1 (b r.1 j)) r.2) * u ⟨r.1, j⟩ := by
    funext r
    exact retained_repr d a e hd r.1 r.2
  change AlgebraicIndependent K (retainedGradedCoefficients C a (planePairRetainedForm d a e))
  rw [he]
  exact h

end FrobergFourMixed.PlaneInductionTuple

module

public import FrobergFour.Mixed.CurveIncidenceGraded
public import FrobergFour.Mixed.CurveProjectionGenericity
public import FrobergFour.Mixed.PlanePairBaseResidue
public import FrobergFour.Mixed.PlanePairTensorEvaluation

/-! The multiplication tables in the actual generic plane quotient
descend to the coefficient field of the fixed pair. -/

@[expose] public section

noncomputable section

namespace FrobergFourMixed.PlaneInductionTuple

open FrobergFourMixed FrobergFour.Mixed Module MvPolynomial
open scoped TensorProduct

attribute [local instance] homogeneousAwayAlgebra
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 2048

variable {m k : ℕ} (d : Fin 2 → ℕ) (a : Fin m → ℕ) (e : Fin k → ℕ)

abbrev planePairPiece (v : ℕ) := planePairBasePiece d a e (v : ℤ)

theorem planePairPiece_finite (hd : ∀ i, 0 < d i) (v : ℕ) :
    FiniteDimensional (PlanePairBase d a e) (planePairPiece d a e v) := by
  let _ := planePairBaseChart_finite d a e hd
  infer_instance

/-- The smaller-field basis of one dehomogenized graded piece. -/
def planePairPieceBasis (hd : ∀ i, 0 < d i) (v : ℕ) :
    Basis (Fin (finrank (PlanePairBase d a e) (planePairPiece d a e v)))
      (PlanePairBase d a e) (planePairPiece d a e v) :=
  letI := planePairPiece_finite d a e hd v
  letI := Module.Free.of_divisionRing (PlanePairBase d a e) (planePairPiece d a e v)
  Module.finBasis _ _

def planePairPieceEquiv (hd : ∀ i, 0 < d i) (v : ℕ) :
    sectionGrade d a e v ≃ₗ[F d a e] (planePairPiece d a e v).baseChange (F d a e) :=
  (LinearEquiv.ofInjective _ (planePairTensorEvalAt_injective d a e hd v)).trans
    (LinearEquiv.ofEq _ _ (planePairTensorEvalAt_range d a e v))

theorem planePairPieceEquiv_apply (hd : ∀ i, 0 < d i) (v : ℕ) (x : sectionGrade d a e v) :
    (planePairPieceEquiv d a e hd v x).val = planePairTensorEvalAt d a e v x := rfl

instance planePairBase_flat : Module.Flat (PlanePairBase d a e) (F d a e) :=
  letI := Module.Free.of_divisionRing (PlanePairBase d a e) (F d a e)
  Module.Flat.of_free

def planePairGradeTensorEquiv (hd : ∀ i, 0 < d i) (v : ℕ) :
    sectionGrade d a e v ≃ₗ[F d a e] F d a e ⊗[PlanePairBase d a e] planePairPiece d a e v :=
  (planePairPieceEquiv d a e hd v).trans (Submodule.toBaseChange.toLinearEquiv
    (F d a e) (planePairPiece d a e v)).symm

def planePairGradeBasis (hd : ∀ i, 0 < d i) (v : ℕ) :
    Basis (Fin (finrank (PlanePairBase d a e) (planePairPiece d a e v)))
      (F d a e) (sectionGrade d a e v) :=
  ((planePairPieceBasis d a e hd v).baseChange (F d a e)).map
    (planePairGradeTensorEquiv d a e hd v).symm

theorem planePairGradeBasis_repr (hd : ∀ i, 0 < d i) (v : ℕ)
    (x : sectionGrade d a e v) (j : Fin (finrank (PlanePairBase d a e) (planePairPiece d a e v))) :
    (planePairGradeBasis d a e hd v).repr x j =
      ((planePairPieceBasis d a e hd v).baseChange (F d a e)).repr
        (planePairGradeTensorEquiv d a e hd v x) j := rfl

private theorem planePairPieceEquiv_symm_tmul (hd : ∀ i, 0 < d i) (v : ℕ)
    (x : planePairPiece d a e v) :
    planePairTensorEvalAt d a e v ((planePairGradeTensorEquiv d a e hd v).symm
      ((1 : F d a e) ⊗ₜ[PlanePairBase d a e] x)) =
      (1 : F d a e) ⊗ₜ[PlanePairBase d a e] x.val := by
  let Q := planePairPieceEquiv d a e hd v
  let E := Submodule.toBaseChange.toLinearEquiv (F d a e) (planePairPiece d a e v)
  let z := (1 : F d a e) ⊗ₜ[PlanePairBase d a e] x
  have h := congrArg Subtype.val (Q.apply_symm_apply (E z))
  exact h.trans (Submodule.coe_toBaseChange_tmul (A := F d a e)
    (p := planePairPiece d a e v) 1 x)

theorem planePairGradeBasis_eval (hd : ∀ i, 0 < d i) (v : ℕ)
    (j : Fin (finrank (PlanePairBase d a e) (planePairPiece d a e v))) :
    planePairTensorEvalAt d a e v (planePairGradeBasis d a e hd v j) =
      (1 : F d a e) ⊗ₜ[PlanePairBase d a e] (planePairPieceBasis d a e hd v j).val := by
  have h : planePairGradeBasis d a e hd v j =
      (planePairGradeTensorEquiv d a e hd v).symm
        ((planePairPieceBasis d a e hd v).baseChange (F d a e) j) :=
    Basis.map_apply _ _ _
  rw [h, Basis.baseChange_apply]
  exact planePairPieceEquiv_symm_tmul d a e hd v (planePairPieceBasis d a e hd v j)

theorem planePairPiece_mul {i j t : ℕ} (h : i+j=t)
    (x : planePairPiece d a e i) (y : planePairPiece d a e j) :
    x.val * y.val ∈ planePairPiece d a e t := by
  subst t
  rw [planePairPiece, Nat.cast_add]
  exact dehomogeneousPiece_mul _ (planeCISection_mem _ _) x.property y.property

def planePairPieceProduct {i j t : ℕ} (h : i+j=t)
    (x : planePairPiece d a e i) (y : planePairPiece d a e j) : planePairPiece d a e t :=
  ⟨x.val * y.val, planePairPiece_mul d a e h x y⟩

private theorem eval_product (hd : ∀ i, 0 < d i) {i j t : ℕ} (h : i+j=t)
    (x : sectionGrade d a e i) (y : sectionGrade d a e j)
    (x₀ : planePairPiece d a e i) (y₀ : planePairPiece d a e j)
    (hx : planePairTensorEvalAt d a e i x =
      (1 : F d a e) ⊗ₜ[PlanePairBase d a e] x₀.val)
    (hy : planePairTensorEvalAt d a e j y =
      (1 : F d a e) ⊗ₜ[PlanePairBase d a e] y₀.val) :
    planePairGradeTensorEquiv d a e hd t (gradedBilinearProduct (sectionGrade d a e) h x y) =
      (1 : F d a e) ⊗ₜ[PlanePairBase d a e] (planePairPieceProduct d a e h x₀ y₀) := by
  let P := planePairPieceProduct d a e h x₀ y₀
  let E := planePairGradeTensorEquiv d a e hd t
  let b := gradedBilinearProduct (sectionGrade d a e) h x y
  let z := (1 : F d a e) ⊗ₜ[PlanePairBase d a e] P
  have hb : planePairTensorEvalAt d a e t b =
      planePairTensorEvalAt d a e i x * planePairTensorEvalAt d a e j y :=
    map_mul (planePairTensorEval d a e) x.val y.val
  have hP : planePairTensorEvalAt d a e i x * planePairTensorEvalAt d a e j y =
      (1 : F d a e) ⊗ₜ[PlanePairBase d a e] P.val := by
    rw [hx, hy, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
    rfl
  have hEq := (planePairTensorEvalAt_injective d a e hd t)
    (hb.trans (hP.trans (planePairPieceEquiv_symm_tmul d a e hd t P).symm))
  exact (congrArg E hEq).trans (E.apply_symm_apply z)

/-- Its basis multiplication constants lie in the field of the fixed pair. -/
def planePairMultiplicationCoordinates (hd : ∀ i, 0 < d i) :
    GradedMultiplicationCoordinates (sectionGrade d a e) (PlanePairBase d a e) where
  dim v := finrank (PlanePairBase d a e) (planePairPiece d a e v)
  basis := planePairGradeBasis d a e hd
  table i t hi u v w := (planePairPieceBasis d a e hd t).repr
    (planePairPieceProduct d a e (Nat.add_sub_of_le hi)
      (planePairPieceBasis d a e hd i u) (planePairPieceBasis d a e hd (t-i) v)) w
  table_map i t hi := by
    ext u v w
    let b := planePairPieceBasis d a e hd
    let B := planePairGradeBasis d a e hd
    let h := Nat.add_sub_of_le hi
    let x := gradedBilinearProduct (sectionGrade d a e) h (B i u) (B (t-i) v)
    let y := planePairPieceProduct d a e h (b i u) (b (t-i) v)
    let rep := fun q => ((b t).baseChange (F d a e)).repr q w
    change algebraMap (PlanePairBase d a e) (F d a e) ((b t).repr y w) = (B t).repr x w
    have he : planePairGradeTensorEquiv d a e hd t x = (1 : F d a e) ⊗ₜ[PlanePairBase d a e] y :=
      eval_product d a e hd h (B i u) (B (t-i) v) (b i u) (b (t-i) v)
      (planePairGradeBasis_eval d a e hd i u) (planePairGradeBasis_eval d a e hd (t-i) v)
    symm
    calc
      (B t).repr x w = rep (planePairGradeTensorEquiv d a e hd t x) :=
        planePairGradeBasis_repr d a e hd t x w
      _ = rep ((1 : F d a e) ⊗ₜ[PlanePairBase d a e] y) := congrArg rep he
      _ = (b t).repr y w • (1 : F d a e) := Basis.baseChange_repr_tmul (F d a e) (b t) 1 y w
      _ = _ := Algebra.smul_def _ _ |>.trans (mul_one _)

end FrobergFourMixed.PlaneInductionTuple

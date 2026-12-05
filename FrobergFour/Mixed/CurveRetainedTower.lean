module

public import FrobergFour.Mixed.CurveMultiplicationCoordinates
public import FrobergFour.Mixed.CurveRetainedApolar

/-! Scalar extension of curve coordinates through the intermediate field
where the retained equations and the deformation space are defined. -/

@[expose] public section

noncomputable section

namespace FrobergFour.Mixed

open FrobergFourMixed (Forms)
open Module Matrix

attribute [local instance] MvPolynomial.gradedAlgebra principalQuotientGradedAlgebra

section Congruence

variable {E : Type*} [Field E] {n a : ℕ}

/-- Identify degree pieces of principal quotients with equal equations. -/
def principalGradeCongr {f g : Forms E n a} (h : f = g) (v : ℕ) :
    principalGrade f v ≃ₗ[E] principalGrade g v := by
  subst g
  exact LinearEquiv.refl _ _

@[simp] theorem principalGradeCongr_quotientGradeMap {f g : Forms E n a} (h : f = g) (v : ℕ)
    (p : Forms E n v) :
    principalGradeCongr h v (quotientGradeMap (Forms E n) (Ideal.span {f.val}) v p) =
      quotientGradeMap (Forms E n) (Ideal.span {g.val}) v p := by
  subst g
  rfl

theorem principalGradeCongr_mem_apolarIdeal {f g : Forms E n a} (h : f = g) {d t : ℕ}
    {w : Type*} (bw : Basis w E (principalGrade f t)) (point : w → E)
    (x : principalGrade f d) :
    (principalGradeCongr h d x).val ∈ apolarIdeal
      (extendGradedFunctional (principalGrade g) ((bw.map (principalGradeCongr h t)).constr E point)) ↔
      x.val ∈ apolarIdeal (extendGradedFunctional (principalGrade f) (bw.constr E point)) := by
  subst g
  have hb : bw.map (principalGradeCongr rfl t) = bw := by ext i; rfl
  rw [hb]
  rfl

end Congruence

section ScalarTower

variable {H K E : Type*} [Field H] [Field K] [Field E] [Algebra H K] [Algebra K E]
    [Algebra H E] [IsScalarTower H K E] {n a : ℕ}

/-- A curve degree piece extended through `K` is canonically the same piece
as the direct extension of the fixed plane equation to `E`. -/
def principalGradeTowerEquiv (f : Forms H n a) (v : ℕ) :
    principalGrade (homogeneousCoefficientMap E n a (homogeneousCoefficientMap K n a f)) v ≃ₗ[E]
      principalGrade (homogeneousCoefficientMap E n a f) v :=
  principalGradeCongr (homogeneousCoefficientMap_tower f) v

/-- Extend a degree vector from the intermediate field to the curve over `E`. -/
def principalGradeMapTower (f : Forms H n a) (v : ℕ) :
    principalGrade (homogeneousCoefficientMap K n a f) v →ₗ[K]
      principalGrade (homogeneousCoefficientMap E n a f) v :=
  ((principalGradeTowerEquiv (K := K) (E := E) f v).toLinearMap.restrictScalars K).comp
    (principalGradeMap E (homogeneousCoefficientMap K n a f) v)

@[simp] theorem principalGradeMapTower_principalGradeMap (f : Forms H n a) (v : ℕ)
    (x : principalGrade f v) :
    principalGradeMapTower (E := E) f v (principalGradeMap K f v x) = principalGradeMap E f v x := by
  obtain ⟨p, rfl⟩ := quotientGradeMap_surjective (Forms H n) (Ideal.span {f.val}) v x
  simp only [principalGradeMapTower, LinearMap.comp_apply, LinearMap.restrictScalars_apply,
    LinearEquiv.coe_coe, principalGradeMap_quotientGradeMap, principalGradeTowerEquiv,
    principalGradeCongr_quotientGradeMap, homogeneousCoefficientMap_tower]

/-- The two lifts of a fixed-field basis agree in the canonical curve piece. -/
theorem principalGradeBasis_tower {i : Type*} (f : Forms H n a) {v : ℕ}
    (b : Basis i H (principalGrade f v)) :
    (principalGradeBasis E (homogeneousCoefficientMap K n a f) (principalGradeBasis K f b)).map
      (principalGradeTowerEquiv f v) = principalGradeBasis E f b := by
  apply Basis.eq_of_apply_eq
  intro j
  simp only [Basis.map_apply, principalGradeBasis_apply]
  change principalGradeMapTower (E := E) f v (principalGradeMap K f v (b j)) =
    principalGradeMap E f v (b j)
  exact principalGradeMapTower_principalGradeMap f v (b j)

/-- Coordinates of a lifted retained vector come from the intermediate field. -/
theorem principalGradeBasis_tower_repr_map {i : Type*} (f : Forms H n a) {v : ℕ}
    (b : Basis i H (principalGrade f v)) (x : principalGrade (homogeneousCoefficientMap K n a f) v)
    (j : i) :
    (principalGradeBasis E f b).repr (principalGradeMapTower f v x) j =
      algebraMap K E ((principalGradeBasis K f b).repr x j) := by
  rw [← principalGradeBasis_tower (K := K) (E := E) f b]
  let e := principalGradeTowerEquiv (K := K) (E := E) f v
  change (principalGradeBasis E _ (principalGradeBasis K f b)).repr
    (e.symm (e (principalGradeMap E _ v x))) j = _
  rw [LinearEquiv.symm_apply_apply]
  exact principalGradeBasis_repr_map E _ _ _ _

/-- Retained coefficients over `E` are the coefficientwise image of the
retained coefficients in the degree bases over `K`. -/
theorem retainedGradedCoefficients_tower (f : Forms H n a) {m : ℕ}
    (d : Fin m → ℕ) (g : ∀ i, principalGrade (homogeneousCoefficientMap K n a f) (d i)) :
    retainedGradedCoefficients (principalGradedMultiplicationCoordinates E f) d
      (fun i => principalGradeMapTower f (d i) (g i)) =
      algebraMap K E ∘ retainedGradedCoefficients (principalGradedMultiplicationCoordinates K f) d g := by
  funext s
  rcases s with ⟨i, j⟩
  let b := Module.finBasis H (principalGrade f (d i))
  change (principalGradeBasis E f b).equivFun (principalGradeMapTower f (d i) (g i)) j =
    algebraMap K E ((principalGradeBasis K f b).equivFun (g i) j)
  rw [Basis.equivFun_apply, Basis.equivFun_apply]
  exact principalGradeBasis_tower_repr_map f b (g i) j

/-- Lifting the retained coefficients preserves their independence over the
fixed plane field and records their membership in the intermediate field. -/
theorem retainedGradedCoefficients_tower_independent (f : Forms H n a) {m : ℕ}
    (d : Fin m → ℕ) (g : ∀ i, principalGrade (homogeneousCoefficientMap K n a f) (d i))
    (hg : AlgebraicIndependent H
      (retainedGradedCoefficients (principalGradedMultiplicationCoordinates K f) d g)) :
    let u := retainedGradedCoefficients (principalGradedMultiplicationCoordinates E f) d
      (fun i => principalGradeMapTower f (d i) (g i))
    AlgebraicIndependent H u ∧ Set.range u ⊆ (IsScalarTower.toAlgHom H K E).fieldRange := by
  dsimp only
  rw [retainedGradedCoefficients_tower]
  let e := IsScalarTower.toAlgHom H K E
  refine ⟨hg.map' (f := e) e.injective, ?_⟩
  rintro _ ⟨i, rfl⟩
  exact AlgHom.mem_fieldRange.mpr ⟨_, rfl⟩

/-- The original retained multiplication equations imply apolar membership
in the direct fixed-field coordinates over the direction-point field. -/
theorem principalGradeBasis_tower_family_mem_apolarIdeal
    {I r w : Type*} [Fintype I] [Fintype r] [Fintype w] [DecidableEq r] (f : Forms H n a)
    {d c : I → ℕ} {t : ℕ}
    (g : ∀ i, principalGrade (homogeneousCoefficientMap K n a f) (d i))
    (hprod : ∀ i, d i + c i = t)
    (bs : Basis r K (gradedFamilyMultiplication (principalGrade (homogeneousCoefficientMap K n a f))
      g hprod).range)
    (bw : Basis w H (principalGrade f t)) (point : w → E)
    (hp : (LinearMap.toMatrix bs (principalGradeBasis K f bw)
      (gradedFamilyMultiplication (principalGrade (homogeneousCoefficientMap K n a f)) g hprod).range.subtype)ᵀ.map
      (algebraMap K E) *ᵥ point = 0) :
    ∀ i, (principalGradeMapTower f (d i) (g i)).val ∈ apolarIdeal
      (extendGradedFunctional (principalGrade (homogeneousCoefficientMap E n a f))
        ((principalGradeBasis E f bw).constr E point)) := by
  intro i
  have h := principalGradeBasis_family_mem_apolarIdeal (homogeneousCoefficientMap K n a f)
    g hprod bs (principalGradeBasis K f bw) point hp i
  have h' := (principalGradeCongr_mem_apolarIdeal (homogeneousCoefficientMap_tower f)
    (principalGradeBasis E (homogeneousCoefficientMap K n a f) (principalGradeBasis K f bw))
    point (principalGradeMap E (homogeneousCoefficientMap K n a f) (d i) (g i))).2 h
  rw [← principalGradeBasis_tower (K := K) (E := E) f bw]
  exact h'

end ScalarTower

end FrobergFour.Mixed

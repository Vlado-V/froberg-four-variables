module

public import FrobergFour.Mixed.CurveIncidenceBounds
public import FrobergFour.Mixed.CurveCoprimeHilbert
public import FrobergFour.Mixed.ApolarGCD
public import Mathlib.LinearAlgebra.Dual.Basis

/-! The coordinate equations of curve incidence agree with graded
multiplication and apolar contraction in any chosen bases. -/

@[expose] public section

noncomputable section

namespace FrobergFour.Mixed

open Matrix Module

section Bases

variable {F U V W : Type*} [Field F] [AddCommGroup U] [AddCommGroup V] [AddCommGroup W]
  [Module F U] [Module F V] [Module F W]
variable {iU iV iW : Type*} [Fintype iU] [Fintype iV] [Fintype iW]

/-- Record multiplication by each source basis vector as a matrix. -/
def basisMultiplicationTable (B : U →ₗ[F] V →ₗ[F] W)
    (bu : Basis iU F U) (bv : Basis iV F V) (bw : Basis iW F W) :
    iU → Matrix iV iW F :=
  fun i j k => bw.repr (B (bu i) (bv j)) k

theorem witnessConstraintMatrix_basis [DecidableEq iV] (B : U →ₗ[F] V →ₗ[F] W)
    (bu : Basis iU F U) (bv : Basis iV F V) (bw : Basis iW F W) (u : U) :
    witnessConstraintMatrix (basisMultiplicationTable B bu bv bw) (bu.equivFun u) =
      (LinearMap.toMatrix bv bw (B u))ᵀ := by
  classical
  have hu : ∑ i, bu.equivFun u i • B (bu i) = B u := by
    simpa only [map_sum, map_smul] using congrArg B (bu.sum_equivFun u)
  ext i j
  have h := congrArg (fun g : V →ₗ[F] W => LinearMap.toMatrix bv bw g j i) hu
  simpa only [witnessConstraintMatrix, basisMultiplicationTable, Matrix.transpose_apply,
    map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, Finset.sum_apply',
    Finsupp.smul_apply, smul_eq_mul, LinearMap.toMatrix_apply] using h

theorem witnessConstraintMatrix_basis_mulVec (B : U →ₗ[F] V →ₗ[F] W)
    (bu : Basis iU F U) (bv : Basis iV F V) (bw : Basis iW F W)
    (u : U) (φ : Module.Dual F W) :
    witnessConstraintMatrix (basisMultiplicationTable B bu bv bw) (bu.equivFun u)
      *ᵥ (fun j => φ (bw j)) = fun i => φ (B u (bv i)) := by
  classical
  rw [witnessConstraintMatrix_basis]
  ext i
  have h := congrArg φ (bw.sum_repr (B u (bv i)))
  simpa only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, LinearMap.toMatrix_apply,
    map_sum, map_smul, smul_eq_mul] using h

theorem witnessConstraintMatrix_basis_mulVec_eq_zero_iff (B : U →ₗ[F] V →ₗ[F] W)
    (bu : Basis iU F U) (bv : Basis iV F V) (bw : Basis iW F W)
    (u : U) (φ : Module.Dual F W) :
    witnessConstraintMatrix (basisMultiplicationTable B bu bv bw) (bu.equivFun u)
      *ᵥ (fun j => φ (bw j)) = 0 ↔ ∀ v, φ (B u v) = 0 := by
  rw [witnessConstraintMatrix_basis_mulVec]
  constructor
  · intro h v
    rw [← bv.sum_equivFun v, map_sum, map_sum]
    apply Finset.sum_eq_zero
    intro i _
    simp only [map_smul, show φ (B u (bv i)) = 0 from congrFun h i, smul_zero]
  · intro h
    exact funext fun i => h (bv i)

/-- Postcompose a multiplication map by a functional to obtain its
contraction in the first argument. -/
def multiplicationContraction (B : U →ₗ[F] V →ₗ[F] W) (φ : Module.Dual F W) :
    U →ₗ[F] Module.Dual F V :=
  (LinearMap.llcomp F V W F φ).comp B

theorem parameterConstraintMatrix_basis_rank (B : U →ₗ[F] V →ₗ[F] W)
    (bu : Basis iU F U) (bv : Basis iV F V) (bw : Basis iW F W)
    (φ : Module.Dual F W) :
    (parameterConstraintMatrix (basisMultiplicationTable B bu bv bw)
      (fun j => φ (bw j))).rank = finrank F (multiplicationContraction B φ).range := by
  classical
  let T := multiplicationContraction B φ
  have hm : parameterConstraintMatrix (basisMultiplicationTable B bu bv bw)
      (fun j => φ (bw j)) = LinearMap.toMatrix bu bv.dualBasis T := by
    ext i j
    have h := congrArg φ (bw.sum_repr (B (bu j) (bv i)))
    simpa only [parameterConstraintMatrix, basisMultiplicationTable,
      LinearMap.toMatrix_apply, Basis.dualBasis_repr, T, multiplicationContraction,
      LinearMap.comp_apply, LinearMap.llcomp_apply, map_sum, map_smul, smul_eq_mul] using h
  rw [hm, Matrix.rank_eq_finrank_range_toLin _ bv.dualBasis bu, Matrix.toLin_toMatrix]

/-- The nullity of two stacks of multiplication equations is the dimension
of the corresponding common-annihilator subspace in the target dual. -/
theorem witnessPairConstraint_nullity_eq
    {U' V' iU' iV' : Type*} [AddCommGroup U'] [AddCommGroup V'] [Module F U'] [Module F V']
    [Fintype iU'] [Fintype iV']
    (B : U →ₗ[F] V →ₗ[F] W) (B' : U' →ₗ[F] V' →ₗ[F] W)
    (bu : Basis iU F U) (bv : Basis iV F V) (bw : Basis iW F W)
    (bu' : Basis iU' F U') (bv' : Basis iV' F V') (u : U) (u' : U')
    (P : Submodule F (Module.Dual F W))
    (hP : ∀ φ, φ ∈ P ↔ (∀ v, φ (B u v) = 0) ∧ (∀ v, φ (B' u' v) = 0)) :
    Fintype.card iW - (Matrix.fromRows
      (witnessConstraintMatrix (basisMultiplicationTable B bu bv bw) (bu.equivFun u))
      (witnessConstraintMatrix (basisMultiplicationTable B' bu' bv' bw) (bu'.equivFun u'))).rank =
      finrank F P := by
  classical
  let M := Matrix.fromRows
    (witnessConstraintMatrix (basisMultiplicationTable B bu bv bw) (bu.equivFun u))
    (witnessConstraintMatrix (basisMultiplicationTable B' bu' bv' bw) (bu'.equivFun u'))
  let e := bw.dualBasis.equivFun
  let f := M.mulVecLin.comp e.toLinearMap
  have hcoords (φ : Module.Dual F W) : e φ = fun k => φ (bw k) := by
    funext i
    change bw.dualBasis.equivFun φ i = _
    rw [Basis.equivFun_apply, Basis.dualBasis_repr]
  have hker : f.ker = P := by
    ext φ
    rw [LinearMap.mem_ker]
    change M *ᵥ e φ = 0 ↔ _
    dsimp only [M]
    rw [hcoords, fromRows_mulVec_eq_zero_iff, hP,
      witnessConstraintMatrix_basis_mulVec_eq_zero_iff,
      witnessConstraintMatrix_basis_mulVec_eq_zero_iff]
  have hrange : f.range = M.mulVecLin.range := by
    rw [LinearMap.range_comp, LinearEquiv.range, Submodule.map_top]
  have : FiniteDimensional F (Module.Dual F W) := Module.Finite.of_basis bw.dualBasis
  have h := f.finrank_range_add_finrank_ker
  rw [hker, hrange, e.finrank_eq, Module.finrank_fintype_fun_eq_card] at h
  change M.rank + finrank F P = Fintype.card iW at h
  change Fintype.card iW - M.rank = finrank F P
  omega

end Bases

section Grading

variable {F A : Type*} [Field F] [CommRing A] [Algebra F A]
  (grade : ℕ → Submodule F A) [GradedAlgebra grade]

/-- Multiplication between specified homogeneous pieces. -/
def gradedBilinearProduct {i j t : ℕ} (h : i + j = t) :
    grade i →ₗ[F] grade j →ₗ[F] grade t :=
  LinearMap.mk₂ F
    (fun u v => ⟨u.val * v.val, h ▸ SetLike.GradedMul.mul_mem u.property v.property⟩)
    (by intro u u' v; apply Subtype.ext; exact add_mul _ _ _)
    (by intro c u v; apply Subtype.ext; exact smul_mul_assoc _ _ _)
    (by intro u v v'; apply Subtype.ext; exact mul_add _ _ _)
    (by intro c u v; apply Subtype.ext; exact mul_smul_comm _ _ _)

theorem gradedBilinearProduct_eq_principal {i t : ℕ} (hi : i ≤ t) (u : grade i) :
    gradedBilinearProduct grade (Nat.add_sub_of_le hi) u =
      gradedPrincipalMultiplication grade u hi := by
  ext v
  rfl

theorem gradedBilinearProduct_contraction_eq_apolar {i t : ℕ}
    (hi : i ≤ t) (φ : Module.Dual F (grade t)) :
    multiplicationContraction (gradedBilinearProduct grade (Nat.add_sub_of_le hi)) φ =
      apolarContraction (extendGradedFunctional grade φ) (grade i) (grade (t - i)) := by
  ext u v
  exact (extendGradedFunctional_apply_coe grade φ
    (gradedBilinearProduct grade (Nat.add_sub_of_le hi) u v)).symm

/-- Chosen bases in a graded scalar extension and the multiplication
tables over the base field that they induce. -/
structure GradedMultiplicationCoordinates (H : Type*) [Field H] [Algebra H F] where
  dim : ℕ → ℕ
  basis (i : ℕ) : Basis (Fin (dim i)) F (grade i)
  table (i t : ℕ) (hi : i ≤ t) : Fin (dim i) → Matrix (Fin (dim (t - i))) (Fin (dim t)) H
  table_map (i t : ℕ) (hi : i ≤ t) :
    (fun j => (table i t hi j).map (algebraMap H F)) =
      basisMultiplicationTable (gradedBilinearProduct grade (Nat.add_sub_of_le hi))
        (basis i) (basis (t - i)) (basis t)

variable {grade}
variable {H : Type*} [Field H] [Algebra H F]
variable (C : GradedMultiplicationCoordinates grade H)

theorem gradedWitnessConstraint_mulVec_eq_zero_iff {i t : ℕ}
    (hi : i ≤ t) (u : grade i) (φ : Module.Dual F (grade t)) :
    witnessConstraintMatrix (fun j => (C.table i t hi j).map (algebraMap H F))
      ((C.basis i).equivFun u) *ᵥ (fun j => φ (C.basis t j)) = 0 ↔
      u.val ∈ apolarIdeal (extendGradedFunctional grade φ) := by
  rw [C.table_map, witnessConstraintMatrix_basis_mulVec_eq_zero_iff,
    mem_gradedApolarIdeal_iff grade φ u.property hi]
  simp only [← extendGradedFunctional_apply_coe grade φ
    (gradedBilinearProduct grade (Nat.add_sub_of_le hi) u _)]
  rfl

theorem gradedPointConstraint_rank {i t : ℕ}
    (hi : i ≤ t) (φ : Module.Dual F (grade t)) :
    (pointConstraintMatrix (C.table i t hi) (fun j => φ (C.basis t j))).rank =
      finrank F (apolarContraction (extendGradedFunctional grade φ) (grade i) (grade (t - i))).range := by
  rw [← FrobergFourMixed.matrix_rank_map_fieldHom (algebraMap (IntermediateField.adjoin H
    (Set.range (fun j => φ (C.basis t j)))) F), pointConstraintMatrix_map, C.table_map,
    parameterConstraintMatrix_basis_rank, gradedBilinearProduct_contraction_eq_apolar grade hi φ]

theorem exists_normalized_dual_coordinates {t : ℕ} (φ : Module.Dual F (grade t))
    (hφ : φ ≠ 0) :
    ∃ s : F, s ≠ 0 ∧ ∃ i, (s • φ) (C.basis t i) = 1 := by
  classical
  have h : ∃ i, φ (C.basis t i) ≠ 0 := by
    by_contra! h
    apply hφ
    exact (C.basis t).ext fun i => h i
  obtain ⟨i, hi⟩ := h
  refine ⟨(φ (C.basis t i))⁻¹, inv_ne_zero hi, i, ?_⟩
  exact inv_mul_cancel₀ hi

theorem apolarIdeal_scaled_graded {t : ℕ} (φ : Module.Dual F (grade t)) {s : F} (hs : s ≠ 0) :
    apolarIdeal (extendGradedFunctional grade (s • φ)) =
      apolarIdeal (extendGradedFunctional grade φ) := by
  ext x
  simp only [mem_apolarIdeal_iff]
  have hscale : extendGradedFunctional grade (s • φ) = s • extendGradedFunctional grade φ := by
    ext y
    rfl
  simp only [hscale, LinearMap.smul_apply, smul_eq_mul, mul_eq_zero, hs, false_or]

end Grading

section GradedPair

variable {F A : Type*} [Field F] [CommRing A] [Algebra F A]
  (grade : ℕ → Submodule F A) [GradedAlgebra grade]

/-- The degree-piece map of the successive quotient by two sections. -/
def gradedPairGradeMap {j e : ℕ} (Y : grade j) (D : grade e) (t : ℕ) :
    grade t →ₗ[F] quotientGrade (quotientGrade grade (Ideal.span {Y.val}))
      (Ideal.span {((quotientGradeMap grade (Ideal.span {Y.val}) e) D).val}) t :=
  let I := Ideal.span {Y.val}
  let D' := quotientGradeMap grade I e D
  (quotientGradeMap (quotientGrade grade I) (Ideal.span {D'.val}) t).comp
    (quotientGradeMap grade I t)

omit [GradedAlgebra grade] in
theorem gradedPairGradeMap_surjective {j e : ℕ} (Y : grade j) (D : grade e) (t : ℕ) :
    Function.Surjective (gradedPairGradeMap grade Y D t) :=
  (quotientGradeMap_surjective _ _ _).comp (quotientGradeMap_surjective _ _ _)

omit [GradedAlgebra grade] in
theorem mem_ker_gradedPairGradeMap_iff {j e t : ℕ} (Y : grade j) (D : grade e) (x : grade t) :
    x ∈ (gradedPairGradeMap grade Y D t).ker ↔
      x.val ∈ Ideal.span {Y.val} ⊔ Ideal.span {D.val} := by
  let I := Ideal.span {Y.val}
  let J := Ideal.span {D.val}
  have hmap : (Ideal.span {Ideal.Quotient.mk I D.val} : Ideal (_ ⧸ I)) =
      J.map (Ideal.Quotient.mk I) := by simp [J, Ideal.map_span]
  rw [LinearMap.mem_ker, ← Submodule.coe_eq_zero]
  change Ideal.Quotient.mk (Ideal.span {Ideal.Quotient.mk I D.val})
    (Ideal.Quotient.mk I x.val) = 0 ↔ x.val ∈ I ⊔ J
  rw [hmap]
  change x.val ∈ RingHom.ker (DoubleQuot.quotQuotMk I J) ↔ x.val ∈ I ⊔ J
  rw [DoubleQuot.ker_quotQuotMk]

theorem gradedPairGradeMap_ker_eq_sup {j e t : ℕ} (hj : j ≤ t) (he : e ≤ t)
    (Y : grade j) (D : grade e) :
    (gradedPairGradeMap grade Y D t).ker =
      (gradedPrincipalMultiplication grade Y hj).range ⊔
      (gradedPrincipalMultiplication grade D he).range := by
  ext x
  rw [mem_ker_gradedPairGradeMap_iff]
  constructor
  · intro hx
    obtain ⟨y, hy, z, hz, hsum⟩ := Submodule.mem_sup.mp hx
    obtain ⟨u, hu⟩ := Ideal.mem_span_singleton.mp hy
    obtain ⟨v, hv⟩ := Ideal.mem_span_singleton.mp hz
    let u' := DirectSum.decompose grade u (t - j)
    let v' := DirectSum.decompose grade v (t - e)
    apply Submodule.mem_sup.mpr
    refine ⟨_, ⟨u', rfl⟩, _, ⟨v', rfl⟩, Subtype.ext ?_⟩
    change Y.val * u'.val + D.val * v'.val = x.val
    have h := congrArg (fun w : A => (DirectSum.decompose grade w t).val) hsum
    rw [hu, hv, DirectSum.decompose_add grade, DirectSum.add_apply, Submodule.coe_add,
      DirectSum.coe_decompose_mul_of_left_mem_of_le grade Y.property hj,
      DirectSum.coe_decompose_mul_of_left_mem_of_le grade D.property he,
      DirectSum.decompose_of_mem_same grade x.property] at h
    exact h
  · intro hx
    obtain ⟨_, ⟨u, rfl⟩, _, ⟨v, rfl⟩, hsum⟩ := Submodule.mem_sup.mp hx
    rw [← hsum]
    have hY : Ideal.span {Y.val} ≤ Ideal.span {Y.val} ⊔ Ideal.span {D.val} := le_sup_left
    have hD : Ideal.span {D.val} ≤ Ideal.span {Y.val} ⊔ Ideal.span {D.val} := le_sup_right
    exact Submodule.add_mem _ (hY (Ideal.mem_span_singleton.mpr ⟨u.val, rfl⟩))
      (hD (Ideal.mem_span_singleton.mpr ⟨v.val, rfl⟩))

/-- Functionals on the common zero scheme in the tested degree. -/
abbrev gradedPairDualSubmodule {j e : ℕ} (Y : grade j) (D : grade e) (t : ℕ) :=
  (gradedPairGradeMap grade Y D t).dualMap.range

theorem mem_gradedPairDualSubmodule_iff_products {j e t : ℕ} (hj : j ≤ t) (he : e ≤ t)
    (Y : grade j) (D : grade e) (φ : Module.Dual F (grade t)) :
    φ ∈ gradedPairDualSubmodule grade Y D t ↔
      (∀ u, φ (gradedBilinearProduct grade (Nat.add_sub_of_le hj) Y u) = 0) ∧
        (∀ v, φ (gradedBilinearProduct grade (Nat.add_sub_of_le he) D v) = 0) := by
  unfold gradedPairDualSubmodule
  rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker_of_surjective
      _ (gradedPairGradeMap_surjective grade Y D t),
    gradedPairGradeMap_ker_eq_sup grade hj he, Submodule.mem_dualAnnihilator,
    gradedBilinearProduct_eq_principal grade hj Y, gradedBilinearProduct_eq_principal grade he D]
  constructor
  · intro h
    let S := (gradedPrincipalMultiplication grade Y hj).range
    let T := (gradedPrincipalMultiplication grade D he).range
    have hS : S ≤ S ⊔ T := le_sup_left
    have hT : T ≤ S ⊔ T := le_sup_right
    exact ⟨fun u => h _ (hS ⟨u, rfl⟩), fun v => h _ (hT ⟨v, rfl⟩)⟩
  · rintro ⟨hY, hD⟩ w hw
    obtain ⟨_, ⟨u, rfl⟩, _, ⟨v, rfl⟩, rfl⟩ := Submodule.mem_sup.mp hw
    simp [hY, hD]

omit [GradedAlgebra grade] in
theorem finrank_gradedPairDualSubmodule {j e t : ℕ} [FiniteDimensional F (grade t)]
    (Y : grade j) (D : grade e) :
    finrank F (gradedPairDualSubmodule grade Y D t) =
      finrank F (quotientGrade (quotientGrade grade (Ideal.span {Y.val}))
        (Ideal.span {((quotientGradeMap grade (Ideal.span {Y.val}) e) D).val}) t) := by
  let q := gradedPairGradeMap grade Y D t
  have hq := gradedPairGradeMap_surjective grade Y D t
  have := Module.Finite.of_surjective q hq
  change finrank F q.dualMap.range = _
  rw [LinearMap.finrank_range_of_inj (LinearMap.dualMap_injective_of_surjective hq),
    Subspace.dual_finrank_eq]

variable {H : Type*} [Field H] [Algebra H F]

theorem gradedPairWitnessConstraint_nullity (C : GradedMultiplicationCoordinates grade H)
    {j e t : ℕ} (hj : j ≤ t) (he : e ≤ t) (Y : grade j) (D : grade e) :
    C.dim t - (pairWitnessConstraintMatrix (C.table j t hj) (C.table e t he)
      ((C.basis j).equivFun Y) ((C.basis e).equivFun D)).rank =
    finrank F (gradedPairDualSubmodule grade Y D t) := by
  rw [← FrobergFourMixed.matrix_rank_map_fieldHom (algebraMap _ F),
    pairWitnessConstraintMatrix_map, C.table_map, C.table_map]
  have h := witnessPairConstraint_nullity_eq
    (gradedBilinearProduct grade (Nat.add_sub_of_le hj))
    (gradedBilinearProduct grade (Nat.add_sub_of_le he))
    (C.basis j) (C.basis (t - j)) (C.basis t) (C.basis e) (C.basis (t - e))
    Y D (gradedPairDualSubmodule grade Y D t)
    (mem_gradedPairDualSubmodule_iff_products grade hj he Y D)
  simpa only [Fintype.card_fin] using h

end GradedPair

section Retained

variable {F A H : Type*} [Field F] [CommRing A] [Algebra F A] [Field H] [Algebra H F]
  {grade : ℕ → Submodule F A} [GradedAlgebra grade]
  (C : GradedMultiplicationCoordinates grade H)

/-- The coefficients of the retained sections, each in its own degree basis. -/
def retainedGradedCoefficients {m : ℕ} (d : Fin m → ℕ) (g : ∀ i, grade (d i)) :
    (Σ i : Fin m, Fin (C.dim (d i))) → F :=
  fun i => (C.basis (d i.1)).equivFun (g i.1) i.2

/-- The retained equations bound the possible contractions of a normalized
functional by the transcendence degree of its coordinates. -/
theorem retained_contractionRank_sum_le_trdeg {m t D : ℕ} (d : Fin m → ℕ)
    (hd : ∀ i, d i ≤ t) (g : ∀ i, grade (d i))
    (hind : AlgebraicIndependent H (retainedGradedCoefficients C d g))
    (φ : Module.Dual F (grade t))
    (hann : ∀ i, (g i).val ∈ apolarIdeal (extendGradedFunctional grade φ))
    (hdim : Algebra.trdeg H
      (IntermediateField.adjoin H (Set.range (fun j => φ (C.basis t j)))) ≤ (D : Cardinal)) :
    (∑ i, finrank F (apolarContraction (extendGradedFunctional grade φ) (grade (d i))
      (grade (t - d i))).range) ≤ D := by
  let point := fun j => φ (C.basis t j)
  let W := IntermediateField.adjoin H (Set.range point)
  let R := fun i => pointConstraintMatrix (C.table (d i) t (hd i)) point
  let u := retainedGradedCoefficients C d g
  have heq : (Matrix.blockDiagonal' R).map (algebraMap W F) *ᵥ u = 0 := by
    apply (blockDiagonal_conditions_eq_zero R u).mpr
    intro i
    rw [show R i = pointConstraintMatrix (C.table (d i) t (hd i)) point from rfl,
      pointConstraintMatrix_map, ← witnessConstraintMatrix_mulVec]
    exact (gradedWitnessConstraint_mulVec_eq_zero_iff C (hd i) (g i) φ).mpr (hann i)
  have hr := rank_le_of_independent_incidence W (Matrix.blockDiagonal' R) u hind heq hdim
  rw [rank_blockDiagonal_conditions] at hr
  have hrank (i : Fin m) : (R i).rank =
      finrank F (apolarContraction (extendGradedFunctional grade φ) (grade (d i))
        (grade (t - d i))).range := gradedPointConstraint_rank C (hd i) φ
  simpa only [hrank] using hr

end Retained

section PrincipalAnnihilator

variable {F A H : Type*} [Field F] [CommRing A] [Algebra F A] [Field H] [Algebra H F]
  (grade : ℕ → Submodule F A) [GradedAlgebra grade]
  (C : GradedMultiplicationCoordinates grade H)

/-- The rank of the graded apolar contraction. -/
def gradedContractionRank {t : ℕ} (φ : Module.Dual F (grade t)) (i : ℕ) : ℕ :=
  finrank F (apolarContraction (extendGradedFunctional grade φ) (grade i) (grade (t - i))).range

/-- A residual pair cannot coexist with independent retained forms when
their contraction equations outnumber the dimensions in Lemma 4.3. -/
theorem no_pair_of_independent_retained [Infinite F] {m j e t : ℕ}
    (d : Fin m → ℕ) (hd : ∀ i, d i ≤ t) (g : ∀ i, grade (d i))
    (hind : AlgebraicIndependent H (retainedGradedCoefficients C d g))
    (φ : Module.Dual F (grade t)) (hφ : φ ≠ 0)
    (hpoint : ∃ i, φ (C.basis t i) = 1)
    (hann : ∀ i, (g i).val ∈ apolarIdeal (extendGradedFunctional grade φ))
    (hj : j ≤ t) (he : e ≤ t) (Y : grade j) (D : grade e)
    (hY : Y.val ∈ apolarIdeal (extendGradedFunctional grade φ))
    (hD : D.val ∈ apolarIdeal (extendGradedFunctional grade φ))
    (hq : finrank F (gradedPairDualSubmodule grade Y D t) ≤ gradedContractionRank grade φ j)
    (hlarge : 2 * gradedContractionRank grade φ j + gradedContractionRank grade φ e ≤
      ∑ i, gradedContractionRank grade φ (d i)) : False := by
  let point := fun i => φ (C.basis t i)
  let TY := C.table j t hj
  let TD := C.table e t he
  let y := (C.basis j).equivFun Y
  let z := (C.basis e).equivFun D
  have hy := (gradedWitnessConstraint_mulVec_eq_zero_iff C hj Y φ).mpr hY
  have hz := (gradedWitnessConstraint_mulVec_eq_zero_iff C he D φ).mpr hD
  have hnull : Fintype.card (Fin (C.dim t)) - (pairWitnessConstraintMatrix TY TD y z).rank ≤
      gradedContractionRank grade φ j := by
    simpa only [Fintype.card_fin, TY, TD, y, z, gradedPairWitnessConstraint_nullity grade C hj he]
      using hq
  have hprodY := hy
  have hprodD := hz
  rw [C.table_map, witnessConstraintMatrix_basis_mulVec_eq_zero_iff] at hprodY hprodD
  let P := gradedPairDualSubmodule grade Y D t
  have hp : φ ∈ P :=
    (mem_gradedPairDualSubmodule_iff_products grade hj he Y D φ).mpr ⟨hprodY, hprodD⟩
  have : FiniteDimensional F (Module.Dual F (grade t)) :=
    Module.Finite.of_basis (C.basis t).dualBasis
  have hdim : 0 < finrank F P :=
    Module.finrank_pos_iff_exists_ne_zero.mpr
      ⟨⟨φ, hp⟩, fun h => hφ (congrArg Subtype.val h)⟩
  have hpos : 0 < gradedContractionRank grade φ j := hdim.trans_le hq
  have htr := trdeg_two_annihilator_stratum_le_of_rank_witness TY TD point hpoint y z hy hz
    hpos hnull
  have hYrank : (pointConstraintMatrix TY point).rank = gradedContractionRank grade φ j :=
    gradedPointConstraint_rank C hj φ
  have hDrank : (pointConstraintMatrix TD point).rank = gradedContractionRank grade φ e :=
    gradedPointConstraint_rank C he φ
  rw [hYrank, hDrank] at htr
  have hret : (∑ i, gradedContractionRank grade φ (d i)) ≤
      gradedContractionRank grade φ j + gradedContractionRank grade φ e +
        gradedContractionRank grade φ j - 1 :=
    retained_contractionRank_sum_le_trdeg C d hd g hind φ hann htr
  omega

private theorem sum_ranks_ge_of_three {m : ℕ} (hm : 3 ≤ m) (r : Fin m → ℕ) {l u : ℕ}
    (hl : ∀ i, l ≤ r i) (hu : ∃ i, u ≤ r i) : 2 * l + u ≤ ∑ i, r i := by
  classical
  obtain ⟨i, hi⟩ := hu
  let S := (Finset.univ : Finset (Fin m)).erase i
  have hS : 2 ≤ S.card := by
    dsimp only [S]
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
    omega
  have hsum : S.card * l ≤ ∑ j ∈ S, r j := by
    calc
      _ = ∑ _j ∈ S, l := by simp
      _ ≤ _ := Finset.sum_le_sum (fun j _ => hl j)
  have hmul := Nat.mul_le_mul_right l hS
  have hs := Finset.sum_erase_add (s := Finset.univ) r (Finset.mem_univ i)
  change (∑ j ∈ S, r j) + r i = _ at hs
  omega

/-- The principal-annihilator argument. A minimal annihilator generates all
apolar pieces in the cofactor range of the independently retained forms.
First-half contraction monotonicity and the hypersurface Hilbert function
are supplied by the ternary quotient in the application. -/
theorem graded_annihilator_eq_principal_of_independent_retained
    [Infinite F] [IsDomain A] [UniqueFactorizationMonoid A]
    {a m t j e : ℕ} (hm : 3 ≤ m) (ht : 2 * a ≤ t + 2)
    (hzero : ∀ x : A, x ∈ grade 0 → x ≠ 0 → IsUnit x)
    (hHilbert : ∀ v : ℤ, twiceGradedFinrank grade v =
      twiceTernaryHilbert v - twiceTernaryHilbert (v - a))
    (hmono : ∀ {T i z : ℕ} (φ : Module.Dual F (grade T)), φ ≠ 0 →
      z ≤ T → i ≤ z → i ≤ T - z →
      gradedContractionRank grade φ i ≤ gradedContractionRank grade φ z)
    (d : Fin m → ℕ) (hd : ∀ i, d i ≤ t)
    (hsmall : ∀ i, t - d i + 3 ≤ a) (hjcof : ∀ i, j ≤ t - d i)
    (g : ∀ i, grade (d i))
    (hind : AlgebraicIndependent H (retainedGradedCoefficients C d g))
    (φ : Module.Dual F (grade t))
    (hann : ∀ i, (g i).val ∈ apolarIdeal (extendGradedFunctional grade φ))
    (Y : grade j) (hY₀ : Y.val ≠ 0)
    (hY : Y.val ∈ apolarIdeal (extendGradedFunctional grade φ))
    (hmin : ∀ i < j, ∀ x : A, x ∈ grade i →
      x ∈ apolarIdeal (extendGradedFunctional grade φ) → x = 0)
    (hecof : ∃ i, e ≤ t - d i) (D : grade e) :
    D.val ∈ apolarIdeal (extendGradedFunctional grade φ) ↔ D.val ∈ Ideal.span {Y.val} := by
  let I := apolarIdeal (extendGradedFunctional grade φ)
  let J := Ideal.span {Y.val}
  have hJI : J ≤ I := by
    apply Ideal.span_le.mpr
    rintro _ rfl
    exact hY
  refine ⟨?_, fun hx => hJI hx⟩
  intro hD
  by_contra hNot
  have hnd : ¬ Y.val ∣ D.val := fun h => hNot (Ideal.mem_span_singleton.mpr h)
  have hD₀ : D.val ≠ 0 := fun h => hnd (h.symm ▸ dvd_zero _)
  have hje : j ≤ e := by
    by_contra! he
    exact hD₀ (hmin e he D.val D.property hD)
  obtain ⟨im, him⟩ := hecof
  have hsm := hsmall im
  have hea : e + 3 ≤ a := by omega
  have hjt : j ≤ t := (hjcof im).trans (Nat.sub_le t _)
  obtain ⟨k, G, Y', D', hkj, hke, hg, hYeq, hDeq, hrel, hψ, hY', hD', hminψ⟩ :=
    exists_apolar_coprime_factors grade φ Y D hzero hY hD hY₀ hnd hjt hmin
  let ψ := contractGradedFunctional grade φ G
  have hY'₀ : Y'.val ≠ 0 := by
    intro hz
    apply hY₀
    rw [hYeq, hz, mul_zero]
  obtain ⟨s, hs, hnorm⟩ := exists_normalized_dual_coordinates C ψ hψ
  let ψ' := s • ψ
  have hψ' : ψ' ≠ 0 := smul_ne_zero hs hψ
  have hAp : apolarIdeal (extendGradedFunctional grade ψ') =
      apolarIdeal (extendGradedFunctional grade ψ) := apolarIdeal_scaled_graded (grade := grade) ψ hs
  have hreY : Y'.val ∈ apolarIdeal (extendGradedFunctional grade ψ') := by
    rw [hAp]
    exact hY'
  have hreD : D'.val ∈ apolarIdeal (extendGradedFunctional grade ψ') := by
    rw [hAp]
    exact hD'
  have hkt : k ≤ t := hkj.le.trans hjt
  have hreG (i : Fin m) :
      (g i).val ∈ apolarIdeal (extendGradedFunctional grade ψ') := by
    rw [hAp]
    exact apolarIdeal_le_apolarIdeal_contractGradedFunctional grade φ G hkt (hann i)
  have hdt (i : Fin m) : d i ≤ t - k := by have := hjcof i; have := hd i; omega
  have hlow (i : Fin m) : gradedContractionRank grade ψ' (j - k) ≤
      gradedContractionRank grade ψ' (d i) := by
    have hco := hjcof i
    have hsm := hsmall i
    have hdi := hd i
    exact hmono ψ' hψ' (hdt i) (by omega) (by omega)
  have hhi : gradedContractionRank grade ψ' (e - k) ≤
      gradedContractionRank grade ψ' (d im) :=
    hmono ψ' hψ' (hdt im) (by have := hd im; omega) (by have := hd im; omega)
  have hlarge := sum_ranks_ge_of_three hm (fun i => gradedContractionRank grade ψ' (d i))
    hlow ⟨im, hhi⟩
  have hprev : gradedContractionRank grade ψ' (j - k - 1) =
      finrank F (grade (j - k - 1)) := by
    apply finrank_apolarContraction_eq_of_annihilator_trivial grade ψ' (by omega)
    intro x hx
    apply Subtype.ext
    rw [hAp] at hx
    exact hminψ _ (by omega) x.val x.property hx
  have hprevle : gradedContractionRank grade ψ' (j - k - 1) ≤
      gradedContractionRank grade ψ' (j - k) :=
    hmono ψ' hψ' (by omega) (by omega) (by omega)
  have (i : ℕ) : FiniteDimensional F (grade i) := Module.Finite.of_basis (C.basis i)
  have hquot : finrank F (gradedPairDualSubmodule grade Y' D' (t - k)) ≤
      gradedContractionRank grade ψ' (j - k) := by
    rw [finrank_gradedPairDualSubmodule]
    exact (finrank_gradedCoprimePairGrade_le_preceding grade hHilbert hkj hje hea ht Y' D' hY'₀ hrel).trans
      (hprev.symm.trans_le hprevle)
  exact no_pair_of_independent_retained grade C d hdt g hind ψ' hψ' hnorm hreG
    (by omega) (by omega) Y' D' hreY hreD hquot hlarge

end PrincipalAnnihilator

end FrobergFour.Mixed

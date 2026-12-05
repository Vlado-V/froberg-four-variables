module

public import FrobergFour.Mixed.PlanePairChartTransport
public import FrobergFour.Mixed.CurveIncidenceGraded
public import FrobergFour.Mixed.PlanePairRegularQuotient

/-! Regularity and contraction ranks on the actual plane section. -/

@[expose] public section

noncomputable section

namespace FrobergFour.Mixed

open FrobergFourMixed Module HomogeneousLocalization

attribute [local instance] homogeneousAwayAlgebra

/-- A chart that is a domain detects regularity of homogeneous elements. -/
theorem homogeneous_mem_nonZeroDivisors_of_chart_domain
    {K A : Type*} [Field K] [CommRing A] [Algebra K A]
    (G : ℕ → Submodule K A) [GradedAlgebra G] {L : A} (hL : L ∈ G 1)
    [IsDomain (Away G L)] (hLreg : L ∈ nonZeroDivisors A) {j : ℕ} (Y : G j)
    (hY : Y.val ≠ 0) : Y.val ∈ nonZeroDivisors A := by
  apply mem_nonZeroDivisors_iff_left.mpr
  intro z hz
  apply (DirectSum.decompose G).injective
  ext i
  let zi := DirectSum.decompose G z i
  have hmul : Y.val * zi.val = 0 := by
    rw [← DirectSum.coe_decompose_mul_add_of_left_mem G (j := i) Y.property, hz,
      DirectSum.decompose_zero, DirectSum.zero_apply, ZeroMemClass.coe_zero]
  have hy : dehomogenize G hL j Y ≠ 0 :=
    (map_ne_zero_iff (dehomogenize G hL j) (dehomogenize_injective G hL hLreg j)).mpr
      (fun h => hY (congrArg Subtype.val h))
  have hzmul := dehomogenize_mul G hL j i Y zi
  have hzero : (⟨Y.val * zi.val, SetLike.GradedMul.mul_mem Y.property zi.property⟩ : G (j+i)) = 0 :=
    Subtype.ext hmul
  rw [hzero, map_zero] at hzmul
  have hz' := (mul_eq_zero.mp hzmul).resolve_left hy
  have hzi := (dehomogenize_injective G hL hLreg i) (hz'.trans ((dehomogenize G hL i).map_zero).symm)
  exact congrArg Subtype.val (hzi.trans (by rw [DirectSum.decompose_zero, DirectSum.zero_apply]))

/-- The contraction rank is invariant under a graded algebra equivalence. -/
theorem gradedContractionRank_algEquiv
    {K A B : Type*} [Field K] [CommRing A] [CommRing B] [Algebra K A] [Algebra K B]
    (G : ℕ → Submodule K A) (P : ℕ → Submodule K B) [GradedAlgebra G] [GradedAlgebra P]
    (e : A ≃ₐ[K] B) (he : ∀ u, (G u).map e.toLinearMap = P u)
    {t i : ℕ} (hi : i ≤ t) (φ : Module.Dual K (G t)) :
    let E := fun u => e.toLinearEquiv.ofSubmodules (G u) (P u) (he u)
    gradedContractionRank G φ i = gradedContractionRank P ((E t).symm.dualMap φ) i := by
  intro E
  let ψ := (E t).symm.dualMap φ
  let A₀ := multiplicationContraction (gradedBilinearProduct G (Nat.add_sub_of_le hi)) φ
  let B₀ := multiplicationContraction (gradedBilinearProduct P (Nat.add_sub_of_le hi)) ψ
  let C := (E (t-i)).symm.dualMap
  have hC : C.toLinearMap.comp A₀ = B₀.comp (E i).toLinearMap := by
    apply LinearMap.ext
    intro x
    apply LinearMap.ext
    intro y
    let z := (E (t-i)).symm y
    change φ (gradedBilinearProduct G _ x z) =
      φ ((E t).symm (gradedBilinearProduct P _ (E i x) y))
    congr 1
    apply (E t).injective
    rw [LinearEquiv.apply_symm_apply]
    apply Subtype.ext
    change e (x.val * z.val) = (E i x).val * y.val
    rw [map_mul]
    change e x.val * (E (t-i) z).val = e x.val * y.val
    rw [show E (t-i) z = y from (E (t-i)).apply_symm_apply y]
  unfold gradedContractionRank
  rw [← gradedBilinearProduct_contraction_eq_apolar G hi φ,
    ← gradedBilinearProduct_contraction_eq_apolar P hi]
  change finrank K A₀.range = finrank K B₀.range
  rw [← C.finrank_map_eq A₀.range, ← LinearMap.range_comp, hC,
    LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr (E i).surjective)]

end FrobergFour.Mixed

namespace FrobergFourMixed.PlaneInductionTuple

open FrobergFour.Mixed Module

attribute [local instance] homogeneousAwayAlgebra MvPolynomial.gradedAlgebra

variable {m k : ℕ} (d : Fin 2 → ℕ) (a : Fin m → ℕ) (e : Fin k → ℕ)

theorem planePairDegreeZero_isUnit (Y : sectionGrade d a e 0) (hY : Y.val ≠ 0) :
    IsUnit Y.val := by
  let A := planePairEquiv d a e
  have hy : (planePairGradeEquiv d a e 0 Y).val ≠ 0 :=
    (map_ne_zero_iff A A.injective).mpr hY
  have hu := isUnit_of_mem_quotientGrade_zero (MvPolynomial.homogeneousSubmodule_zero _)
    (planePairGradeEquiv d a e 0 Y).property hy
  have h := hu.map A.symm.toRingHom
  simpa [A] using h

theorem planePairHomogeneous_mem_nonZeroDivisors (hd : ∀ i, 0 < d i) {j : ℕ}
    (Y : sectionGrade d a e j) (hY : Y.val ≠ 0) : Y.val ∈ nonZeroDivisors (sectionRing d a e) := by
  obtain ⟨hfield, hreg, _⟩ := planePairChart_data d a e hd
  let _ : Field (PlanePairChart d a e) := hfield.toField
  exact homogeneous_mem_nonZeroDivisors_of_chart_domain (sectionGrade d a e)
    (planeChartCoordinate_mem d a e) hreg Y hY

/-- First-half monotonicity with symmetry for contractions on the actual section. -/
theorem planePairContractionRank_le_of_complement {t : ℕ}
    (φ : Module.Dual (F d a e) (sectionGrade d a e t)) (hφ : φ ≠ 0)
    {i j : ℕ} (hj : j ≤ t) (hij : i ≤ j) (hic : i ≤ t-j) :
    gradedContractionRank (sectionGrade d a e) φ i ≤
      gradedContractionRank (sectionGrade d a e) φ j := by
  let p := planeFixed d a e 0
  let q := planeFixed d a e 1
  let P := planeCIGrade p q
  let A := planePairEquiv d a e
  let ψ := (planePairGradeEquiv d a e t).symm.dualMap φ
  have hψ : ψ ≠ 0 := ((planePairGradeEquiv d a e t).symm.dualMap.map_ne_zero_iff).mpr hφ
  rw [gradedContractionRank_algEquiv (sectionGrade d a e) P A
    (planePairEquiv_map_grade d a e) (hij.trans hj) φ,
    gradedContractionRank_algEquiv (sectionGrade d a e) P A
      (planePairEquiv_map_grade d a e) hj φ]
  exact quotientTernaryContractionRank_le_of_complement (planeCIIdeal p q)
    (planeCIIdeal_homogeneous p q) ψ hψ hj hij hic

private theorem planePairBinaryRestrictions (hd : ∀ i, 0 < d i) :
    let p := planeFixed d a e 0
    let q := planeFixed d a e 1
    coordinateSection 2 p.val ≠ 0 ∧ coordinateSection 2 q.val ≠ 0 ∧
      IsRelPrime (coordinateSection 2 p.val) (coordinateSection 2 q.val) := by
  dsimp only
  rw [planeFixed_eq_embedded]
  exact embeddedPlaneCI_binaryRestrictions (planeFixedCoefficientIndex d a e) hd

private theorem planePairSection_finrank_eq (v : ℕ) :
    finrank (F d a e) (sectionGrade d a e v) =
      finrank (F d a e) (planeCIGrade (planeFixed d a e 0) (planeFixed d a e 1) v) :=
  (planePairGradeEquiv d a e v).finrank_eq

set_option maxHeartbeats 1000000 in
/-- The quotient by a regular first annihilator has the required small dimension. -/
theorem planePairRegularQuotient_finrank_le_preceding (hd : ∀ i, 0 < d i)
    (hab : d 0 ≤ d 1) {t j : ℕ} (ht : d 0+d 1 ≤ t+2) (hj : 0 < j)
    (hjt : j+d 1 ≤ t) (Y : sectionGrade d a e j)
    (hY : Y.val ∈ nonZeroDivisors (sectionRing d a e)) :
    finrank (F d a e) (quotientGrade (sectionGrade d a e) (Ideal.span {Y.val}) t) ≤
      finrank (F d a e) (sectionGrade d a e (j-1)) := by
  let G := sectionGrade d a e
  let p := planeFixed d a e 0
  let q := planeFixed d a e 1
  have ⟨hp, hq, hrel⟩ := planePairBinaryRestrictions d a e hd
  let _ (v : ℕ) : FiniteDimensional (F d a e) (G v) :=
    Module.Finite.of_surjective _ (quotientGradeMap_surjective _ _ v)
  have hHilbert (v : ℤ) : twiceGradedFinrank G v =
      finiteDifference (d 1 : ℤ) (finiteDifference (d 0 : ℤ) twiceTernaryHilbert) v := by
    rw [← twiceGradedFinrank_planeCI p q hp hrel]
    unfold twiceGradedFinrank
    rw [planePairSection_finrank_eq d a e]
  have hmono : Monotone fun v => finrank (F d a e) (G v) := by
    intro u v huv
    change finrank (F d a e) (sectionGrade d a e u) ≤ finrank (F d a e) (sectionGrade d a e v)
    rw [planePairSection_finrank_eq d a e u, planePairSection_finrank_eq d a e v]
    exact finrank_planeCIGrade_monotone p q hq hrel huv
  exact finrank_regularQuotient_le_preceding G hHilbert hmono (hd 0) (hd 1) hj hab Y hY ht hjt

end FrobergFourMixed.PlaneInductionTuple

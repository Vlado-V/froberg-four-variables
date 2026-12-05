module

public import FrobergFour.Mixed.BinaryCIResidue
public import FrobergFour.Mixed.CurveCoprimeHilbert
public import FrobergFour.Mixed.HomogeneousGCD
public import FrobergFour.Mixed.PlaneGrading

/-! A regular homogeneous equation on the plane complete intersection gives
the third finite difference of the ternary Hilbert function. -/

@[expose] public section

noncomputable section

namespace FrobergFour.Mixed

open FrobergFourMixed MvPolynomial Module

attribute [local instance] MvPolynomial.gradedAlgebra homogeneousAwayAlgebra
  planeCIGradedAlgebra planeCIGrade_finite

variable {K : Type*} [Field K] {a b : ℕ} (f : Forms K 3 a) (g : Forms K 3 b)

/-- A common homogeneous factor would remain a common factor of the same
degree after coordinate reduction, since the restricted equations are nonzero. -/
theorem planeCI_isRelPrime_of_binaryRestrictions
    (hf : coordinateSection 2 f.val ≠ 0)
    (hrel : IsRelPrime (coordinateSection 2 f.val) (coordinateSection 2 g.val)) :
    IsRelPrime f.val g.val := by
  intro D hDf hDg
  have hf₀ : f.val ≠ 0 := fun h => hf (by rw [h, map_zero])
  have hDu : IsUnit (coordinateSection 2 D) :=
    hrel (map_dvd (coordinateSection 2) hDf) (map_dvd (coordinateSection 2) hDg)
  obtain ⟨u, he⟩ := hDf
  obtain ⟨i, _, _, hD, _⟩ := homogeneous_factors (Forms K 3)
    (show D * u ∈ Forms K 3 a by rw [← he]; exact f.property)
    (show D * u ≠ 0 by rw [← he]; exact hf₀)
  let D₀ := coordinateSectionForms 2 i ⟨D, hD⟩
  have hDi : i = 0 := (D₀.property.totalDegree (IsUnit.ne_zero hDu)).symm.trans
    (MvPolynomial.isUnit_iff_totalDegree_of_isReduced.mp hDu).2
  have hD₀ : D ≠ 0 := fun h => IsUnit.ne_zero hDu (by rw [h, map_zero])
  have hdeg := ((show D.IsHomogeneous i from hD).totalDegree hD₀).trans hDi
  have hc := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hdeg
  apply MvPolynomial.isUnit_iff_eq_C_of_isReduced.mpr
  exact ⟨D.coeff 0, isUnit_iff_ne_zero.mpr (fun h => hD₀ (by rwa [h, map_zero] at hc)), hc⟩

private theorem finrank_planeCI_eq_iterated (v : ℕ) :
    finrank K (planeCIGrade f g v) =
      finrank K (gradedCoprimePairGrade (Forms K 3) f g v) := by
  let I : Ideal (Poly K 3) := Ideal.span {f.val}
  let J : Ideal (Poly K 3) := Ideal.span {g.val}
  have hI : Ideal.span ({Ideal.Quotient.mk I g.val} : Set (Poly K 3 ⧸ I)) =
      J.map (Ideal.Quotient.mkₐ K I) := by
    simp [J, Ideal.map_span]
  have hJ : I ⊔ J = planeCIIdeal f g := by
    unfold I J planeCIIdeal
    rw [← Ideal.span_union, Set.singleton_union]
  let E := (DoubleQuot.quotQuotEquivQuotSupₐ K I J).trans (Ideal.quotientEquivAlgOfEq K hJ)
  let E' : ((Poly K 3 ⧸ I) ⧸ Ideal.span {Ideal.Quotient.mk I g.val}) ≃ₐ[K] planeCIQuotient f g :=
    (Ideal.quotientEquivAlgOfEq K hI).trans E
  have hE (p : Poly K 3) :
      E' (Ideal.Quotient.mk _ (Ideal.Quotient.mk I p)) = Ideal.Quotient.mk _ p := rfl
  have he : (gradedCoprimePairGrade (Forms K 3) f g v).map E'.toLinearMap = planeCIGrade f g v := by
    ext z
    constructor
    · rintro ⟨_, ⟨_, ⟨p, hp, rfl⟩, rfl⟩, rfl⟩
      exact ⟨p, hp, (hE p).symm⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨_, ⟨_, ⟨p, hp, rfl⟩, rfl⟩, hE p⟩
  change finrank K (planeCIGrade f g v) =
    finrank K (quotientGrade (quotientGrade (Forms K 3) I)
      (Ideal.span {Ideal.Quotient.mk I g.val}) v)
  let E'' := E'.toLinearEquiv.ofSubmodules
    (quotientGrade (quotientGrade (Forms K 3) I) (Ideal.span {Ideal.Quotient.mk I g.val}) v)
    (planeCIGrade f g v) he
  exact E''.finrank_eq.symm

/-- The signed Hilbert function of the actual quotient by the plane pair.
The coefficient field is arbitrary. -/
theorem twiceGradedFinrank_planeCI
    (hf : coordinateSection 2 f.val ≠ 0)
    (hrel : IsRelPrime (coordinateSection 2 f.val) (coordinateSection 2 g.val)) (v : ℤ) :
    twiceGradedFinrank (planeCIGrade f g) v =
      finiteDifference (b : ℤ) (finiteDifference (a : ℤ) twiceTernaryHilbert) v := by
  let G := Forms K 3
  let I : Ideal (Poly K 3) := Ideal.span {f.val}
  let G' := quotientGrade G I
  let _ : GradedAlgebra G' := quotientGradedAlgebra G I (span_singleton_isHomogeneous G f)
  let _ (i : ℕ) : FiniteDimensional K (G' i) :=
    Module.Finite.of_surjective _ (quotientGradeMap_surjective G I i)
  let g' := quotientGradeMap G I b g
  have hreg : g'.val ∈ nonZeroDivisors (Poly K 3 ⧸ I) :=
    quotient_mk_mem_nonZeroDivisors_of_isRelPrime (planeCI_isRelPrime_of_binaryRestrictions f g hf hrel)
  have hf₀ : f.val ≠ 0 := fun h => hf (by rw [h, map_zero])
  have hCI : twiceGradedFinrank (planeCIGrade f g) v =
      twiceGradedFinrank (gradedCoprimePairGrade G f g) v := by
    unfold twiceGradedFinrank
    rw [finrank_planeCI_eq_iterated]
  rw [hCI]
  change twiceGradedFinrank (quotientGrade G' (Ideal.span {g'.val})) v = _
  rw [twiceGradedFinrank_principalQuotient G' g' hreg]
  simp only [show ∀ w : ℤ, twiceGradedFinrank G' w =
    twiceTernaryHilbert w - twiceTernaryHilbert (w - a) from fun w =>
      twiceGradedFinrank_planeEquation f hf₀ w, finiteDifference]

section RegularQuotient

variable {A : Type*} [CommRing A] [Algebra K A] (G : ℕ → Submodule K A)
  [GradedAlgebra G] [∀ i, FiniteDimensional K (G i)] {j : ℕ}

/-- In the small complementary degree range, the quotient dimension is
just the ternary monomial count at the complementary degree. -/
theorem twiceGradedFinrank_regularQuotient_eq_small_complement
    (hHilbert : ∀ v : ℤ, twiceGradedFinrank G v =
      finiteDifference (b : ℤ) (finiteDifference (a : ℤ) twiceTernaryHilbert) v)
    (ha : 0 < a) (hb : 0 < b) (hj : 0 < j) (Y : G j)
    (hY : Y.val ∈ nonZeroDivisors A) (t : ℤ)
    (hab : (a : ℤ) + b ≤ t + 2) (haj : (a : ℤ) + j ≤ t + 2) (hbj : (b : ℤ) + j ≤ t + 2) :
    twiceGradedFinrank (quotientGrade G (Ideal.span {Y.val})) t =
      twiceTernaryHilbert ((a : ℤ) + b + j - 3 - t) := by
  rw [twiceGradedFinrank_principalQuotient G Y hY, hHilbert, hHilbert]
  exact finiteDifference_CI3_small_complement t (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega)

/-- A regular equation of degree at most `t-b` gives a quotient piece
bounded by the preceding piece in the original complete intersection. -/
theorem finrank_regularQuotient_le_preceding
    (hHilbert : ∀ v : ℤ, twiceGradedFinrank G v =
      finiteDifference (b : ℤ) (finiteDifference (a : ℤ) twiceTernaryHilbert) v)
    (hmono : Monotone fun v => finrank K (G v))
    (ha : 0 < a) (hb : 0 < b) (hj : 0 < j) (hab : a ≤ b) (Y : G j)
    (hY : Y.val ∈ nonZeroDivisors A) {t : ℕ}
    (ht : a + b ≤ t + 2) (hjt : j + b ≤ t) :
    finrank K (quotientGrade G (Ideal.span {Y.val}) t) ≤ finrank K (G (j - 1)) := by
  let u : ℤ := (a : ℤ) + b + j - 3 - t
  have hq := twiceGradedFinrank_regularQuotient_eq_small_complement G hHilbert ha hb hj Y hY
    (t : ℤ) (by omega) (by omega) (by omega)
  rw [twiceGradedFinrank_of_nat] at hq
  change _ = twiceTernaryHilbert u at hq
  by_cases hu : 0 ≤ u
  · let v := u.toNat
    have hv : (v : ℤ) = u := Int.toNat_of_nonneg hu
    have hva : (v : ℤ) < a := by dsimp [u] at hv; omega
    have hvb : (v : ℤ) < b := by omega
    have hvj : v ≤ j - 1 := by dsimp [u] at hv; omega
    have hdim := hHilbert (v : ℤ)
    rw [twiceGradedFinrank_of_nat] at hdim
    simp only [finiteDifference,
      twiceTernaryHilbert_eq_zero_of_neg (show (v : ℤ) - a < 0 by omega),
      twiceTernaryHilbert_eq_zero_of_neg (show (v : ℤ) - b < 0 by omega),
      twiceTernaryHilbert_eq_zero_of_neg (show (v : ℤ) - b - a < 0 by omega), sub_zero] at hdim
    rw [hv] at hdim
    exact (show finrank K (quotientGrade G (Ideal.span {Y.val}) t) ≤ finrank K (G v) by omega).trans
      (hmono hvj)
  · rw [twiceTernaryHilbert_eq_zero_of_neg (by omega : u < 0)] at hq
    omega

end RegularQuotient

theorem finrank_planeCIPiece_eq_planeCIGrade
    (hg : coordinateSection 2 g.val ≠ 0)
    (hrel : IsRelPrime (coordinateSection 2 f.val) (coordinateSection 2 g.val)) (v : ℕ) :
    finrank K (planeCIPiece f g v) = finrank K (planeCIGrade f g v) := by
  rw [planeCIPiece, dehomogeneousPiece_nat]
  exact LinearMap.finrank_range_of_inj
    (dehomogenize_injective (planeCIGrade f g) (planeCISection_mem f g)
    (coordinateSection_regular_on_pair 2 f.val g.val hg hrel) v)

theorem finrank_planeCIGrade_monotone
    (hg : coordinateSection 2 g.val ≠ 0)
    (hrel : IsRelPrime (coordinateSection 2 f.val) (coordinateSection 2 g.val)) :
    Monotone fun v => finrank K (planeCIGrade f g v) := by
  apply monotone_nat_of_le_succ
  intro v
  apply LinearMap.finrank_le_finrank_of_injective
    (f := gradeStep (planeCIGrade f g) (planeCISection_mem f g) v)
  intro x y h
  have h' := congrArg (dehomogenize (planeCIGrade f g) (planeCISection_mem f g) (v + 1)) h
  simp only [dehomogenize_gradeStep] at h'
  exact (dehomogenize_injective (planeCIGrade f g) (planeCISection_mem f g)
    (coordinateSection_regular_on_pair 2 f.val g.val hg hrel) v) h'

end FrobergFour.Mixed

module

public import FrobergFour.Mixed.GenericCurveGrading
public import FrobergFour.Mixed.ResidueDenominator
public import FrobergFour.Mixed.ApolarMonotonicity
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-! The graded quotient by a coprime pair on the generic plane curve. -/

@[expose] public section

noncomputable section

namespace FrobergFour.Mixed

attribute [local instance] MvPolynomial.gradedAlgebra
set_option maxSynthPendingDepth 8

private theorem twiceGradedFinrank_ternaryForms (L : Type*) [Field L] (v : ℤ) :
    twiceGradedFinrank (FrobergFourMixed.Forms L 3) v = twiceTernaryHilbert v := by
  by_cases hv : 0 ≤ v
  · let n := v.toNat
    have hn : (n : ℤ) = v := Int.toNat_of_nonneg hv
    rw [← hn, twiceGradedFinrank_of_nat, FrobergFourMixed.finrank_forms,
      show 3 + n - 1 = n + 2 by omega, Nat.choose_symm_add]
    unfold twiceTernaryHilbert
    rw [max_eq_left (by positivity), max_eq_left (by positivity)]
    have hQ : (2 : ℚ) * ((n + 2).choose 2 : ℚ) = ((n : ℚ) + 1) * ((n : ℚ) + 2) := by
      rw [Nat.cast_choose_two]
      push_cast
      ring
    exact_mod_cast hQ
  · simp [twiceGradedFinrank, twiceTernaryHilbert, hv, max_eq_right (show v + 1 ≤ 0 by omega)]


/-- The Hilbert function of a nonzero equation over any plane coefficient
field, including the fraction fields used in the incidence calculation. -/
theorem twiceGradedFinrank_planeEquation {F : Type*} [Field F] {a : ℕ}
    (f : FrobergFourMixed.Forms F 3 a) (hf : f.val ≠ 0) (v : ℤ) :
    twiceGradedFinrank (quotientGrade (FrobergFourMixed.Forms F 3) (Ideal.span {f.val})) v =
      twiceTernaryHilbert v - twiceTernaryHilbert (v - a) := by
  rw [twiceGradedFinrank_principalQuotient (FrobergFourMixed.Forms F 3) f
      (mem_nonZeroDivisors_of_ne_zero hf),
    twiceGradedFinrank_ternaryForms, twiceGradedFinrank_ternaryForms]

section CoprimePair

variable {F A : Type*} [Field F] [CommRing A] [Algebra F A]
  (G : ℕ → Submodule F A) {j e : ℕ}

/-- The graded pieces after quotienting by two homogeneous elements, in the
order used in the graded quotient map. -/
abbrev gradedCoprimePairGrade (Y : G j) (D : G e) :=
  let I := Ideal.span {Y.val}
  let D' := quotientGradeMap G I e D
  quotientGrade (quotientGrade G I) (Ideal.span {D'.val})

theorem twiceGradedFinrank_coprimePair_eq_small_complement
    [IsDomain A] [UniqueFactorizationMonoid A] [GradedAlgebra G]
    [∀ i, FiniteDimensional F (G i)] {a : ℕ}
    (hHilbert : ∀ v : ℤ, twiceGradedFinrank G v =
      twiceTernaryHilbert v - twiceTernaryHilbert (v - a))
    (ha : 0 < a) (hj : 0 < j) (he : 0 < e) (Y : G j) (D : G e)
    (hY : Y.val ≠ 0) (h : IsRelPrime Y.val D.val) (v : ℤ)
    (h₁ : (j : ℤ) + e ≤ v + 2) (h₂ : (a : ℤ) + e ≤ v + 2) (h₃ : (a : ℤ) + j ≤ v + 2) :
    twiceGradedFinrank (gradedCoprimePairGrade G Y D) v =
      twiceTernaryHilbert ((a : ℤ) + j + e - 3 - v) := by
  let I := Ideal.span ({Y.val} : Set A)
  let P := quotientGrade G I
  let D' := quotientGradeMap G I e D
  have hI : I.IsHomogeneous G := by
    apply Ideal.homogeneous_span
    intro f hf
    obtain rfl := Set.mem_singleton_iff.mp hf
    exact ⟨j, Y.property⟩
  let hP : GradedAlgebra P := quotientGradedAlgebra G I hI
  let hFin (d : ℕ) : FiniteDimensional F (P d) :=
    Module.Finite.of_surjective _ (quotientGradeMap_surjective G I d)
  have hD : D'.val ∈ nonZeroDivisors (A ⧸ I) :=
    quotient_mk_mem_nonZeroDivisors_of_isRelPrime h
  change twiceGradedFinrank (quotientGrade P (Ideal.span {D'.val})) v = _
  rw [twiceGradedFinrank_principalQuotient P D' hD]
  have hY' (w : ℤ) : twiceGradedFinrank P w =
      twiceGradedFinrank G w - twiceGradedFinrank G (w - j) :=
    twiceGradedFinrank_principalQuotient G Y (mem_nonZeroDivisors_of_ne_zero hY) w
  simp only [hY', hHilbert]
  exact finiteDifference_CI3_small_complement v (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega)

/-- Dimension bound for the two-annihilator stratum, valid in any graded
factorial curve ring having the hypersurface Hilbert function. -/
theorem finrank_gradedCoprimePairGrade_le_preceding
    [IsDomain A] [UniqueFactorizationMonoid A] [GradedAlgebra G]
    [∀ i, FiniteDimensional F (G i)] {a k t : ℕ}
    (hHilbert : ∀ v : ℤ, twiceGradedFinrank G v =
      twiceTernaryHilbert v - twiceTernaryHilbert (v - a))
    (hkj : k < j) (hje : j ≤ e) (hea : e + 3 ≤ a) (ht : 2 * a ≤ t + 2)
    (Y : G (j - k)) (D : G (e - k)) (hY : Y.val ≠ 0) (hrel : IsRelPrime Y.val D.val) :
    Module.finrank F (gradedCoprimePairGrade G Y D (t - k)) ≤
      Module.finrank F (G (j - k - 1)) := by
  have hq := twiceGradedFinrank_coprimePair_eq_small_complement G hHilbert
    (by omega : 0 < a) (by omega : 0 < j - k) (by omega : 0 < e - k) Y D hY hrel
    ((t - k : ℕ) : ℤ) (by omega) (by omega) (by omega)
  let u : ℤ := (a : ℤ) + ((j - k : ℕ) : ℤ) + ((e - k : ℕ) : ℤ) - 3 - ((t - k : ℕ) : ℤ)
  let p : ℕ := j - k - 1
  have hup : u ≤ (p : ℤ) := by dsimp [u, p]; omega
  have hu : twiceTernaryHilbert u ≤ twiceTernaryHilbert (p : ℤ) := by
    unfold twiceTernaryHilbert
    exact mul_le_mul (max_le_max (by omega) le_rfl) (max_le_max (by omega) le_rfl)
      (le_max_right _ _) (le_max_right _ _)
  have hp := hHilbert (p : ℤ)
  have hneg : (p : ℤ) - a < 0 := by dsimp [p]; omega
  rw [twiceGradedFinrank_of_nat, twiceTernaryHilbert_eq_zero_of_neg hneg, sub_zero] at hp
  rw [twiceGradedFinrank_of_nat] at hq
  change _ = twiceTernaryHilbert u at hq
  change _ ≤ Module.finrank F (G p)
  omega

end CoprimePair

variable (K : Type*) [Field K] {σ : Type*} (a : ℕ) (c : TernaryRemainderIndex a → σ)

/-- The signed Hilbert function of the generic curve equals the first
finite difference of the monomial count. -/
theorem twiceGradedFinrank_genericCurve (v : ℤ) :
    twiceGradedFinrank (genericCurveGrade K a c) v =
      twiceTernaryHilbert v - twiceTernaryHilbert (v - a) := by
  exact twiceGradedFinrank_planeEquation
    ⟨genericCurveEquation K a c, genericCurveEquation_isHomogeneous K a c⟩
    (genericCurveEquation_ne_zero K a c) v

/-- Homogeneous pieces of a principal divisor on the curve. -/
abbrev curveDivisorGrade {j : ℕ} (Y : genericCurveGrade K a c j) :=
  quotientGrade (R := GenericCurveField K σ) (A := GenericCurveRing K a c)
    (genericCurveGrade K a c) (Ideal.span {Y.val})

/-- Homogeneous pieces after quotienting further by a second section. -/
abbrev curvePairGrade {j e : ℕ}
    (Y : genericCurveGrade K a c j) (D : genericCurveGrade K a c e) :=
  let I := Ideal.span {Y.val}
  let D' := quotientGradeMap (R := GenericCurveField K σ) (genericCurveGrade K a c) I e D
  quotientGrade (R := GenericCurveField K σ) (curveDivisorGrade K a c Y) (Ideal.span {D'.val})

theorem twiceGradedFinrank_curveDivisor [Finite σ] (ha : 0 < a) {j : ℕ}
    (Y : genericCurveGrade K a c j) (hY : Y.val ≠ 0) (v : ℤ) :
    twiceGradedFinrank (curveDivisorGrade K a c Y) v =
      twiceGradedFinrank (genericCurveGrade K a c) v -
        twiceGradedFinrank (genericCurveGrade K a c) (v - j) := by
  let hG : GradedAlgebra (genericCurveGrade K a c) := genericCurveGradedAlgebra K a c
  let hDom : IsDomain (GenericCurveRing K a c) := (genericCurveRing_factorial K a c ha).1
  exact twiceGradedFinrank_principalQuotient (K := GenericCurveField K σ)
    (A := GenericCurveRing K a c) (genericCurveGrade K a c) Y
    (mem_nonZeroDivisors_of_ne_zero hY) v

/-- Coprimality in the factorial curve ring makes the second section a
nonzerodivisor on the first divisor. Its effect is therefore the next
finite difference of the Hilbert function. -/
theorem twiceGradedFinrank_curvePair [Finite σ] (ha : 0 < a) {j e : ℕ}
    (Y : genericCurveGrade K a c j) (D : genericCurveGrade K a c e)
    (h : IsRelPrime Y.val D.val) (v : ℤ) :
    twiceGradedFinrank (curvePairGrade K a c Y D) v =
      twiceGradedFinrank (curveDivisorGrade K a c Y) v -
        twiceGradedFinrank (curveDivisorGrade K a c Y) (v - e) := by
  let A := GenericCurveRing K a c
  let L := GenericCurveField K σ
  let G := genericCurveGrade K a c
  let hG : GradedAlgebra G := genericCurveGradedAlgebra K a c
  let hDom : IsDomain A := (genericCurveRing_factorial K a c ha).1
  let hUfd : UniqueFactorizationMonoid A := (genericCurveRing_factorial K a c ha).2
  let I := Ideal.span ({Y.val} : Set A)
  let P := curveDivisorGrade K a c Y
  have hI : I.IsHomogeneous G := by
    apply Ideal.homogeneous_span
    intro f hf
    obtain rfl := Set.mem_singleton_iff.mp hf
    exact ⟨j, Y.property⟩
  let hP : GradedAlgebra P := quotientGradedAlgebra G I hI
  let hFin (d : ℕ) : FiniteDimensional L (P d) :=
    Module.Finite.of_surjective _ (quotientGradeMap_surjective G I d)
  let D' := quotientGradeMap G I e D
  have hD : D'.val ∈ nonZeroDivisors (A ⧸ I) :=
    quotient_mk_mem_nonZeroDivisors_of_isRelPrime h
  exact twiceGradedFinrank_principalQuotient (K := L) (A := A ⧸ I) P D' hD v

theorem twiceGradedFinrank_curvePair_eq_differences [Finite σ] (ha : 0 < a) {j e : ℕ}
    (Y : genericCurveGrade K a c j) (D : genericCurveGrade K a c e)
    (hY : Y.val ≠ 0) (h : IsRelPrime Y.val D.val) (v : ℤ) :
    twiceGradedFinrank (curvePairGrade K a c Y D) v =
      finiteDifference e (finiteDifference j (finiteDifference a twiceTernaryHilbert)) v := by
  simp only [twiceGradedFinrank_curvePair K a c ha Y D h,
    twiceGradedFinrank_curveDivisor K a c ha Y hY, twiceGradedFinrank_genericCurve,
    finiteDifference]

/-- In the range used by the curve deformation, the dimension of the
coprime-pair quotient is the ternary monomial count at the complementary degree. -/
theorem twiceGradedFinrank_curvePair_eq_small_complement [Finite σ] (ha : 0 < a)
    {j e : ℕ} (hj : 0 < j) (he : 0 < e)
    (Y : genericCurveGrade K a c j) (D : genericCurveGrade K a c e)
    (hY : Y.val ≠ 0) (h : IsRelPrime Y.val D.val) (v : ℤ)
    (h₁ : (j : ℤ) + e ≤ v + 2) (h₂ : (a : ℤ) + e ≤ v + 2) (h₃ : (a : ℤ) + j ≤ v + 2) :
    twiceGradedFinrank (curvePairGrade K a c Y D) v =
      twiceTernaryHilbert ((a : ℤ) + j + e - 3 - v) := by
  rw [twiceGradedFinrank_curvePair_eq_differences K a c ha Y D hY h]
  exact finiteDifference_CI3_small_complement v (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega)

/-- The degree-piece quotient map by the two sections. -/
def curvePairGradeMap {j e : ℕ}
    (Y : genericCurveGrade K a c j) (D : genericCurveGrade K a c e) (t : ℕ) :
    genericCurveGrade K a c t →ₗ[GenericCurveField K σ] curvePairGrade K a c Y D t :=
  let G := genericCurveGrade K a c
  let I := Ideal.span {Y.val}
  let D' := quotientGradeMap G I e D
  (quotientGradeMap (curveDivisorGrade K a c Y) (Ideal.span {D'.val}) t).comp
    (quotientGradeMap G I t)

theorem curvePairGradeMap_surjective {j e : ℕ}
    (Y : genericCurveGrade K a c j) (D : genericCurveGrade K a c e) (t : ℕ) :
    Function.Surjective (curvePairGradeMap K a c Y D t) :=
  (quotientGradeMap_surjective _ _ _).comp (quotientGradeMap_surjective _ _ _)

theorem mem_ker_curvePairGradeMap_iff {j e t : ℕ}
    (Y : genericCurveGrade K a c j) (D : genericCurveGrade K a c e)
    (x : genericCurveGrade K a c t) :
    x ∈ (curvePairGradeMap K a c Y D t).ker ↔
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

/-- Functionals on the degree-piece quotient, viewed in the original curve dual. -/
abbrev curvePairDualSubmodule {j e : ℕ}
    (Y : genericCurveGrade K a c j) (D : genericCurveGrade K a c e) (t : ℕ) :=
  (curvePairGradeMap K a c Y D t).dualMap.range

private theorem mem_dualMap_range_of_ker_le
    {F U V : Type*} [Field F] [AddCommGroup U] [Module F U]
    [AddCommGroup V] [Module F V] (q : U →ₗ[F] V)
    (hq : Function.Surjective q) (φ : Module.Dual F U) (hφ : q.ker ≤ φ.ker) :
    φ ∈ q.dualMap.range := by
  obtain ⟨s, hs⟩ := q.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hq)
  refine ⟨φ.comp s, ?_⟩
  ext x
  change φ (s (q x)) = φ x
  have hx : x - s (q x) ∈ q.ker := by
    rw [LinearMap.mem_ker, map_sub, sub_eq_zero]
    exact (LinearMap.congr_fun hs (q x)).symm
  have hz := LinearMap.mem_ker.mp (hφ hx)
  rwa [map_sub, sub_eq_zero, eq_comm] at hz

set_option maxHeartbeats 600000 in
/-- A functional annihilated by the two sections lies in the pair-quotient
dual. This follows directly by descending through the quotient map. -/
theorem mem_curvePairDualSubmodule_of_annihilators {j e t : ℕ}
    (Y : genericCurveGrade K a c j) (D : genericCurveGrade K a c e)
    (φ : Module.Dual (GenericCurveField K σ) (genericCurveGrade K a c t)) :
    letI := genericCurveGradedAlgebra K a c
    Y.val ∈ apolarIdeal (extendGradedFunctional (genericCurveGrade K a c) φ) →
    D.val ∈ apolarIdeal (extendGradedFunctional (genericCurveGrade K a c) φ) →
    φ ∈ curvePairDualSubmodule K a c Y D t := by
  let graded : GradedAlgebra (genericCurveGrade K a c) := genericCurveGradedAlgebra K a c
  intro hY hD
  let q := curvePairGradeMap K a c Y D t
  apply mem_dualMap_range_of_ker_le q (curvePairGradeMap_surjective K a c Y D t)
  intro x hx
  let J := apolarIdeal (extendGradedFunctional (genericCurveGrade K a c) φ)
  have hle : Ideal.span {Y.val} ⊔ Ideal.span {D.val} ≤ J := by
    apply sup_le
    · apply Ideal.span_le.mpr
      rintro x (rfl : x = Y.val)
      exact hY
    · apply Ideal.span_le.mpr
      rintro x (rfl : x = D.val)
      exact hD
  have hmem : x.val ∈ J :=
    hle ((mem_ker_curvePairGradeMap_iff K a c Y D _).mp hx)
  have hz := (mem_apolarIdeal_iff _ x.val).mp hmem 1
  rwa [mul_one, extendGradedFunctional_apply_coe] at hz

private theorem finrank_dualMap_range_eq
    {F U V : Type*} [Field F] [AddCommGroup U] [Module F U]
    [AddCommGroup V] [Module F V] [FiniteDimensional F U] (q : U →ₗ[F] V)
    (hq : Function.Surjective q) :
    Module.finrank F q.dualMap.range = Module.finrank F V := by
  let hV : FiniteDimensional F V := Module.Finite.of_surjective q hq
  rw [LinearMap.finrank_range_of_inj (LinearMap.dualMap_injective_of_surjective hq),
    Subspace.dual_finrank_eq]

set_option maxHeartbeats 600000 in
theorem finrank_curvePairDualSubmodule_eq {j e : ℕ}
    (Y : genericCurveGrade K a c j) (D : genericCurveGrade K a c e) (t : ℕ) :
    Module.finrank (GenericCurveField K σ) (curvePairDualSubmodule K a c Y D t) =
      Module.finrank (GenericCurveField K σ) (curvePairGrade K a c Y D t) := by
  exact finrank_dualMap_range_eq _ (curvePairGradeMap_surjective K a c Y D t)

set_option maxHeartbeats 600000 in
/-- In the degree range of the plane-curve argument, the family of functionals
annihilated by a fixed coprime residual pair has vector-space dimension at
most the preceding degree-piece dimension. -/
theorem finrank_curvePairDualSubmodule_le_preceding [Finite σ] (ha : 0 < a)
    {k j e t : ℕ} (hkj : k < j) (hje : j ≤ e) (hea : e + 3 ≤ a) (ht : 2 * a ≤ t + 2)
    (Y : genericCurveGrade K a c (j - k)) (D : genericCurveGrade K a c (e - k))
    (hY : Y.val ≠ 0) (hrel : IsRelPrime Y.val D.val) :
    Module.finrank (GenericCurveField K σ) (curvePairDualSubmodule K a c Y D (t - k)) ≤
      Module.finrank (GenericCurveField K σ) (genericCurveGrade K a c (j - k - 1)) := by
  rw [finrank_curvePairDualSubmodule_eq]
  let _ : GradedAlgebra (genericCurveGrade K a c) := genericCurveGradedAlgebra K a c
  let _ : IsDomain (GenericCurveRing K a c) := (genericCurveRing_factorial K a c ha).1
  let _ : UniqueFactorizationMonoid (GenericCurveRing K a c) :=
    (genericCurveRing_factorial K a c ha).2
  exact finrank_gradedCoprimePairGrade_le_preceding (genericCurveGrade K a c)
    (twiceGradedFinrank_genericCurve K a c) hkj hje hea ht Y D hY hrel

set_option maxHeartbeats 600000 in
/-- Degree-t functionals on the divisor of one section, pulled back to
functionals on the curve. -/
abbrev curveDivisorDualSubmodule {j : ℕ} (Y : genericCurveGrade K a c j) (t : ℕ) :=
  (quotientGradeMap (R := GenericCurveField K σ) (genericCurveGrade K a c)
    (Ideal.span {Y.val}) t).dualMap.range

set_option maxHeartbeats 600000 in
theorem mem_curveDivisorDualSubmodule_of_annihilator {j t : ℕ}
    (Y : genericCurveGrade K a c j)
    (φ : Module.Dual (GenericCurveField K σ) (genericCurveGrade K a c t)) :
    letI := genericCurveGradedAlgebra K a c
    Y.val ∈ apolarIdeal (extendGradedFunctional (genericCurveGrade K a c) φ) →
    φ ∈ curveDivisorDualSubmodule K a c Y t := by
  let G := genericCurveGrade K a c
  let hG : GradedAlgebra G := genericCurveGradedAlgebra K a c
  intro hY
  let I := Ideal.span {Y.val}
  let q := quotientGradeMap (R := GenericCurveField K σ) G I t
  apply mem_dualMap_range_of_ker_le q (quotientGradeMap_surjective G I t)
  intro x hx
  have hmem : x.val ∈ I := Ideal.Quotient.eq_zero_iff_mem.mp
    (congrArg Subtype.val (LinearMap.mem_ker.mp hx))
  have hle : I ≤ apolarIdeal (extendGradedFunctional G φ) := by
    apply Ideal.span_le.mpr
    rintro a (rfl : a = Y.val)
    exact hY
  have hz := (mem_apolarIdeal_iff _ x.val).mp (hle hmem) 1
  rwa [mul_one, extendGradedFunctional_apply_coe] at hz

set_option maxHeartbeats 600000 in
theorem finrank_curveDivisorDualSubmodule_eq [Finite σ] (ha : 2 ≤ a) {j t : ℕ}
    (Y : genericCurveGrade K a c j) (hY : Y.val ≠ 0) (ht : a + j ≤ t + 2) :
    Module.finrank (GenericCurveField K σ) (curveDivisorDualSubmodule K a c Y t) = a * j := by
  unfold curveDivisorDualSubmodule
  rw [finrank_dualMap_range_eq _ (quotientGradeMap_surjective _ _ _)]
  exact finrank_genericCurveDivisorGrade K a c ha Y hY ht

set_option maxHeartbeats 700000 in
/-- A nonzero apolar functional with an annihilator in degree q has a first
nonzero annihilator in positive degree at most q. -/
theorem genericCurve_exists_first_annihilator {q t : ℕ}
    (φ : Module.Dual (GenericCurveField K σ) (genericCurveGrade K a c t)) (hφ : φ ≠ 0) :
    letI := genericCurveGradedAlgebra K a c
    let J := apolarIdeal (extendGradedFunctional (genericCurveGrade K a c) φ)
    (∃ Y : genericCurveGrade K a c q, Y.val ≠ 0 ∧ Y.val ∈ J) →
    ∃ j ≤ q, 0 < j ∧ ∃ Y : genericCurveGrade K a c j, Y.val ≠ 0 ∧ Y.val ∈ J ∧
      ∀ i < j, ∀ x : GenericCurveRing K a c, x ∈ genericCurveGrade K a c i →
        x ∈ J → x = 0 := by
  classical
  let G := genericCurveGrade K a c
  let hG : GradedAlgebra G := genericCurveGradedAlgebra K a c
  let J := apolarIdeal (extendGradedFunctional G φ)
  change (∃ Y : G q, Y.val ≠ 0 ∧ Y.val ∈ J) →
    ∃ j ≤ q, 0 < j ∧ ∃ Y : G j, Y.val ≠ 0 ∧ Y.val ∈ J ∧
      ∀ i < j, ∀ x : GenericCurveRing K a c, x ∈ G i → x ∈ J → x = 0
  intro hq
  let P (i : ℕ) := ∃ Y : G i, Y.val ≠ 0 ∧ Y.val ∈ J
  have h : ∃ i, P i := ⟨q, hq⟩
  let j := Nat.find h
  obtain ⟨Y, hY₀, hY⟩ := Nat.find_spec h
  have hpos : 0 < j := by
    by_contra! hzero
    have hj : j = 0 := by omega
    have hunit := isUnit_of_mem_genericCurveGrade_zero K a c
      (show Y.val ∈ G 0 from hj ▸ Y.property) hY₀
    have htop := J.eq_top_of_isUnit_mem hY hunit
    have hone : (1 : GenericCurveRing K a c) ∈ J := by simp [htop]
    apply hφ
    ext x
    have hz := (mem_apolarIdeal_iff _ 1).mp hone x.val
    rwa [one_mul, extendGradedFunctional_apply_coe] at hz
  refine ⟨j, Nat.find_min' h hq, hpos, Y, hY₀, hY, ?_⟩
  intro i hi x hx hmem
  by_contra hneq
  exact Nat.find_min h hi ⟨⟨x, hx⟩, hneq, hmem⟩

end FrobergFour.Mixed

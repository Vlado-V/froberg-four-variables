module

public import Mathlib.RingTheory.GradedAlgebra.Homogeneous.Ideal
public import Mathlib.RingTheory.Ideal.Quotient.Operations

/-! The images of the graded pieces give a grading of the quotient by a
homogeneous ideal. -/

@[expose] public section

namespace FrobergFour.Mixed

open DirectSum

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
  {ι : Type*} [DecidableEq ι] [AddMonoid ι]
  (grade : ι → Submodule R A) [GradedAlgebra grade] (I : Ideal A)

def quotientGrade (i : ι) : Submodule R (A ⧸ I) :=
  (grade i).map (Ideal.Quotient.mkₐ R I).toLinearMap

def quotientGradeMap (i : ι) : grade i →ₗ[R] quotientGrade grade I i :=
  ((Ideal.Quotient.mkₐ R I).toLinearMap.comp (grade i).subtype).codRestrict _
    fun x => ⟨x, x.property, rfl⟩

omit [DecidableEq ι] [AddMonoid ι] [GradedAlgebra grade] in
theorem quotientGradeMap_surjective (i : ι) :
    Function.Surjective (quotientGradeMap grade I i) := by
  rintro ⟨q, hq⟩
  obtain ⟨x, hx, hqx⟩ := Submodule.mem_map.mp hq
  exact ⟨⟨x, hx⟩, Subtype.ext hqx⟩

private noncomputable def quotientDecompositionMap :
    A →ₗ[R] ⨁ i, quotientGrade grade I i :=
  (lmap (quotientGradeMap grade I)).comp (decomposeLinearEquiv grade).toLinearMap

private theorem quotientDecompositionMap_surjective :
    Function.Surjective (quotientDecompositionMap grade I) :=
  ((lmap_surjective (quotientGradeMap grade I)).mpr (quotientGradeMap_surjective grade I)).comp
    (decomposeLinearEquiv grade).surjective

private theorem coeLinearMap_comp_quotientDecompositionMap :
    (coeLinearMap (quotientGrade grade I)).comp (quotientDecompositionMap grade I) =
      (Ideal.Quotient.mkₐ R I).toLinearMap := by
  apply decompose_lhom_ext grade
  intro i
  ext x : 1
  simp only [LinearMap.comp_apply, Submodule.subtype_apply, quotientDecompositionMap,
    LinearEquiv.coe_coe, decomposeLinearEquiv_apply_coe, lmap_lof, coeLinearMap_lof]
  rfl

theorem quotientGrade_isInternal (hI : I.IsHomogeneous grade) :
    DirectSum.IsInternal (quotientGrade grade I) := by
  change Function.Bijective (coeLinearMap (quotientGrade grade I))
  constructor
  · intro u v h
    obtain ⟨x, rfl⟩ := quotientDecompositionMap_surjective grade I u
    obtain ⟨y, rfl⟩ := quotientDecompositionMap_surjective grade I v
    have hxy : x - y ∈ I := by
      apply Ideal.Quotient.eq.mp
      change (Ideal.Quotient.mkₐ R I).toLinearMap x = (Ideal.Quotient.mkₐ R I).toLinearMap y
      rw [← coeLinearMap_comp_quotientDecompositionMap grade I]
      exact h
    apply DFinsupp.ext
    intro i
    apply Subtype.ext
    change Ideal.Quotient.mk I (decompose grade x i : A) =
      Ideal.Quotient.mk I (decompose grade y i : A)
    apply Ideal.Quotient.eq.mpr
    have hproj : GradedRing.proj grade i (x - y) ∈ I := hI i hxy
    rw [map_sub] at hproj
    exact hproj
  · intro q
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective q
    exact ⟨quotientDecompositionMap grade I x,
      LinearMap.congr_fun (coeLinearMap_comp_quotientDecompositionMap grade I) x⟩

/-- The quotient grading inherited from the ambient graded algebra. -/
@[instance_reducible]
noncomputable def quotientGradedAlgebra (hI : I.IsHomogeneous grade) :
    GradedAlgebra (quotientGrade grade I) where
  __ := (quotientGrade_isInternal grade I hI).chooseDecomposition
  one_mem := ⟨1, SetLike.GradedOne.one_mem, map_one (Ideal.Quotient.mk I)⟩
  mul_mem := by
    rintro i j _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
    exact ⟨x * y, SetLike.GradedMul.mul_mem hx hy, map_mul (Ideal.Quotient.mk I) x y⟩

/-- If degree zero consists of scalars, every nonzero degree-zero element
of the quotient is a unit. -/
theorem isUnit_of_mem_quotientGrade_zero
    {K B : Type*} [Field K] [CommRing B] [Algebra K B]
    {pieces : ℕ → Submodule K B} (h₀ : pieces 0 = 1) {J : Ideal B}
    {q : B ⧸ J} (hq : q ∈ quotientGrade pieces J 0) (hq0 : q ≠ 0) : IsUnit q := by
  obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.mp hq
  rw [h₀, Submodule.mem_one] at hx
  obtain ⟨c, rfl⟩ := hx
  have hc : c ≠ 0 := fun hc => hq0 (by simp [hc])
  exact ((isUnit_iff_ne_zero.mpr hc).map (algebraMap K B)).map (Ideal.Quotient.mk J)

end FrobergFour.Mixed

module

public import FrobergFour.Mixed.Apolar
public import FrobergFour.Mixed.CurveBasisBaseChange
public import Mathlib.LinearAlgebra.Matrix.ToLin

/-! The equations of the retained multiplication image give membership of
the retained forms in the apolar ideal over the coefficient extension. -/

@[expose] public section

noncomputable section

namespace FrobergFour.Mixed

open Module Matrix
open FrobergFourMixed (Forms)

section Coordinates

variable {K E V W r w : Type*} [Field K] [Field E] [Algebra K E]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W] [Module E W]
    [IsScalarTower K E W] [Fintype w] [Fintype r] [DecidableEq r]

/-- A covector satisfying the transpose equations on the retained columns
vanishes on the coefficientwise image of the entire retained subspace. -/
theorem constr_baseChange_eq_zero_of_subtypeTranspose
    (f : V →ₗ[K] W) (hf : IsBaseChange E f) (S : Submodule K V)
    (bs : Basis r K S) (bw : Basis w K V) (point : w → E)
    (hp : (LinearMap.toMatrix bs bw S.subtype)ᵀ.map (algebraMap K E) *ᵥ point = 0) :
    ∀ v ∈ S, (hf.basis bw).constr E point (f v) = 0 := by
  let φ : Module.Dual E W := (hf.basis bw).constr E point
  have hφ : (φ.restrictScalars K).comp (f.comp S.subtype) = 0 := by
    apply bs.ext
    intro j
    have h := congrFun hp j
    change φ (f (bs j).val) = 0
    simp only [φ, Basis.constr_apply_fintype, Basis.equivFun_apply,
      hf.basis_repr_comp_apply, smul_eq_mul]
    simpa only [Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.transpose_apply,
      LinearMap.toMatrix_apply, Submodule.subtype_apply, Pi.zero_apply] using h
  intro v hv
  exact LinearMap.congr_fun hφ ⟨v, hv⟩

omit [Fintype w] in
/-- Normalizing a projective covector ensures its basis functional is nonzero. -/
theorem basis_constr_ne_zero_of_coordinate_one
    {W' : Type*} [AddCommGroup W'] [Module E W'] (bw : Basis w E W')
    (point : w → E) (hp : ∃ i, point i = 1) :
    (bw.constr E point : W' →ₗ[E] E) ≠ 0 := by
  obtain ⟨i, hi⟩ := hp
  intro hz
  have h := LinearMap.congr_fun hz (bw i)
  rw [Basis.constr_basis, hi, LinearMap.zero_apply] at h
  exact one_ne_zero h

end Coordinates

section Retained

attribute [local instance] MvPolynomial.gradedAlgebra principalQuotientGradedAlgebra

variable {K E r w I : Type*} [Field K] [Field E] [Algebra K E]
    [Fintype w] [Fintype r] [DecidableEq r] {n a t : ℕ}

private theorem gradedMultiplyAt_coe {A : Type*} [CommRing A] [Algebra K A]
    (G : ℕ → Submodule K A) [GradedAlgebra G] {i j u : ℕ} (h : i + j = u)
    (x : G i) (y : G j) : (gradedMultiplyAt G x h y).val = x.val * y.val := by
  subst u
  rfl

/-- If every complementary-degree product of a retained form belongs to the
retained image, the form remains apolar for the extended covector. -/
theorem principalGradeBasis_retained_mem_apolarIdeal
    (f : Forms K n a) (S : Submodule K (principalGrade f t))
    (bs : Basis r K S) (bw : Basis w K (principalGrade f t)) (point : w → E)
    (hp : (LinearMap.toMatrix bs bw S.subtype)ᵀ.map (algebraMap K E) *ᵥ point = 0)
    {d : ℕ} (g : principalGrade f d)
    (hS : ∀ hd : d ≤ t, ∀ y : principalGrade f (t - d),
      gradedMultiplyAt (principalGrade f) g (Nat.add_sub_of_le hd) y ∈ S) :
    (principalGradeMap E f d g).val ∈ apolarIdeal
      (extendGradedFunctional (principalGrade (homogeneousCoefficientMap E n a f))
        ((principalGradeBasis E f bw).constr E point)) := by
  let G := principalGrade (homogeneousCoefficientMap E n a f)
  let φ : Module.Dual E (G t) := (principalGradeBasis E f bw).constr E point
  let g' := principalGradeMap E f d g
  change g'.val ∈ apolarIdeal (extendGradedFunctional G φ)
  by_cases hd : d ≤ t
  · let bm := (Module.Free.chooseBasis K (principalGrade f (t - d)))
    let b' := principalGradeBasis E f bm
    let L := φ.comp (gradedMultiplyAt G g' (Nat.add_sub_of_le hd))
    have hL : L = 0 := by
      apply b'.ext
      intro i
      change φ (gradedMultiplyAt G g' (Nat.add_sub_of_le hd) (b' i)) = 0
      rw [show b' i = principalGradeMap E f (t - d) (bm i) from principalGradeBasis_apply E f bm i,
        ← principalGradeMap_gradedMultiplyAt E f]
      exact constr_baseChange_eq_zero_of_subtypeTranspose (principalGradeMap E f t)
        (principalGradeIsBaseChange E f t) S bs bw point hp _ (hS hd (bm i))
    apply (mem_gradedApolarIdeal_iff G φ g'.property hd).2
    intro y
    rw [← gradedMultiplyAt_coe G (Nat.add_sub_of_le hd) g' y, extendGradedFunctional_apply_coe]
    exact LinearMap.congr_fun hL y
  · exact mem_gradedApolarIdeal_of_lt G φ g'.property (Nat.lt_of_not_ge hd)

/-- All members of a retained family map into the apolar ideal whenever the
transpose equations hold for their full multiplication image. -/
theorem principalGradeBasis_family_mem_apolarIdeal
    [Fintype I] (f : Forms K n a) {d c : I → ℕ}
    (g : ∀ i, principalGrade f (d i)) (hprod : ∀ i, d i + c i = t)
    (bs : Basis r K (gradedFamilyMultiplication (principalGrade f) g hprod).range)
    (bw : Basis w K (principalGrade f t)) (point : w → E)
    (hp : (LinearMap.toMatrix bs bw (gradedFamilyMultiplication (principalGrade f) g hprod).range.subtype)ᵀ.map
      (algebraMap K E) *ᵥ point = 0) :
    ∀ i, (principalGradeMap E f (d i) (g i)).val ∈ apolarIdeal
      (extendGradedFunctional (principalGrade (homogeneousCoefficientMap E n a f))
        ((principalGradeBasis E f bw).constr E point)) := by
  classical
  intro i
  apply principalGradeBasis_retained_mem_apolarIdeal f _ bs bw point hp (g i)
  intro hd y
  have hc : t - d i = c i := by have := hprod i; omega
  let y' : principalGrade f (c i) := ⟨y.val, hc ▸ y.property⟩
  refine ⟨Pi.single i y', Subtype.ext ?_⟩
  rw [gradedFamilyMultiplication_val, Finset.sum_eq_single i]
  · simp only [Pi.single_eq_same]
    rw [gradedMultiplyAt_coe]
  · intro j _ hj
    simp [Pi.single_eq_of_ne hj]
  · simp

end Retained

end FrobergFour.Mixed

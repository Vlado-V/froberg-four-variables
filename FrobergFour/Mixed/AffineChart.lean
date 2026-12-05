module

public import FrobergFour.Mixed.ResidueLocalization
public import Mathlib.RingTheory.Localization.Away.Basic

/-! A degree-zero homogeneous chart at a degree-one element is the affine
section defined by setting that element to one. -/

@[expose] public section

namespace FrobergFour.Mixed

open DirectSum HomogeneousLocalization
open FrobergFourMixed (dehomogenize val_dehomogenize gradeStep gradeStep_coe dehomogenize_gradeStep
  homogeneousAwayAlgebra)

attribute [local instance] homogeneousAwayAlgebra

noncomputable section

variable {K P : Type*} [Field K] [CommRing P] [Algebra K P]
  (G : ℕ → Submodule K P) [GradedAlgebra G] {L : P} (hL : L ∈ G 1)

theorem dehomogenize_one :
    dehomogenize G hL 0 ⟨1, SetLike.GradedOne.one_mem⟩ = 1 := by
  apply val_injective
  simp [val_dehomogenize, val_one]

/-- Evaluate every homogeneous summand on the degree-zero chart. -/
def chartEval : P →+* Away G L :=
  (DirectSum.toSemiring (fun i => (dehomogenize G hL i).toAddMonoidHom)
    (dehomogenize_one G hL) (fun x y => (FrobergFourMixed.dehomogenize_mul G hL _ _ x y).symm)).comp
    (DirectSum.decomposeRingEquiv G).toRingHom

theorem chartEval_homogeneous {i : ℕ} (x : G i) :
    chartEval G hL x.val = dehomogenize G hL i x := by
  unfold chartEval
  rw [RingHom.comp_apply]
  change DirectSum.toAddMonoid (fun j => (dehomogenize G hL j).toAddMonoidHom)
    (DirectSum.decompose G x.val) = _
  rw [DirectSum.decompose_of_mem G x.property, DirectSum.toAddMonoid_of]
  rfl

@[simp] theorem chartEval_section : chartEval G hL L = 1 := by
  change chartEval G hL (⟨L, hL⟩ : G 1).val = 1
  rw [chartEval_homogeneous]
  have hstep : gradeStep G hL 0 ⟨1, SetLike.GradedOne.one_mem⟩ = ⟨L, hL⟩ := by
    apply Subtype.ext
    simp [gradeStep_coe]
  rw [← hstep, dehomogenize_gradeStep, dehomogenize_one]

/-- The affine quotient obtained by setting the homogeneous coordinate to one. -/
abbrev SectionAtOne (L : P) := P ⧸ Ideal.span ({L - 1} : Set P)

@[simp] theorem quotient_mk_section_eq_one :
    Ideal.Quotient.mk (Ideal.span ({L - 1} : Set P)) L = 1 := by
  have h := Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span (Set.mem_singleton (L - 1)))
  rwa [map_sub, map_one, sub_eq_zero] at h

def chartFromAffine : SectionAtOne L →+* Away G L :=
  Ideal.Quotient.lift _ (chartEval G hL) (by
    change Ideal.span ({L - 1} : Set P) ≤ RingHom.ker (chartEval G hL)
    apply Ideal.span_le.mpr
    intro p hp
    rw [Set.mem_singleton_iff] at hp
    rw [hp]
    change chartEval G hL (L - 1) = 0
    simp)

@[simp] theorem chartFromAffine_mk (p : P) :
    chartFromAffine G hL (Ideal.Quotient.mk _ p) = chartEval G hL p := rfl

def chartToAffine (L : P) : Away G L →+* SectionAtOne L :=
  (Localization.awayLift (Ideal.Quotient.mk _) L
    (isUnit_iff_exists_inv.mpr ⟨1, by rw [mul_one, quotient_mk_section_eq_one]⟩)).comp
    (algebraMap (Away G L) (Localization.Away L))

@[simp] theorem chartToAffine_dehomogenize (i : ℕ) (p : G i) :
    chartToAffine G L (dehomogenize G hL i p) = Ideal.Quotient.mk _ p.val := by
  unfold chartToAffine
  simp only [RingHom.comp_apply, HomogeneousLocalization.algebraMap_apply, val_dehomogenize]
  rw [Localization.awayLift_mk _ _ _ (1 : SectionAtOne L) (by simp)]
  simp

/-- A representative `p / L^i` maps to the class of `p` on the affine section. -/
def awayEquivAffineSection : Away G L ≃+* SectionAtOne L := by
  apply RingEquiv.ofRingHom (chartToAffine G L) (chartFromAffine G hL)
  · apply RingHom.ext
    intro x
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
    change chartToAffine G L (chartEval G hL p) = Ideal.Quotient.mk _ p
    classical
    rw [← DirectSum.sum_support_decompose G p, map_sum, map_sum, map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [chartEval_homogeneous, chartToAffine_dehomogenize]
  · apply RingHom.ext
    intro x
    obtain ⟨i, p, hp, rfl⟩ := Away.mk_surjective G hL x
    let p' : G i := ⟨p, by simpa using hp⟩
    change chartFromAffine G hL (chartToAffine G L (dehomogenize G hL i p')) =
      dehomogenize G hL i p'
    rw [chartToAffine_dehomogenize, chartFromAffine_mk, chartEval_homogeneous]

end

end FrobergFour.Mixed

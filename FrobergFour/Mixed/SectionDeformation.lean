module

public import FrobergFour.Mixed.PlaneDeformation
public import FrobergFour.Mixed.SectionInterpolation

/-! The full-interpolation deformation on the actual graded multiplication
maps. The retained quotient is formed after restriction to the plane. -/

@[expose] public section

namespace FrobergFour.Mixed

open Module LinearMap HomogeneousLocalization
open FrobergFourMixed (reductionMap)

variable {K A I J : Type*} [Field K] [CommRing A] [Algebra K A]
  [Fintype I] [Fintype J] (G : ℕ → Submodule K A) [GradedAlgebra G]

omit [GradedAlgebra G] in
abbrev planeSectionIdeal (H : G 1) : Ideal A := Ideal.span {H.val}

omit [GradedAlgebra G] in
abbrev planeSectionGrade (H : G 1) := quotientGrade G (planeSectionIdeal G H)

/-- The multiplication map of the retained equations after restriction to the plane. -/
noncomputable def retainedPlaneMultiplication (H : G 1) {d c : I → ℕ} {t : ℕ}
    (f : ∀ i, G (d i)) (hf : ∀ i, d i + c i = t) :
    (∀ i, planeSectionGrade G H (c i)) →ₗ[K] planeSectionGrade G H t :=
  letI := quotientGradedAlgebra G (planeSectionIdeal G H) (span_singleton_isHomogeneous G H)
  gradedFamilyMultiplication (planeSectionGrade G H)
    (fun i => quotientGradeMap G (planeSectionIdeal G H) (d i) (f i)) hf

/-- Project the lowered coefficients of a modified tuple to the plane. -/
def restrictLowerCofactors (H : G 1) (c : I → ℕ) (b : J → ℕ) :
    ((∀ i, G (c i)) × (∀ j, G (b j))) →ₗ[K] (∀ j, planeSectionGrade G H (b j)) :=
  (cofactorMap fun j => quotientGradeMap G (planeSectionIdeal G H) (b j)).comp (LinearMap.snd K _ _)

omit [Fintype I] [Fintype J] [GradedAlgebra G] in
@[simp] theorem restrictLowerCofactors_apply (H : G 1) (c : I → ℕ) (b : J → ℕ)
    (x : (∀ i, G (c i)) × (∀ j, G (b j))) (j : J) :
    restrictLowerCofactors G H c b x j = quotientGradeMap G (planeSectionIdeal G H) (b j) (x.2 j) := rfl

private theorem quotientGradeMap_mul_section (H : G 1) (i : ℕ) (g : G i) :
    quotientGradeMap G (planeSectionIdeal G H) (1 + i) (gradedMultiply G H i g) = 0 := by
  apply LinearMap.mem_ker.mp
  rw [← range_gradedMultiply_eq_ker]
  exact LinearMap.mem_range_self _ _

/-- Restricting the specialized original image leaves exactly the image of
the retained plane equations. -/
theorem specialized_image_on_plane (H : G 1) {d c : I → ℕ} {e b : J → ℕ} {t : ℕ}
    (f : ∀ i, G (d i)) (g : ∀ j, G (e j))
    (hf : ∀ i, d i + c i = 1 + t) (hg : ∀ j, (1 + e j) + b j = 1 + t) :
    ((splitGradedMultiplication G f (fun j => gradedMultiply G H (e j) (g j)) hf hg).range.map
      (quotientGradeMap G (planeSectionIdeal G H) (1 + t))) =
        (retainedPlaneMultiplication G H f hf).range := by
  rw [← LinearMap.range_comp]
  have hQ := span_singleton_isHomogeneous G H
  rw [quotientGradeMap_comp_splitGradedMultiplication G _ hQ]
  have hz : (fun j => quotientGradeMap G (planeSectionIdeal G H) (1 + e j)
      (gradedMultiply G H (e j) (g j))) = fun j => 0 :=
    funext fun j => quotientGradeMap_mul_section G H (e j) (g j)
  rw [hz, gradedFamilyMultiplication_zero, LinearMap.zero_comp, add_zero]
  have hfst : Function.Surjective (LinearMap.fst K (∀ i, G (c i)) (∀ j, G (b j))) :=
    fun x => ⟨(x, 0), rfl⟩
  have hs := (cofactorMap_surjective _ (fun i =>
    quotientGradeMap_surjective G (planeSectionIdeal G H) (c i))).comp hfst
  rw [LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr hs)]
  rfl

/-- Choose the perturbations in the original graded ring using interpolation
on the plane chart, and obtain the expected bound on the actual residual
degree quotient. The dimension inputs are those of the modified relation
space and modified quotient computed in Proposition 4.2. -/
theorem exists_sectionDeformation_hilbert_le_of_plane_rank [Infinite K]
    [∀ i, FiniteDimensional K (G i)]
    (H : G 1) {d c : I → ℕ} {e b : J → ℕ} {t : ℕ}
    (f : ∀ i, G (d i)) (g : ∀ j, G (e j))
    (hf : ∀ i, d i + c i = t) (hg : ∀ j, e j + b j = t) :
    let hf' : ∀ i, d i + (1 + c i) = 1 + t := fun i => by rw [← hf i]; omega
    let hg' : ∀ j, (1 + e j) + b j = 1 + t := fun j => by rw [← hg j]; omega
    let modified := splitGradedMultiplication G f g hf hg
    let retained := retainedPlaneMultiplication G H f hf'
    let X := (lowerRelationRestriction modified (restrictLowerCofactors G H c b)).range
    let Z := planeSectionGrade G H (1 + t) ⧸ retained.range
    ∀ {r₁ r₂ v : ℤ},
      r₁ = v - (finrank K Z : ℤ) → v ≤ r₂ → v < (finrank K Z : ℤ) →
      finrank K (G t ⧸ modified.range) = r₁.toNat →
      finrank K X = (-r₁).toNat - (-r₂).toNat →
      (∃ uP : ∀ j, planeSectionGrade G H (1 + e j),
        letI := quotientGradedAlgebra G (planeSectionIdeal G H) (span_singleton_isHomogeneous G H)
        min (finrank K X) (finrank K Z) ≤ finrank K
          ((retained.range.mkQ.comp (gradedFamilyMultiplication (planeSectionGrade G H) uP hg')).domRestrict X).range) →
      ∃ u : ∀ j, G (1 + e j), ∀ᶠ (ε : K) in Filter.cofinite,
        finrank K (quotientGrade G (gradedFamilyIdeal G f ⊔ gradedFamilyIdeal G
          (fun j => gradedMultiply G H (e j) (g j) + ε • u j)) (1 + t)) ≤ v.toNat := by
  intro hf' hg' modified retained X Z r₁ r₂ v hr₁ hr₂ hv hCoker hX hPlaneRank
  let Q := planeSectionIdeal G H
  let hQ := span_singleton_isHomogeneous G H
  let P := planeSectionGrade G H
  let _ : GradedAlgebra P := quotientGradedAlgebra G Q hQ
  let _ : ∀ i : ℕ, FiniteDimensional K (P i) :=
    fun i => Module.Finite.of_surjective _ (quotientGradeMap_surjective G Q i)
  let q := retained.range.mkQ
  obtain ⟨uP, huP⟩ := hPlaneRank
  choose u hu using fun j => quotientGradeMap_surjective G Q (1 + e j) (uP j)
  let original := splitGradedMultiplication G f
    (fun j => gradedMultiply G H (e j) (g j)) hf' hg'
  let perturb := splitGradedMultiplication G (fun i => (0 : G (d i))) u hf' hg'
  let liftSource := planeSourceLift G H c b
  let liftTarget := gradedMultiply G H t
  let restrictLower := restrictLowerCofactors G H c b
  let restrictTarget := quotientGradeMap G Q (1 + t)
  let plane := q.comp restrictTarget
  let variation := q.comp (gradedFamilyMultiplication P uP hg')
  have hcomm : original.comp liftSource = liftTarget.comp modified :=
    splitGradedMultiplication_planeSourceLift G H f g hf hg
  have himage : original.range.map restrictTarget = retained.range :=
    specialized_image_on_plane G H f g hf' hg'
  have hker : plane.ker = liftTarget.range ⊔ original.range := by
    change (retained.range.mkQ.comp (quotientGradeMap G Q (1 + t))).ker = _
    rw [← himage]
    exact ker_planeQuotient_projection G H t original.range
  have hvar : plane.comp (perturb.comp liftSource) = variation.comp restrictLower := by
    have hp : restrictTarget.comp perturb =
        (gradedFamilyMultiplication P uP hg').comp (restrictLowerCofactors G H (fun i => 1 + c i) b) := by
      unfold restrictTarget perturb
      rw [quotientGradeMap_comp_splitGradedMultiplication G Q hQ]
      simp only [map_zero, gradedFamilyMultiplication_zero, LinearMap.zero_comp, zero_add, hu]
      rfl
    apply LinearMap.ext
    intro x
    exact congrArg q (LinearMap.congr_fun hp (liftSource x))
  refine ⟨u, ?_⟩
  have hmax := huP
  change min (finrank K (lowerRelationRestriction modified restrictLower).range) (finrank K Z) ≤
    finrank K (planeVariationMap modified restrictLower variation).range at hmax
  filter_upwards [eventually_planeDeformation_expected_coker_le modified original perturb
    liftSource liftTarget restrictLower plane variation hcomm
    (by rw [hker]; exact le_sup_right) (le_of_eq hker) hvar
    hr₁ hr₂ hv rfl hCoker hX hmax] with ε hε
  have hmap : splitGradedMultiplication G f
      (fun j => gradedMultiply G H (e j) (g j) + ε • u j) hf' hg' =
      original + ε • perturb := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    simp [original, perturb, splitGradedMultiplication_val, add_mul,
      Finset.sum_add_distrib, Finset.smul_sum, add_assoc]
  rw [← finrank_coker_splitGradedMultiplication_eq G f
    (fun j => gradedMultiply G H (e j) (g j) + ε • u j) hf' hg', hmap]
  exact hε

/-- For the full-interpolation cases the plane rank provider is supplied by
the actual finite chart, in every multiplier degree that reaches its length. -/
theorem exists_sectionDeformation_expected_hilbert_le [Infinite K]
    [∀ i, FiniteDimensional K (G i)]
    (H : G 1) {d c : I → ℕ} {e b : J → ℕ} {s t : ℕ}
    (f : ∀ i, G (d i)) (g : ∀ j, G (e j))
    (hf : ∀ i, d i + c i = t) (hg : ∀ j, e j + b j = t)
    {L : A ⧸ planeSectionIdeal G H} (hL : L ∈ planeSectionGrade G H 1)
    (hreg : L ∈ nonZeroDivisors (A ⧸ planeSectionIdeal G H))
    (hField : letI := quotientGradedAlgebra G (planeSectionIdeal G H) (span_singleton_isHomogeneous G H)
      IsField (Away (planeSectionGrade G H) L))
    (stable : ∀ i : ℕ, s < i → reductionMap (planeSectionGrade G H) L i = 0)
    (ht : s ≤ 1 + t) (hdeg : ∀ j, s ≤ 1 + e j) :
    let hf' : ∀ i, d i + (1 + c i) = 1 + t := fun i => by rw [← hf i]; omega
    let modified := splitGradedMultiplication G f g hf hg
    let retained := retainedPlaneMultiplication G H f hf'
    let X := (lowerRelationRestriction modified (restrictLowerCofactors G H c b)).range
    let Z := planeSectionGrade G H (1 + t) ⧸ retained.range
    ∀ {r₁ r₂ v : ℤ},
      r₁ = v - (finrank K Z : ℤ) → v ≤ r₂ → v < (finrank K Z : ℤ) →
      finrank K (G t ⧸ modified.range) = r₁.toNat →
      finrank K X = (-r₁).toNat - (-r₂).toNat →
      ∃ u : ∀ j, G (1 + e j), ∀ᶠ (ε : K) in Filter.cofinite,
        finrank K (quotientGrade G (gradedFamilyIdeal G f ⊔ gradedFamilyIdeal G
          (fun j => gradedMultiply G H (e j) (g j) + ε • u j)) (1 + t)) ≤ v.toNat := by
  intro hf' modified retained X Z r₁ r₂ v hr₁ hr₂ hv hCoker hX
  let Q := planeSectionIdeal G H
  let P := planeSectionGrade G H
  let _ : GradedAlgebra P := quotientGradedAlgebra G Q (span_singleton_isHomogeneous G H)
  let _ : ∀ i : ℕ, FiniteDimensional K (P i) :=
    fun i => Module.Finite.of_surjective _ (quotientGradeMap_surjective G Q i)
  let hg' : ∀ j, (1 + e j) + b j = 1 + t := fun j => by rw [← hg j]; omega
  apply exists_sectionDeformation_hilbert_le_of_plane_rank G H f g hf hg hr₁ hr₂ hv hCoker hX
  exact exists_gradedPlaneVariation_maximalRank P hL hreg hField stable ht hdeg hg' X
    retained.range.mkQ retained.range.mkQ_surjective

end FrobergFour.Mixed

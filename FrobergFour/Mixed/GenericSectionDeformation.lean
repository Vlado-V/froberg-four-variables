module

public import FrobergFour.Mixed.QuotientSpecialization
public import FrobergFour.Mixed.SectionDeformation

/-! From a plane rank witness in the quotient by the fixed equations to the
generic polynomial Hilbert bound for the full degree list. -/

@[expose] public section

namespace FrobergFourMixed

open FrobergFour.Mixed Module LinearMap MvPolynomial

attribute [local instance] MvPolynomial.gradedAlgebra

variable {K : Type*} [Field K] [CharZero K] {n p q r : ℕ}

/-- Specializing the two moving blocks in the actual fixed-prefix quotient
gives the mixed-degree generic Hilbert bound, from the plane rank estimate.
The fixed, retained, and lowered blocks have degrees `d`, `a`, and `e`;
the lower block acquires one degree upon multiplication by the plane equation. -/
theorem genericHilbertFunction_le_of_sectionDeformation
    {d : Fin p → ℕ} {a : Fin q → ℕ} {e : Fin r → ℕ} {c : Fin q → ℕ} {b : Fin r → ℕ}
    {t : ℕ} (fixed : ∀ i, Forms K n (d i)) :
    let I := degreeIdeal K n d fixed
    let G := quotientGrade (Forms K n) I
    let hI : I.IsHomogeneous (Forms K n) := by
      unfold I degreeIdeal
      apply Ideal.homogeneous_span
      rintro _ ⟨i, rfl⟩
      exact ⟨d i, (fixed i).property⟩
    letI := quotientGradedAlgebra (Forms K n) I hI
    ∀ (H : G 1) (f : ∀ i, G (a i)) (g : ∀ j, G (e j))
      (hf : ∀ i, a i + c i = t) (hg : ∀ j, e j + b j = t),
      let hf' : ∀ i, a i + (1 + c i) = 1 + t := fun i => by rw [← hf i]; omega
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
        genericHilbertFunction n (Fin.append d (Fin.append a (fun j => 1 + e j))) (1 + t) ≤ v.toNat := by
  intro I G hI H f g hf hg hf' hg' modified retained X Z r₁ r₂ v hr₁ hr₂ hv hCoker hX hRank
  let _ : GradedAlgebra G := quotientGradedAlgebra (Forms K n) I hI
  let _ : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  let _ : ∀ i, FiniteDimensional K (G i) := fun i => Module.Finite.of_surjective _
    (quotientGradeMap_surjective (Forms K n) I i)
  obtain ⟨u, hu⟩ := exists_sectionDeformation_hilbert_le_of_plane_rank G H f g hf hg
    hr₁ hr₂ hv hCoker hX hRank
  obtain ⟨ε, hε⟩ := hu.exists
  exact (genericHilbertFunction_le_quotient_specialization fixed f
    (fun j => gradedMultiply G H (e j) (g j) + ε • u j) (1 + t)).trans hε

end FrobergFourMixed

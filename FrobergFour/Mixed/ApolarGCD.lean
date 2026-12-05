module

public import FrobergFour.Mixed.Apolar
public import FrobergFour.Mixed.HomogeneousGCD

/-! Removing a homogeneous common factor of two annihilators. -/

@[expose] public section

namespace FrobergFour.Mixed

variable {K A : Type*} [CommRing K] [CommRing A] [Algebra K A]
  [IsDomain A] [UniqueFactorizationMonoid A]
  (grade : ℕ → Submodule K A) [GradedAlgebra grade]

/-- If a homogeneous annihilator `D` is not divisible by a minimal-degree
annihilator `Y`, their gcd can be removed by contracting the functional.
The residual annihilators are relatively prime and the first still has
minimal degree. -/
theorem exists_apolar_coprime_factors {t j e : ℕ}
    (φ : Module.Dual K (grade t)) (Y : grade j) (D : grade e)
    (h₀ : ∀ a : A, a ∈ grade 0 → a ≠ 0 → IsUnit a)
    (hY : (Y : A) ∈ apolarIdeal (extendGradedFunctional grade φ))
    (hD : (D : A) ∈ apolarIdeal (extendGradedFunctional grade φ))
    (hY₀ : (Y : A) ≠ 0) (hnd : ¬ (Y : A) ∣ (D : A)) (hjt : j ≤ t)
    (hmin : ∀ i < j, ∀ a : A, a ∈ grade i →
      a ∈ apolarIdeal (extendGradedFunctional grade φ) → a = 0) :
    ∃ (k : ℕ) (g : grade k) (Y' : grade (j - k)) (D' : grade (e - k)),
      k < j ∧ k ≤ e ∧ (g : A) ≠ 0 ∧
      (Y : A) = (g : A) * (Y' : A) ∧ (D : A) = (g : A) * (D' : A) ∧
      IsRelPrime (Y' : A) (D' : A) ∧
      let ψ := contractGradedFunctional grade φ g
      ψ ≠ 0 ∧
      (Y' : A) ∈ apolarIdeal (extendGradedFunctional grade ψ) ∧
      (D' : A) ∈ apolarIdeal (extendGradedFunctional grade ψ) ∧
      (∀ i < j - k, ∀ a : A, a ∈ grade i →
        a ∈ apolarIdeal (extendGradedFunctional grade ψ) → a = 0) := by
  have hD₀ : (D : A) ≠ 0 := fun h => hnd (h ▸ dvd_zero _)
  obtain ⟨g, Y', D', k, hg₀, _, hke, hg, hY', hD', eY, eD, hrel⟩ :=
    exists_homogeneous_gcd grade Y.property D.property hY₀ hD₀
  have hkj := homogeneous_common_factor_degree_lt grade h₀ hY₀ hnd hY' eY eD
  have hkt := (Nat.le_of_lt hkj).trans hjt
  let g' : grade k := ⟨g, hg⟩
  have htransfer := apolar_contraction_minimum_lower_bound grade φ g' hg₀ hkj hjt hmin
  refine ⟨k, g', ⟨Y', hY'⟩, ⟨D', hD'⟩, hkj, hke, hg₀, eY, eD, hrel,
    htransfer.1, ?_, ?_, htransfer.2⟩
  · apply (mem_apolarIdeal_contractGradedFunctional_iff grade φ g' hkt Y').mpr
    exact eY ▸ hY
  · apply (mem_apolarIdeal_contractGradedFunctional_iff grade φ g' hkt D').mpr
    exact eD ▸ hD

end FrobergFour.Mixed

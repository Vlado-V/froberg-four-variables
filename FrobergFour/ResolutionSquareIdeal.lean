module

public import FrobergFour.ResolutionSquareComplex
public import Mathlib.Data.Matrix.Basis

/-! # The square-complex augmentation has image equal to the actual ideal square -/

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace FrobergFour.Resolution

open Matrix Function
open scoped Matrix Pointwise BigOperators

variable {R : Type*} [CommRing R] {n : ℕ}

def coordinateIdeal (p : Fin (n+1) → R) : Ideal R := Ideal.span (Set.range p)

theorem squareAugmentation_mem_idealSquare (p : Fin (n+1) → R)
    (S : symmetricMatrices R (n+1)) : squareAugmentation p S ∈ (coordinateIdeal p)^2 := by
  change (∑ i, p i * ∑ j, (S : Matrix _ _ R) i j * p j) ∈ (coordinateIdeal p)^2
  apply Ideal.sum_mem
  intro i _
  rw [Finset.mul_sum]
  apply Ideal.sum_mem
  intro j _
  have hprod : p i * p j ∈ (coordinateIdeal p)^2 := by
    simpa only [pow_two, coordinateIdeal] using Ideal.mul_mem_mul
      (Ideal.subset_span (Set.mem_range_self i)) (Ideal.subset_span (Set.mem_range_self j))
  have hh := (coordinateIdeal p ^ 2).mul_mem_left ((S : Matrix _ _ R) i j) hprod
  convert hh using 1
  ring

theorem squareAugmentation_range (p : Fin (n+1) → R) (c : R) (hc : c+c=1) :
    LinearMap.range (squareAugmentation p) = (coordinateIdeal p)^2 := by
  apply le_antisymm
  · rintro _ ⟨S,rfl⟩
    exact squareAugmentation_mem_idealSquare p S
  · change (Ideal.span (Set.range p))^2 ≤ LinearMap.range (squareAugmentation p)
    rw [pow_two, Ideal.span_mul_span]
    apply Ideal.span_le.mpr
    rintro _ ⟨a,⟨i,rfl⟩,b,⟨j,rfl⟩,rfl⟩
    let S : Matrix (Fin (n+1)) (Fin (n+1)) R :=
      c • (Matrix.single i j 1 + Matrix.single j i 1)
    have hS : Sᵀ = S := by
      dsimp [S]
      rw [transpose_add, transpose_single, transpose_single]
      module
    refine ⟨⟨S,hS⟩, ?_⟩
    change p ⬝ᵥ (S *ᵥ p) = p i * p j
    dsimp [S]
    simp only [smul_mulVec, add_mulVec, dotProduct_smul, dotProduct_add,
      single_mulVec_eq, one_mul, dotProduct_single_one, smul_eq_mul]
    linear_combination (p i * p j)*hc

def squareAugmentationToIdeal (p : Fin (n+1) → R) :
    symmetricMatrices R (n+1) →ₗ[R] ↥((coordinateIdeal p)^2 : Ideal R) :=
  (squareAugmentation p).codRestrict _ (squareAugmentation_mem_idealSquare p)

theorem squareAugmentationToIdeal_surjective (p : Fin (n+1) → R) (c : R) (hc : c+c=1) :
    Surjective (squareAugmentationToIdeal p) := by
  intro r
  have hr : (r : R) ∈ LinearMap.range (squareAugmentation p) := by
    rw [squareAugmentation_range p c hc]
    exact r.property
  obtain ⟨S,hS⟩ := hr
  exact ⟨S,Subtype.ext hS⟩

theorem squareMiddle_exact_toIdeal
    (M : Matrix (Fin (n+1)) (Fin (n+1)) R) (p : Fin (n+1) → R) (hM : Mᵀ = -M)
    (hex : Exact (squareMiddleMap M hM) (squareAugmentation p)) :
    Exact (squareMiddleMap M hM) (squareAugmentationToIdeal p) := by
  intro S
  constructor
  · intro hS
    exact (hex S).mp (congrArg Subtype.val hS)
  · intro hS
    apply Subtype.ext
    exact (hex S).mpr hS

end FrobergFour.Resolution

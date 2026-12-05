module

public import FrobergFour.ResolutionSquareExact
public import FrobergFour.PfaffianResolution

/-! # The actual square complex for maximal Pfaffians -/

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace FrobergFour.Resolution

open Matrix Function RingTheory.Sequence
open FrobergFour.Pfaffian FrobergFour.PfaffianHomotopy
open FrobergFour.PfaffianResolution
open scoped Matrix Pointwise

variable (R : Type*) [CommRing R] [Algebra ℚ R]

/-- The actual maximal-Pfaffian ideal lies in the ideal of scalars with
explicit matrix homotopies. -/
theorem pfaffianIdeal_le_scalarHomotopyIdeal (m : ℕ)
    (M : Matrix (Fin (2*(m+1)+1)) (Fin (2*(m+1)+1)) R)
    (hM : ∀ i j, M i j = -M j i) :
    maximalPfaffianIdeal R (m+1) M ≤
      scalarHomotopyIdeal M (signedMaximalPfaffians R (m+1) M) := by
  apply Ideal.span_le.mpr
  rintro _ ⟨i,rfl⟩
  refine ⟨cofactorMatrix R m M i, Pi.single i 1, ?_,
    matrix_mul_cofactorMatrix R m M hM i, cofactorMatrix_mul_matrix R m M hM i⟩
  ext k j
  exact cofactorMatrix_skew R m M i j k

/-- The square complex for an odd alternating Pfaffian matrix is actually
exact, using regular triples in its Pfaffian ideal and its square. No
resolution theorem for the square is assumed. -/
theorem pfaffianSquare_complex_acyclic_of_regularTriples (m : ℕ)
    (M : Matrix (Fin (2*(m+1)+1)) (Fin (2*(m+1)+1)) R)
    (hM : ∀ i j, M i j = -M j i)
    {x y z a b c : R} (hreg : IsWeaklyRegular R [x,y,z])
    (hx : x ∈ maximalPfaffianIdeal R (m+1) M)
    (hy : y ∈ maximalPfaffianIdeal R (m+1) M)
    (hz : z ∈ maximalPfaffianIdeal R (m+1) M)
    (hreg₂ : IsWeaklyRegular R [a,b,c])
    (ha : a ∈ (maximalPfaffianIdeal R (m+1) M)^2)
    (hb : b ∈ (maximalPfaffianIdeal R (m+1) M)^2)
    (hc : c ∈ (maximalPfaffianIdeal R (m+1) M)^2) :
    Injective (squareRelationMap M) ∧
      Exact (squareRelationMap M)
        (squareMiddleMap M (by funext i j; exact hM j i)) ∧
      Exact (squareMiddleMap M (by funext i j; exact hM j i))
        (squareAugmentation (signedMaximalPfaffians R (m+1) M)) := by
  obtain ⟨hp, hupper, hlower⟩ := pfaffianComplex_acyclic_of_regularTriple_succ R m M hM hreg hx hy hz
  exact squareComplex_acyclic_of_regularTriple M (signedMaximalPfaffians R (m+1) M)
    (invNat R 2) (invNat_two_add R) (by funext i j; exact hM j i)
    (signedMaximalPfaffians_kernel R (m+1) M hM)
    (signedMaximalPfaffians_vecMul R (m+1) M hM)
    hp hupper hlower (pfaffianIdeal_le_scalarHomotopyIdeal R m M hM) hreg₂ ha hb hc

end FrobergFour.Resolution

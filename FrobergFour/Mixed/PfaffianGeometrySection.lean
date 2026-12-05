module

public import FrobergFour.Mixed.PfaffianGeometrySaturation
public import FrobergFour.Mixed.CoordinateSection
public import FrobergFour.Mixed.Multiplication
public import FrobergFour.RegularWitnessRegular

/-! A vanishing homogeneous degree on the reduced Pfaffian ideal certifies
regularity of the chart coordinate for the original ideal and its square. -/

@[expose] public section

noncomputable section

namespace FrobergFourMixed

open FrobergFour.PfaffianResolution FrobergFour.RegularWitness
open MvPolynomial

variable {K : Type*} [Field K] [CharZero K]

theorem coordinateSection_regular_pfaffian_and_square
    (d t : ℕ)
    (M : Matrix (Fin (2*(d+1)+1)) (Fin (2*(d+1)+1)) (Poly K 4))
    (hM : ∀ i j, M i j = -M j i)
    (hzero : hilbertFunction K 3
      (maximalPfaffianIdeal (Poly K 3) (d+1) (M.map (coordinateSection (K := K) 3))) t = 0) :
    ∀ q : Poly K 4,
      ((X 0 * q ∈ maximalPfaffianIdeal (Poly K 4) (d+1) M) →
        q ∈ maximalPfaffianIdeal (Poly K 4) (d+1) M) ∧
      ((X 0 * q ∈ (maximalPfaffianIdeal (Poly K 4) (d+1) M)^2) →
        q ∈ (maximalPfaffianIdeal (Poly K 4) (d+1) M)^2) := by
  let φ := (coordinateSection (K := K) 3).toRingHom
  let Q := maximalPfaffianIdeal (Poly K 3) (d+1) (M.map φ)
  have hφ : Function.Surjective φ := coordinateSection_surjective 3
  have hker : RingHom.ker φ = Ideal.span ({X 0} : Set (Poly K 4)) := coordinateSection_ker 3
  have hPowers (i : Fin 3) : X i ^ t ∈ Q :=
    (hilbertFunction_eq_zero_iff Q t).mp hzero ⟨_, isHomogeneous_X_pow _ _⟩
  have hSquares (i : Fin 3) : X i ^ (t + t) ∈ Q^2 := by
    rw [pow_add, pow_two]
    exact Ideal.mul_mem_mul (hPowers i) (hPowers i)
  have hreg := threeCoordinatePowers_isWeaklyRegular (K := K) t t t
  have hreg' := threeCoordinatePowers_isWeaklyRegular (K := K) (t + t) (t + t) (t + t)
  intro q
  exact ⟨maximalPfaffian_mem_of_hyperplane_mul φ hφ (X_ne_zero 0) hker (d+1) M hM
        hreg (hPowers 0) (hPowers 1) (hPowers 2),
    maximalPfaffianSquare_mem_of_hyperplane_mul φ hφ (X_ne_zero 0) hker d M hM
      hreg (hPowers 0) (hPowers 1) (hPowers 2)
      hreg' (hSquares 0) (hSquares 1) (hSquares 2)⟩

end FrobergFourMixed

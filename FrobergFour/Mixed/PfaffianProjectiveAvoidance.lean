module

public import FrobergFour.Mixed.PfaffianPivotCoefficients
public import FrobergFour.Mixed.FullPfaffianNoInfinity
public import FrobergFour.Mixed.SignedPfaffianNoInfinity

/-! The generic ternary restrictions have no common projective Pfaffian zero. -/

@[expose] public section

noncomputable section

namespace FrobergFourMixed

open MvPolynomial Matrix FrobergFour.Incidence FrobergFour.Incidence.GenericRank FrobergFour.Pfaffian

variable {K E : Type*} [Field K] [CharZero K] [Field E] [CharZero E] [Algebra K E]

/-- At each normalized projective point, the restricted full alternating
matrix has three independent parameters normal to its forbidden rank locus. -/
theorem weightedFullPfaffians_no_projective_zero (m : ℕ) (d : Upper (2*m+3) → ℕ)
    (c : WeightedCoefficientIndex 3 d → K) (hc : AlgebraicIndependent ℚ c)
    (p : Fin 3) (z : Fin 3 → E) (hz : z p = 1) :
    ¬ ∀ i, signedMaximalPfaffians E (m+1)
      ((alternatingFromUpper (2*m+3) (weightedEntry d c)).map (aeval z).toRingHom) i = 0 := by
  let cE := (algebraMap K E) ∘ c
  have hcE : AlgebraicIndependent ℚ cE :=
    hc.map' (f := IsScalarTower.toAlgHom ℚ K E) (algebraMap K E).injective
  let tail := pivotTail (K := ℚ) d p cE
  let a := pivotConstants d p cE
  have hmap : (alternatingFromUpper (2*m+3) (weightedEntry d c)).map (aeval z).toRingHom =
      weightedAlternatingValue (2*m+3) tail a (z ∘ p.succAbove) := by
    rw [map_alternatingFromUpper, weightedAlternatingValue]
    congr 1
    funext i
    change aeval z (weightedEntry d c i) = a i + aeval (z ∘ p.succAbove) (tail i)
    rw [aeval_weightedEntry_extend]
    exact aeval_weightedEntry_at_pivot d p cE i z hz
  rw [hmap]
  exact weightedAlternatingValue_not_all_pfaffians_zero_of_card_lt_three (by simp) m tail a
    (pivotConstants_algebraicIndependent d p cE hcE) (z ∘ p.succAbove)

/-- The signed layout admits the same dehomogenization with independent
coefficients on its retained and cross blocks. -/
theorem weightedSignedPfaffians_no_projective_zero (m : ℕ) (d : SignedValueIndex m → ℕ)
    (c : WeightedCoefficientIndex 3 d → K) (hc : AlgebraicIndependent ℚ c)
    (p : Fin 3) (z : Fin 3 → E) (hz : z p = 1) :
    ¬ ∀ i, signedMaximalPfaffians E (m+1)
      ((signedMatrix m (weightedEntry d c)).map (aeval z).toRingHom) i = 0 := by
  let cE := (algebraMap K E) ∘ c
  have hcE : AlgebraicIndependent ℚ cE :=
    hc.map' (f := IsScalarTower.toAlgHom ℚ K E) (algebraMap K E).injective
  let tail := pivotTail (K := ℚ) d p cE
  let a := pivotConstants d p cE
  have hmap : (signedMatrix m (weightedEntry d c)).map (aeval z).toRingHom =
      signedMatrix m (fun i => a i + aeval (z ∘ p.succAbove) (tail i)) := by
    rw [map_signedMatrix]
    congr 1
    funext i
    change aeval z (weightedEntry d c i) = a i + aeval (z ∘ p.succAbove) (tail i)
    rw [aeval_weightedEntry_extend]
    exact aeval_weightedEntry_at_pivot d p cE i z hz
  rw [hmap]
  exact weightedSignedValue_no_common_zero m tail a
    (pivotConstants_algebraicIndependent d p cE hcE) (z ∘ p.succAbove) (by simp)

/-- Use the actual hyperplane restriction of the full four-variable matrix. -/
theorem coordinateSection_fullPfaffians_no_projective_zero (m : ℕ) (d : Upper (2*m+3) → ℕ)
    (c : WeightedCoefficientIndex 4 d → K) (hc : AlgebraicIndependent ℚ c)
    (p : Fin 3) (z : Fin 3 → E) (hz : z p = 1) :
    ¬ ∀ i, signedMaximalPfaffians E (m+1)
      (((alternatingFromUpper (2*m+3) (weightedEntry d c)).map (coordinateSection 3).toRingHom).map
        (aeval z).toRingHom) i = 0 := by
  rw [map_alternatingFromUpper]
  change ¬ ∀ i, signedMaximalPfaffians E (m+1)
    ((alternatingFromUpper (2*m+3) (fun j => coordinateSection 3 (weightedEntry d c j))).map
      (aeval z).toRingHom) i = 0
  simp_rw [coordinateSection_weightedEntry]
  exact weightedFullPfaffians_no_projective_zero m d _
    (hc.comp _ (coordinateWeightedCoefficientIndex d).injective) p z hz

/-- Use the actual hyperplane restriction of the signed four-variable matrix. -/
theorem coordinateSection_signedPfaffians_no_projective_zero (m : ℕ) (d : SignedValueIndex m → ℕ)
    (c : WeightedCoefficientIndex 4 d → K) (hc : AlgebraicIndependent ℚ c)
    (p : Fin 3) (z : Fin 3 → E) (hz : z p = 1) :
    ¬ ∀ i, signedMaximalPfaffians E (m+1)
      (((signedMatrix m (weightedEntry d c)).map (coordinateSection 3).toRingHom).map
        (aeval z).toRingHom) i = 0 := by
  rw [map_signedMatrix]
  change ¬ ∀ i, signedMaximalPfaffians E (m+1)
    ((signedMatrix m (fun j => coordinateSection 3 (weightedEntry d c j))).map
      (aeval z).toRingHom) i = 0
  simp_rw [coordinateSection_weightedEntry]
  exact weightedSignedPfaffians_no_projective_zero m d _
    (hc.comp _ (coordinateWeightedCoefficientIndex d).injective) p z hz

end FrobergFourMixed

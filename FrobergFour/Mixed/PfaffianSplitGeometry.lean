module

public import FrobergFour.Mixed.PfaffianWeightedAffine
public import FrobergFour.Mixed.PfaffianProjectiveAvoidance
public import FrobergFour.Mixed.PfaffianChartFiniteness
public import FrobergFour.Mixed.PfaffianGeometryRegularTriples

/-! The actual homogeneous coefficient families have a finite hyperplane
section and an affine point field over the same split coefficient field. -/

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace FrobergFourMixed

open Matrix MvPolynomial
open FrobergFour.Incidence.GenericRank FrobergFour.Pfaffian
open FrobergFour.PfaffianHomotopy FrobergFour.PfaffianResolution

universe u

variable {F : Type u} [Field F] [CharZero F]

set_option maxHeartbeats 600000 in
/-- A normalized projective avoidance statement supplies both geometric
inputs to the middle-degree theorem as soon as the finite nonempty affine
chart is a field. -/
theorem pfaffianChart_geometry_of_no_projective_zero {m : ℕ}
    (B : Matrix (OddIndex (m+1)) (OddIndex (m+1)) (Poly F 4))
    (hB : ∀ i j, B i j = -B j i)
    (e : OddIndex (m+1) → ℕ) (he : ∀ i, 0 < e i)
    (hp : ∀ i, (signedMaximalPfaffians (Poly F 4) (m+1) B i).IsHomogeneous (e i))
    (hpoint : ∀ (E : Type u) [Field E] [Algebra F E] [CharZero E] (j : Fin 3) (a : Fin 3 → E),
      a j = 1 → ¬ ∀ i, signedMaximalPfaffians E (m+1)
        ((B.map (coordinateSection 3).toRingHom).map (aeval a).toRingHom) i = 0)
    (hfield :
      let A := Poly F 3 ⧸ (maximalPfaffianIdeal (Poly F 4) (m+1) B).map
        (coordinateAtOne 3).toRingHom
      Module.Finite F A → Nontrivial A → IsField A) :
    (∃ t : ℕ, 0 < t ∧ hilbertFunction F 3
      (maximalPfaffianIdeal (Poly F 3) (m+1) (B.map (coordinateSection 3))) t = 0) ∧
    IsField (Poly F 3 ⧸ (maximalPfaffianIdeal (Poly F 4) (m+1) B).map
      (coordinateAtOne 3).toRingHom) := by
  have hS : ∃ t : ℕ, 0 < t ∧ hilbertFunction F 3
      (maximalPfaffianIdeal (Poly F 3) (m+1) (B.map (coordinateSection 3))) t = 0 := by
    apply exists_coordinateSection_hilbert_zero_of_no_projective_zero (m+1) B hB e hp
    intro E _ _ _ j a ha hp'
    apply hpoint E j a ha
    let N : Matrix (OddIndex (m+1)) (OddIndex (m+1)) (Poly F 3) :=
      B.map (coordinateSection 3).toRingHom
    let ev : Poly F 3 →+* E := (aeval a).toRingHom
    have hsk (i j) : N i j = -N j i := by
      change coordinateSection 3 (B i j) = -coordinateSection 3 (B j i)
      rw [hB i j, map_neg]
    intro i
    change signedMaximalPfaffians E (m+1) (N.map ev) i = 0
    have hi : ev (signedMaximalPfaffians (Poly F 3) (m+1) N i) = 0 := hp' i
    have hmap : ev (signedMaximalPfaffians (Poly F 3) (m+1) N i) =
        signedMaximalPfaffians E (m+1) (N.map ev) i :=
      map_signedMaximalPfaffians (Poly F 3) ev (m+1) N hsk i
    rwa [← hmap]
  obtain ⟨t, ht, hz⟩ := hS
  obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht.ne'
  obtain ⟨_, _, _, hfinite, hnontrivial⟩ := pfaffian_chart_finite_nontrivial B hB e he hp hz
  exact ⟨⟨s+1, ht, hz⟩, hfield hfinite hnontrivial⟩

variable (K : Type*) [Field K] [CharZero K] {σ : Type*}

theorem fullSplitPivot_geometry (m : ℕ)
    (w : Upper (2*m+3) → ℕ) (emb : WeightedCoefficientIndex 4 w ↪ σ)
    (e : OddIndex (m+1) → ℕ) (he : ∀ i, 0 < e i) :
    let F := SplitPivotField K w emb
    let B := alternatingFromUpper (2*m+3) (weightedEntry w (splitPivotCoefficients K w emb))
    (∀ i, (signedMaximalPfaffians (Poly F 4) (m+1) B i).IsHomogeneous (e i)) →
    (∃ t : ℕ, 0 < t ∧ hilbertFunction F 3
      (maximalPfaffianIdeal (Poly F 3) (m+1) (B.map (coordinateSection 3))) t = 0) ∧
    IsField (Poly F 3 ⧸ (maximalPfaffianIdeal (Poly F 4) (m+1) B).map
      (coordinateAtOne 3).toRingHom) := by
  intro F B hp
  have hB (i j) : B i j = -B j i :=
    congrArg (fun M => M j i) (alternatingFromUpper_transpose _ _)
  refine pfaffianChart_geometry_of_no_projective_zero B hB e he hp ?_ ?_
  · intro E _ _ _ j a ha
    exact coordinateSection_fullPfaffians_no_projective_zero m w
      (splitPivotCoefficients K w emb) (splitPivotCoefficients_algebraicIndependent_rat K w emb) j a ha
  · exact fullSplitPivot_affine_isField K m w emb

theorem fullPositiveSplitPivot_geometry (order : ℕ) (horder : 0 < order)
    (w : Upper (2*order+1) → ℕ) (emb : WeightedCoefficientIndex 4 w ↪ σ)
    (e : OddIndex order → ℕ) (he : ∀ i, 0 < e i) :
    let F := SplitPivotField K w emb
    let B := alternatingFromUpper (2*order+1) (weightedEntry w (splitPivotCoefficients K w emb))
    (∀ i, (signedMaximalPfaffians (Poly F 4) order B i).IsHomogeneous (e i)) →
    (∃ t : ℕ, 0 < t ∧ hilbertFunction F 3
      (maximalPfaffianIdeal (Poly F 3) order (B.map (coordinateSection 3))) t = 0) ∧
    IsField (Poly F 3 ⧸ (maximalPfaffianIdeal (Poly F 4) order B).map
      (coordinateAtOne 3).toRingHom) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero horder.ne'
  exact fullSplitPivot_geometry K m w emb e he

theorem signedSplitPivot_geometry (m : ℕ)
    (w : SignedValueIndex m → ℕ) (emb : WeightedCoefficientIndex 4 w ↪ σ)
    (e : OddIndex (m+1) → ℕ) (he : ∀ i, 0 < e i) :
    let F := SplitPivotField K w emb
    let B := signedMatrix m (weightedEntry w (splitPivotCoefficients K w emb))
    (∀ i, (signedMaximalPfaffians (Poly F 4) (m+1) B i).IsHomogeneous (e i)) →
    (∃ t : ℕ, 0 < t ∧ hilbertFunction F 3
      (maximalPfaffianIdeal (Poly F 3) (m+1) (B.map (coordinateSection 3))) t = 0) ∧
    IsField (Poly F 3 ⧸ (maximalPfaffianIdeal (Poly F 4) (m+1) B).map
      (coordinateAtOne 3).toRingHom) := by
  intro F B hp
  have hB (i j) : B i j = -B j i :=
    congrArg (fun M => M j i) (signedMatrix_skew _ _)
  refine pfaffianChart_geometry_of_no_projective_zero B hB e he hp ?_ ?_
  · intro E _ _ _ j a ha
    exact coordinateSection_signedPfaffians_no_projective_zero m w
      (splitPivotCoefficients K w emb) (splitPivotCoefficients_algebraicIndependent_rat K w emb) j a ha
  · exact signedSplitPivot_affine_isField K m w emb

end FrobergFourMixed

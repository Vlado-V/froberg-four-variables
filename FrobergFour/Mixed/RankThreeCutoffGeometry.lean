module

public import FrobergFour.Mixed.RankThreeCutoffCharts
public import FrobergFour.Mixed.RankThreeCutoffPivot
public import FrobergFour.Mixed.RankThreeFamilyRank

/-! The generic rank-three section has a finite nonempty affine point field
and lacks points on the coordinate hyperplane. -/

@[expose] public section

noncomputable section

namespace FrobergFour.Mixed.RankThree

open FrobergFourMixed Matrix MvPolynomial
open FrobergFour.Pfaffian FrobergFour.PfaffianResolution
open scoped BigOperators

universe u

variable {b : ℕ}

private theorem universalBundleMap_has_normalizedShifts (N : ℕ) (e : Fin (b+3) → ℕ)
    (s : Fin b → ℕ) (σ : Type*) :
    MatrixHasShifts (universalBundleMap 4 N e s σ) (fun j => N - s j) (fun i => N - e i) :=
  CrossBlock.embeddedUniversalCross_hasShifts (v := 4)
    (a := fun j => N - s j) (b := fun i => N - e i)
    (fun x : BundleMapCoefficients 4 N e s => (Sum.inr (Sum.inl x) : BundleParameters 4 N e s σ))
    (bundleCoefficientMap 4 N e s σ)

/-- The rank-three kernel presentation satisfies the point geometry in
Proposition 4.1 for the generic weighted coefficient family. -/
theorem bundleFamily_chart_geometry (N : ℕ) (e : Fin (b+3) → ℕ) (s : Fin b → ℕ)
    (σ : Type u) (hN : 0 < N)
    (he : Monotone e) (hePos : ∀ i, 0 < e i) (heN : ∀ i, e i ≤ N) (hsN : ∀ j, s j ≤ N)
    (hspread : ∀ i j, s i ≤ s j + 1)
    (hdom : ∀ j, e ⟨j.val + 3, by omega⟩ ≤ s j)
    (hsum : (∑ i, e i) = (∑ j, s j) + 2 * N) :
    let L := BundleParameterField 4 N e s σ
    let S := sectionMatrix (universalSectionBivector 4 N e s σ) (universalBundleMap 4 N e s σ)
    (∃ t : ℕ, 0 < t ∧ hilbertFunction L 3
      (maximalPfaffianIdeal (Poly L 3) (b+1) (S.map (coordinateSection 3))) t = 0) ∧
    IsField (Poly L 3 ⧸ (maximalPfaffianIdeal (Poly L 4) (b+1) S).map
      (coordinateAtOne 3).toRingHom) := by
  let L := BundleParameterField 4 N e s σ
  let G := BundleBaseField 4 N e s σ
  let B := universalSectionBivector 4 N e s σ
  let A := universalBundleMap 4 N e s σ
  let M := bundleSectionCoefficientMatrix 4 N e s σ
  have hB (i j : Fin (b+3)) : B i j = -B j i :=
    congrArg (fun P : Matrix (Fin (b+3)) (Fin (b+3)) (Poly L 4) => P j i)
      (universalSectionBivector_skew 4 N e s σ)
  obtain ⟨p, hp⟩ := baseBundleMap_exists_pivot N e s σ he heN hsN hspread hdom hsum
  have hpL : (A.submatrix id (fun i => p.symm (.inl i))).det ≠ 0 := by
    intro h
    change ((universalBundleMap 4 N e s σ).submatrix id (fun i => p.symm (.inl i))).det = 0 at h
    rw [universalBundleMap_eq_map] at h
    let φ : Poly G 4 →+* Poly L 4 := MvPolynomial.map (algebraMap G L)
    change ((φ.mapMatrix
      ((baseBundleMap 4 N e s σ).submatrix id (fun i => p.symm (.inl i))))).det = 0 at h
    rw [← RingHom.map_det] at h
    apply hp
    exact (map_eq_zero_iff φ (MvPolynomial.map_injective _ (algebraMap G L).injective)).mp h
  have hR (P : Type u) [Field P] [Algebra G P] (z : Fin 4 → P) (j : Fin 4) (hz : z j = 1) :
      3 ≤ (M.map (aeval z : Poly G 4 →ₐ[G] P).toRingHom).rank := by
    let _ : CharZero P := charZero_of_injective_algebraMap (algebraMap G P).injective
    refine bundleSectionCoefficientMatrix_map_rank N e s σ (aeval z).toRingHom j
      ((aeval_X z j).trans hz) ?_
    exact (baseBundleMap_point_pivot N e s σ he heN hsN hspread hdom hsum j z hz).2.1
  let d := sectionGeneratorDegree N e s ∘ sectionIndex b
  have hd (i : OddIndex (b+1)) : 0 < d i := by
    change 0 < sectionGeneratorDegree N e s (sectionIndex b i)
    cases hi : sectionIndex b i with
    | inl k => exact hePos k
    | inr k => simpa [sectionGeneratorDegree] using (show 0 < 2*N - s k by have := hsN k; omega)
  have hdegree := sectionMaximalPfaffians_homogeneous N e s B A
    (universalSectionBivector_weighted 4 N e s σ heN) hB
    (universalBundleMap_hasShifts 4 N e s σ heN hsN)
    (fun i => (hsN i).trans (by omega)) hsum
  have honto := universalBundleMap_surjective N N e s σ (by omega) he heN hsN hspread hdom hsum
  exact generic_kernelSection_chart_geometry M (fun P _ _ p z hz => hR P z p hz) B A hB
    (sectionCoordinates_eq_sectionComponent 4 N e s σ p hpL) d hd hdegree
    (universalBundleMap_has_normalizedShifts N e s σ) honto (fun _ => Nat.sub_le _ _)

end FrobergFour.Mixed.RankThree

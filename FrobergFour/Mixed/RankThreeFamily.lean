module

public import FrobergFour.Mixed.RankThreeSection
public import FrobergFour.Mixed.PfaffianSignedCross
public import FrobergFour.Mixed.PfaffianPivotCoefficients
public import FrobergFour.IncidenceGenericRank
public import FrobergFour.Mixed.CurveCoefficientField
public import FrobergFour.Mixed.RankThreeGlobalSurjectivity

/-! The universal rank-three kernel presentation. Coefficients of the
defining matrix, a section, and the replacement generators live in
disjoint parts of one polynomial parameter ring. -/

@[expose] public section

noncomputable section

namespace FrobergFour.Mixed.RankThree

open FrobergFourMixed FrobergFour.Incidence.GenericRank FrobergFourMixed.PfaffianHomogeneity MvPolynomial Matrix
open scoped BigOperators

variable {b : ℕ}

/-- Coefficients of the defining map from the split source into the split
target. For a negative entry degree the coefficient index is empty. -/
abbrev BundleMapCoefficients (n N : ℕ) (e : Fin (b + 3) → ℕ) (s : Fin b → ℕ) :=
  CrossBlock.CrossCoeffIndex n (fun j => N - s j) (fun i => N - e i)

def sectionEntryDegree (N : ℕ) (e : Fin (b + 3) → ℕ) (ij : Upper (b + 3)) : ℕ :=
  2 * N - e ij.val.1 - e ij.val.2

abbrev KernelSectionCoefficients (n N : ℕ) (e : Fin (b + 3) → ℕ) :=
  WeightedCoefficientIndex n (sectionEntryDegree N e)

abbrev BundleParameters (n N : ℕ) (e : Fin (b + 3) → ℕ) (s : Fin b → ℕ) (σ : Type*) :=
  KernelSectionCoefficients n N e ⊕ (BundleMapCoefficients n N e s ⊕ σ)

abbrev BundleBaseField (n N : ℕ) (e : Fin (b + 3) → ℕ) (s : Fin b → ℕ) (σ : Type*) :=
  FractionRing (MvPolynomial (BundleMapCoefficients n N e s ⊕ σ) ℚ)

abbrev BundleParameterField (n N : ℕ) (e : Fin (b + 3) → ℕ) (s : Fin b → ℕ) (σ : Type*) :=
  FractionRing (MvPolynomial (KernelSectionCoefficients n N e) (BundleBaseField n N e s σ))

/-- Independent coefficients of the bundle and the section, in a tower in
which the bundle matrix is already defined over the lower field. -/
def bundleCoefficientMap (n N : ℕ) (e : Fin (b + 3) → ℕ) (s : Fin b → ℕ) (σ : Type*) :
    MvPolynomial (BundleParameters n N e s σ) ℚ →+* BundleParameterField n N e s σ :=
  (fractionRingSplit ℚ (KernelSectionCoefficients n N e) (BundleMapCoefficients n N e s ⊕ σ)).toRingHom.comp
    (algebraMap _ (FractionRing (MvPolynomial (BundleParameters n N e s σ) ℚ)))

theorem bundleCoefficientMap_injective (n N : ℕ) (e : Fin (b + 3) → ℕ) (s : Fin b → ℕ) (σ : Type*) :
    Function.Injective (bundleCoefficientMap n N e s σ) :=
  (fractionRingSplit ℚ (KernelSectionCoefficients n N e) (BundleMapCoefficients n N e s ⊕ σ)).injective.comp
    (IsFractionRing.injective _ _)

def baseBundleMap (n N : ℕ) (e : Fin (b + 3) → ℕ) (s : Fin b → ℕ) (σ : Type*) :
    Matrix (Fin b) (Fin (b + 3)) (Poly (BundleBaseField n N e s σ) n) :=
  (CrossBlock.embeddedUniversalCross Sum.inl).map
    (MvPolynomial.map (algebraMap (MvPolynomial (BundleMapCoefficients n N e s ⊕ σ) ℚ)
      (BundleBaseField n N e s σ)))

def universalBundleMap (n N : ℕ) (e : Fin (b + 3) → ℕ) (s : Fin b → ℕ) (σ : Type*) :
    Matrix (Fin b) (Fin (b + 3)) (Poly (BundleParameterField n N e s σ) n) :=
  (CrossBlock.embeddedUniversalCross (fun x => Sum.inr (Sum.inl x))).map
    (MvPolynomial.map (bundleCoefficientMap n N e s σ))

theorem universalBundleMap_eq_map (n N : ℕ) (e : Fin (b + 3) → ℕ) (s : Fin b → ℕ) (σ : Type*) :
    universalBundleMap n N e s σ =
      (baseBundleMap n N e s σ).map (MvPolynomial.map (algebraMap
        (BundleBaseField n N e s σ) (BundleParameterField n N e s σ))) := by
  let K := BundleBaseField n N e s σ
  let F := BundleParameterField n N e s σ
  let T := MvPolynomial (BundleMapCoefficients n N e s ⊕ σ) ℚ
  let ι : BundleMapCoefficients n N e s → BundleParameters n N e s σ :=
    fun i => .inr (.inl i)
  have hCoeff :
      (bundleCoefficientMap n N e s σ).comp (rename ι).toRingHom =
        (algebraMap K F).comp
          ((algebraMap T K).comp
            (rename (Sum.inl : BundleMapCoefficients n N e s → _)).toRingHom) := by
    apply MvPolynomial.ringHom_ext
    · intro z
      simp [bundleCoefficientMap, fractionRingSplit_algebraMap, K, F, T]
      exact (IsScalarTower.algebraMap_apply K (MvPolynomial (KernelSectionCoefficients n N e) K) F _).symm
    · intro i
      change bundleCoefficientMap n N e s σ (rename ι (X i)) =
        algebraMap K F (algebraMap T K (rename Sum.inl (X i)))
      rw [rename_X, rename_X]
      change fractionRingSplit ℚ (KernelSectionCoefficients n N e) (BundleMapCoefficients n N e s ⊕ σ)
        (algebraMap (MvPolynomial (BundleParameters n N e s σ) ℚ) _
          (X (Sum.inr (Sum.inl i)))) = _
      rw [fractionRingSplit_inr]
      exact (IsScalarTower.algebraMap_apply K (MvPolynomial (KernelSectionCoefficients n N e) K) F _).symm
  unfold universalBundleMap baseBundleMap
  rw [CrossBlock.embeddedUniversalCross_map, CrossBlock.embeddedUniversalCross_map]
  apply Matrix.ext
  intro j i
  simp only [Matrix.map_apply, MvPolynomial.map_map]
  rw [← hCoeff]

theorem universalBundleMap_hasShifts (n N : ℕ) (e : Fin (b + 3) → ℕ) (s : Fin b → ℕ)
    (σ : Type*) (he : ∀ i, e i ≤ N) (hs : ∀ j, s j ≤ N) :
    MatrixHasShifts (universalBundleMap n N e s σ).transpose e s := by
  have h := CrossBlock.embeddedUniversalCross_hasShifts
    (v := n) (a := fun j => N - s j) (b := fun i => N - e i)
    (fun x : BundleMapCoefficients n N e s => (Sum.inr (Sum.inl x) : BundleParameters n N e s σ))
    (bundleCoefficientMap n N e s σ)
  intro i j
  have hab : N - s j ≤ N - e i ↔ e i ≤ s j := by
    have := he i
    have := hs j
    omega
  have hd : N - e i - (N - s j) = s j - e i := by
    have := he i
    have := hs j
    omega
  simpa only [universalBundleMap, Matrix.transpose_apply, Multipliers, hab, hd] using h j i

def genericKernelSectionEntries (n N : ℕ) (e : Fin (b + 3) → ℕ) (s : Fin b → ℕ) (σ : Type*) :
    KernelSectionCoefficients n N e → BundleParameterField n N e s σ :=
  fun i => algebraMap (MvPolynomial (KernelSectionCoefficients n N e) (BundleBaseField n N e s σ)) _ (X i)

def universalSectionBivector (n N : ℕ) (e : Fin (b + 3) → ℕ) (s : Fin b → ℕ) (σ : Type*) :
    Matrix (Fin (b + 3)) (Fin (b + 3)) (Poly (BundleParameterField n N e s σ) n) :=
  alternatingFromUpper (b + 3) (weightedEntry (sectionEntryDegree N e)
    (genericKernelSectionEntries n N e s σ))

theorem universalSectionBivector_skew (n N : ℕ) (e : Fin (b + 3) → ℕ) (s : Fin b → ℕ)
    (σ : Type*) :
    (universalSectionBivector n N e s σ).transpose = -(universalSectionBivector n N e s σ) :=
  alternatingFromUpper_transpose _ _

theorem universalSectionBivector_weighted (n N : ℕ) (e : Fin (b + 3) → ℕ) (s : Fin b → ℕ)
    (σ : Type*) (he : ∀ i, e i ≤ N) (i j : Fin (b + 3)) :
    WeightedDegree 1 (universalSectionBivector n N e s σ i j)
      (((N : ℤ) - e i) + ((N : ℤ) - e j)) := by
  classical
  have hi := he i
  have hj := he j
  unfold universalSectionBivector alternatingFromUpper
  split_ifs with hij hji
  · refine Or.inr ⟨sectionEntryDegree N e ⟨(i, j), hij⟩,
      weightedEntry_isHomogeneous _ _ _, ?_⟩
    simp only [sectionEntryDegree]
    omega
  · refine Or.inr ⟨sectionEntryDegree N e ⟨(j, i), hji⟩,
      (weightedEntry_isHomogeneous _ _ _).neg, ?_⟩
    simp only [sectionEntryDegree]
    omega
  · exact Or.inl rfl

theorem baseBundleMap_surjective (N q : ℕ) (e : Fin (b + 3) → ℕ) (s : Fin b → ℕ)
    (σ : Type*) (hq : N ≤ q + 3) (he : Monotone e) (heN : ∀ i, e i ≤ N)
    (hsN : ∀ i, s i ≤ N) (hspread : ∀ i j, s i ≤ s j + 1)
    (hdom : ∀ j, e ⟨j.val + 3, by omega⟩ ≤ s j)
    (hsum : (∑ i, e i) = (∑ j, s j) + 2 * N) :
    Function.Surjective (shiftedMatrixMap (baseBundleMap 4 N e s σ)
      (fun i => N - s i) (fun j => N - e j) q) := by
  unfold baseBundleMap
  rw [CrossBlock.embeddedUniversalCross_map]
  exact FrobergFourMixed.RankThree.presentation_surjective_of_injective_in_degree
    b N q e s hq he heN hsN hspread hdom hsum _
    (by
      intro x y hxy
      apply MvPolynomial.rename_injective
        (Sum.inl : BundleMapCoefficients 4 N e s → BundleMapCoefficients 4 N e s ⊕ σ)
        Sum.inl_injective
      apply IsFractionRing.injective (MvPolynomial (BundleMapCoefficients 4 N e s ⊕ σ) ℚ)
        (BundleBaseField 4 N e s σ)
      exact hxy)

theorem universalBundleMap_surjective (N q : ℕ) (e : Fin (b + 3) → ℕ) (s : Fin b → ℕ)
    (σ : Type*) (hq : N ≤ q + 3) (he : Monotone e) (heN : ∀ i, e i ≤ N)
    (hsN : ∀ i, s i ≤ N) (hspread : ∀ i j, s i ≤ s j + 1)
    (hdom : ∀ j, e ⟨j.val + 3, by omega⟩ ≤ s j)
    (hsum : (∑ i, e i) = (∑ j, s j) + 2 * N) :
    Function.Surjective (shiftedMatrixMap (universalBundleMap 4 N e s σ)
      (fun i => N - s i) (fun j => N - e j) q) := by
  unfold universalBundleMap
  rw [CrossBlock.embeddedUniversalCross_map]
  exact FrobergFourMixed.RankThree.presentation_surjective_of_injective_in_degree
    b N q e s hq he heN hsN hspread hdom hsum _
    ((bundleCoefficientMap_injective _ _ _ _ _).comp
      (MvPolynomial.rename_injective _ (Sum.inr_injective.comp Sum.inl_injective)))

theorem baseBundleMap_has_normalizedShifts (n N : ℕ) (e : Fin (b + 3) → ℕ) (s : Fin b → ℕ)
    (σ : Type*) : MatrixHasShifts (baseBundleMap n N e s σ) (fun j => N - s j) (fun i => N - e i) :=
  CrossBlock.embeddedUniversalCross_hasShifts
    (Sum.inl : BundleMapCoefficients n N e s → BundleMapCoefficients n N e s ⊕ σ) _

theorem genericKernelSectionEntries_independent (n N : ℕ) (e : Fin (b + 3) → ℕ) (s : Fin b → ℕ)
    (σ : Type*) :
    AlgebraicIndependent (BundleBaseField n N e s σ) (genericKernelSectionEntries n N e s σ) :=
  (MvPolynomial.algebraicIndependent_X _ _).map'
    (f := IsScalarTower.toAlgHom (BundleBaseField n N e s σ)
      (MvPolynomial (KernelSectionCoefficients n N e) (BundleBaseField n N e s σ))
      (BundleParameterField n N e s σ)) (IsFractionRing.injective _ _)

end FrobergFour.Mixed.RankThree

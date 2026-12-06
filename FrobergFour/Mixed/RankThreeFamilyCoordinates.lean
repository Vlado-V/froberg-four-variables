module

public import FrobergFour.Mixed.RankThreeFamily
public import FrobergFour.Mixed.RankThreeSectionLinear
public import FrobergFour.Mixed.RankThreeGeometry
public import FrobergFour.Mixed.SignedCrossRank

/-! Express the generic kernel section as a linear combination over
the field of the bundle matrix. -/

@[expose] public section

noncomputable section
open scoped BigOperators

namespace FrobergFour.Mixed.RankThree

open FrobergFourMixed FrobergFour.Incidence.GenericRank MvPolynomial Matrix
open FrobergFour.Mixed.RankThreeGeometry

variable {b : ℕ}

def sectionCoefficientBivector {K : Type*} [Field K] (n N : ℕ)
    (e : Fin (b + 3) → ℕ) (ψ : KernelSectionCoefficients n N e) :
    sectionSkewSubmodule b (Poly K n) :=
  ⟨alternatingFromUpper (b + 3) fun ij =>
      if ij = ψ.1 then monomial (monomialExponent n _ ψ.2) 1 else 0,
    alternatingFromUpper_transpose _ _⟩

theorem sum_sectionCoefficientBivector {K : Type*} [Field K] (n N : ℕ)
    (e : Fin (b + 3) → ℕ) (a : KernelSectionCoefficients n N e → K) :
    (∑ ψ, C (σ := Fin n) (a ψ) • sectionCoefficientBivector n N e ψ).val =
      alternatingFromUpper (b + 3) (weightedEntry (sectionEntryDegree N e) a) := by
  classical
  have upperSum (ij : Upper (b + 3)) :
      (∑ ψ : KernelSectionCoefficients n N e, C (σ := Fin n) (a ψ) *
        (if ij = ψ.1 then monomial (monomialExponent n _ ψ.2) 1 else 0)) =
        weightedEntry (sectionEntryDegree N e) a ij := by
    rw [Fintype.sum_sigma]
    rw [Finset.sum_eq_single ij]
    · simp [weightedEntry, C_mul_monomial]
    · intro kl _ hkl
      simp [Ne.symm hkl]
    · simp
  apply Matrix.ext
  intro i j
  rw [Submodule.coe_sum]
  simp only [Matrix.sum_apply, Submodule.coe_smul, Matrix.smul_apply, smul_eq_mul]
  rcases lt_trichotomy i j with hij | rfl | hji
  · simpa [sectionCoefficientBivector, alternatingFromUpper, hij] using
      upperSum ⟨(i, j), hij⟩
  · simp [sectionCoefficientBivector, alternatingFromUpper]
  · simpa [sectionCoefficientBivector, alternatingFromUpper, hji,
      not_lt_of_gt hji, mul_neg, Finset.sum_neg_distrib] using
      congrArg Neg.neg (upperSum ⟨(j, i), hji⟩)

theorem map_sectionCoefficientBivector {K L : Type*} [Field K] [Field L] (φ : K →+* L)
    (n N : ℕ) (e : Fin (b + 3) → ℕ) (ψ : KernelSectionCoefficients n N e) :
    (sectionCoefficientBivector (K := K) n N e ψ).val.map (MvPolynomial.map φ) =
      (sectionCoefficientBivector (K := L) n N e ψ).val := by
  classical
  rw [sectionCoefficientBivector, sectionCoefficientBivector, map_alternatingFromUpper]
  dsimp only
  apply congrArg (alternatingFromUpper (b + 3) (E := Poly L n))
  funext ij
  by_cases h : ij = ψ.1 <;> simp [h, map_monomial]

/-- The section coordinate map applied to each single coefficient basis
vector defines its coefficient matrix over the smaller field. -/
def bundleSectionCoefficientMatrix (n N : ℕ) (e : Fin (b + 3) → ℕ)
    (s : Fin b → ℕ) (σ : Type*) :
    Matrix (Fin (b + 3)) (KernelSectionCoefficients n N e) (Poly (BundleBaseField n N e s σ) n) :=
  fun i ψ => sectionCoordinates (sectionCoefficientBivector n N e ψ).val
    (baseBundleMap n N e s σ) i

/-- The existence of a rational pivot is sufficient for the global polynomial
section coordinates to be linear in the independent section coefficients. -/
theorem sectionCoordinates_eq_sectionComponent
    (n N : ℕ) (e : Fin (b + 3) → ℕ) (s : Fin b → ℕ) (σ : Type*)
    (p : Fin (b + 3) ≃ Fin b ⊕ Fin 3)
    (hp : ((universalBundleMap n N e s σ).submatrix id (fun k => p.symm (.inl k))).det ≠ 0)
    (i : Fin (b + 3)) :
    sectionCoordinates (universalSectionBivector n N e s σ) (universalBundleMap n N e s σ) i =
      sectionComponent (bundleSectionCoefficientMatrix n N e s σ)
        (genericKernelSectionEntries n N e s σ) i := by
  classical
  let A := universalBundleMap n N e s σ
  let L := sectionCoordinatesLinearMapOfDet A p hp
  let a := genericKernelSectionEntries n N e s σ
  let S : sectionSkewSubmodule b (Poly (BundleParameterField n N e s σ) n) :=
    ⟨universalSectionBivector n N e s σ, universalSectionBivector_skew n N e s σ⟩
  have hSumSkew : (∑ ψ, C (σ := Fin n) (a ψ) • sectionCoefficientBivector n N e ψ) = S := by
    apply Subtype.ext
    exact sum_sectionCoefficientBivector n N e a
  have hsum := congrArg L hSumSkew
  rw [map_sum] at hsum
  simp_rw [map_smul] at hsum
  change L S i = _
  rw [← congrFun hsum i]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, L, sectionCoordinatesLinearMapOfDet_apply,
    sectionComponent, bundleSectionCoefficientMatrix]
  apply Finset.sum_congr rfl
  intro ψ _
  rw [mul_comm]
  congr 1
  let φ := (MvPolynomial.map (σ := Fin n) (algebraMap (BundleBaseField n N e s σ)
    (BundleParameterField n N e s σ)))
  have hsk (i j : Fin (b + 3)) :
      (sectionCoefficientBivector (K := BundleBaseField n N e s σ) n N e ψ).val i j =
        -(sectionCoefficientBivector (K := BundleBaseField n N e s σ) n N e ψ).val j i :=
    congrArg (fun M : Matrix (Fin (b + 3)) (Fin (b + 3)) (Poly (BundleBaseField n N e s σ) n) =>
      M j i) (sectionCoefficientBivector n N e ψ).property
  change _ = φ _
  rw [map_sectionCoordinates φ _ _ hsk]
  dsimp only [φ]
  rw [map_sectionCoefficientBivector, ← universalBundleMap_eq_map]

end FrobergFour.Mixed.RankThree

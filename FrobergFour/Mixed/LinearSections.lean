module

public import FrobergFour.Mixed.CoefficientMatrix
public import FrobergFour.Mixed.GenericHilbert
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-! Pulling back a rational coefficient open through restriction to a
general linear subspace. The parameters consist of the coefficients of the
ambient forms and the entries of the linear embedding. -/

@[expose] public section

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000

namespace FrobergFourMixed

open MvPolynomial Matrix
open scoped BigOperators

universe u

variable {m n r : ℕ}

def linearCoordinate {R : Type*} [CommSemiring R]
    (L : Matrix (Fin n) (Fin m) R) (i : Fin n) : MvPolynomial (Fin m) R :=
  ∑ j, C (L i j) * X j

/-- Pullback of a polynomial along a linear map with matrix `L`. -/
def linearRestriction {R : Type*} [CommSemiring R] (L : Matrix (Fin n) (Fin m) R) :
    MvPolynomial (Fin n) R →ₐ[R] MvPolynomial (Fin m) R :=
  aeval (linearCoordinate L)

@[simp]
theorem linearRestriction_X {R : Type*} [CommSemiring R]
    (L : Matrix (Fin n) (Fin m) R) (i : Fin n) :
    linearRestriction L (X i) = linearCoordinate L i :=
  aeval_X (linearCoordinate L) i

theorem linearRestriction_eval {R : Type*} [CommSemiring R]
    (L : Matrix (Fin n) (Fin m) R) (x : Fin m → R) (p : MvPolynomial (Fin n) R) :
    eval x (linearRestriction L p) = eval (L *ᵥ x) p := by
  have h : (eval x).comp (linearRestriction L).toRingHom = eval (L *ᵥ x) := by
    apply MvPolynomial.ringHom_ext
    · intro q
      simp [linearRestriction]
    · intro i
      simp [linearCoordinate, mulVec, dotProduct]
  exact RingHom.congr_fun h p

theorem linearRestriction_isHomogeneous {R : Type*} [CommSemiring R]
    (L : Matrix (Fin n) (Fin m) R) {d : ℕ} {p : MvPolynomial (Fin n) R}
    (hp : p.IsHomogeneous d) : (linearRestriction L p).IsHomogeneous d := by
  unfold linearRestriction
  have h (i : Fin n) : (linearCoordinate L i).IsHomogeneous 1 := by
    apply MvPolynomial.IsHomogeneous.sum
    intro j _
    exact (isHomogeneous_X R j).C_mul (L i j)
  simpa using hp.aeval (n := 1) (linearCoordinate L) h

def restrictForms {K : Type*} [Field K] (L : Matrix (Fin n) (Fin m) K) (d : ℕ) :
    Forms K n d →ₗ[K] Forms K m d :=
  ((linearRestriction L).toLinearMap.comp (Forms K n d).subtype).codRestrict _
    fun p => linearRestriction_isHomogeneous L p.property

@[simp]
theorem restrictForms_val {K : Type*} [Field K] (L : Matrix (Fin n) (Fin m) K)
    (d : ℕ) (p : Forms K n d) :
    (restrictForms L d p).val = linearRestriction L p.val := rfl

theorem map_linearRestriction {R S : Type*} [CommSemiring R] [CommSemiring S]
    (φ : R →+* S) (L : Matrix (Fin n) (Fin m) R) (p : MvPolynomial (Fin n) R) :
    map φ (linearRestriction L p) = linearRestriction (L.map φ) (map φ p) := by
  have h : (map φ).comp (linearRestriction L).toRingHom =
      (linearRestriction (L.map φ)).toRingHom.comp (map φ) := by
    apply MvPolynomial.ringHom_ext
    · intro q
      simp [linearRestriction]
    · intro i
      change map φ (linearRestriction L (X i)) =
        linearRestriction (L.map φ) (map φ (X i))
      simp only [linearRestriction_X, MvPolynomial.map_X, linearCoordinate, map_sum,
        map_mul, MvPolynomial.map_C, Matrix.map_apply]
  exact RingHom.congr_fun h p

/-- The standard embedding as the first `m` coordinates. -/
def coordinateInclusion {R : Type*} [Semiring R] (hm : m ≤ n) :
    Matrix (Fin n) (Fin m) R :=
  fun i j => if i = Fin.castLE hm j then 1 else 0

theorem linearRestriction_rename {R : Type*} [CommSemiring R] (hm : m ≤ n)
    (p : MvPolynomial (Fin m) R) :
    linearRestriction (coordinateInclusion hm) (rename (Fin.castLE hm) p) = p := by
  have h : (linearRestriction (R := R) (coordinateInclusion hm)).comp (rename (Fin.castLE hm)) =
    AlgHom.id R (MvPolynomial (Fin m) R) := by
    ext j
    simp [linearCoordinate, coordinateInclusion]
  exact DFunLike.congr_fun h p

theorem restrictForms_coordinateInclusion_surjective {K : Type*} [Field K]
    (hm : m ≤ n) (d : ℕ) :
    Function.Surjective (restrictForms (K := K) (coordinateInclusion hm) d) := by
  intro p
  refine ⟨⟨rename (Fin.castLE hm) p.val, p.property.rename_isHomogeneous⟩, Subtype.ext ?_⟩
  exact linearRestriction_rename hm p.val

/-- Joint parameters for the defining forms and the linear embedding. -/
abbrev LinearSectionIndex (n m : ℕ) (d : Fin r → ℕ) :=
  CoefficientIndex n d ⊕ (Fin n × Fin m)

abbrev LinearSectionRing (n m : ℕ) (d : Fin r → ℕ) :=
  MvPolynomial (LinearSectionIndex n m d) ℚ

def sectionParameters {R : Type*} {d : Fin r → ℕ} (a : CoefficientIndex n d → R)
    (L : Matrix (Fin n) (Fin m) R) : LinearSectionIndex n m d → R :=
  Sum.elim a (fun ij => L ij.1 ij.2)

def universalSectionMatrix (n m : ℕ) (d : Fin r → ℕ) :
    Matrix (Fin n) (Fin m) (LinearSectionRing n m d) :=
  fun i j => X (Sum.inr (i,j))

def universalSectionForm (n m : ℕ) (d : Fin r → ℕ) (i : Fin r) :
    MvPolynomial (Fin n) (LinearSectionRing n m d) :=
  ∑ s : Sym (Fin n) (d i), monomial (monomialExponent n (d i) s) (X (Sum.inl ⟨i,s⟩))

def restrictedCoefficients {K : Type*} [Field K] {d : Fin r → ℕ}
    (a : CoefficientIndex n d → K) (L : Matrix (Fin n) (Fin m) K)
    (im : CoefficientIndex m d) : K :=
  (formsBasis K m (d im.1)).equivFun (restrictForms L _ (coefficientForms K n d a im.1)) im.2

theorem coefficientForms_restrictedCoefficients {K : Type*} [Field K] {d : Fin r → ℕ}
    (a : CoefficientIndex n d → K) (L : Matrix (Fin n) (Fin m) K) :
    coefficientForms K m d (restrictedCoefficients a L) =
      fun i => restrictForms L (d i) (coefficientForms K n d a i) := by
  funext i
  let e := (formsBasis K m (d i)).equivFun
  let p := restrictForms L (d i) (coefficientForms K n d a i)
  change e.symm (e p) = p
  exact e.symm_apply_apply p

/-- Surjectivity of the linear restriction on every homogeneous piece gives
surjectivity on the entire mixed coefficient space. -/
theorem restrictedCoefficients_surjective {K : Type*} [Field K] {d : Fin r → ℕ}
    (L : Matrix (Fin n) (Fin m) K)
    (hL : ∀ i : Fin r, Function.Surjective (restrictForms L (d i))) :
    Function.Surjective (restrictedCoefficients (d := d) · L) := by
  intro b
  choose f hf using fun i : Fin r => hL i (coefficientForms K m d b i)
  let a : CoefficientIndex n d → K := fun im => (formsBasis K n (d im.1)).equivFun (f im.1) im.2
  have ha : coefficientForms K n d a = f := by
    funext i
    let e := (formsBasis K n (d i)).equivFun
    change e.symm (e (f i)) = f i
    exact e.symm_apply_apply (f i)
  refine ⟨a, ?_⟩
  funext im
  change (formsBasis K m (d im.1)).equivFun
    (restrictForms L _ (coefficientForms K n d a im.1)) im.2 = _
  rw [ha, hf]
  exact congrFun ((formsBasis K m (d im.1)).equivFun.apply_symm_apply _) im.2

def universalRestrictionCoefficient (n m : ℕ) (d : Fin r → ℕ)
    (im : CoefficientIndex m d) : LinearSectionRing n m d :=
  (linearRestriction (universalSectionMatrix n m d) (universalSectionForm n m d im.1)).coeff
    (monomialExponent m (d im.1) im.2)

@[simp]
theorem universalSectionMatrix_eval {K : Type*} [Field K] {d : Fin r → ℕ} (φ : ℚ →+* K)
    (a : CoefficientIndex n d → K) (L : Matrix (Fin n) (Fin m) K) :
    (universalSectionMatrix n m d).map (eval₂ φ (sectionParameters a L)) = L := by
  ext i j
  change eval₂ φ (sectionParameters a L) (X (Sum.inr (i,j))) = L i j
  rw [eval₂_X]
  rfl

theorem universalSectionForm_eval {K : Type*} [Field K] {d : Fin r → ℕ} (φ : ℚ →+* K)
    (a : CoefficientIndex n d → K) (L : Matrix (Fin n) (Fin m) K) (i : Fin r) :
    map (eval₂Hom φ (sectionParameters a L)) (universalSectionForm n m d i) =
      (coefficientForms K n d a i).val := by
  rw [coefficientForms_val_sum]
  simp [universalSectionForm, map_sum, map_monomial, sectionParameters]

theorem universalRestrictionCoefficient_eval {K : Type*} [Field K] {d : Fin r → ℕ}
    (φ : ℚ →+* K) (a : CoefficientIndex n d → K) (L : Matrix (Fin n) (Fin m) K)
    (im : CoefficientIndex m d) :
    eval₂ φ (sectionParameters a L) (universalRestrictionCoefficient n m d im) =
      restrictedCoefficients a L im := by
  let ev := eval₂Hom φ (sectionParameters a L)
  change ev ((linearRestriction (universalSectionMatrix n m d) (universalSectionForm n m d im.1)).coeff
    (monomialExponent m (d im.1) im.2)) = _
  rw [← coeff_map, map_linearRestriction, universalSectionForm_eval]
  have hm : (universalSectionMatrix n m d).map ev = L := universalSectionMatrix_eval φ a L
  rw [hm]
  simp only [restrictedCoefficients, formsBasis_equivFun_coeff, restrictForms_val]

/-- Pull the polynomial defining a coefficient open back to joint parameters. -/
def pullbackSectionOpen (n : ℕ) {d : Fin r → ℕ} (D : MvPolynomial (CoefficientIndex m d) ℚ) :
    LinearSectionRing n m d :=
  eval₂Hom C (universalRestrictionCoefficient n m d) D

theorem pullbackSectionOpen_eval {K : Type*} [Field K] {d : Fin r → ℕ} (φ : ℚ →+* K)
    (a : CoefficientIndex n d → K) (L : Matrix (Fin n) (Fin m) K)
    (D : MvPolynomial (CoefficientIndex m d) ℚ) :
    eval₂ φ (sectionParameters a L) (pullbackSectionOpen n D) =
      eval₂ φ (restrictedCoefficients a L) D := by
  let ev := eval₂Hom φ (sectionParameters a L)
  change ev (eval₂Hom C (universalRestrictionCoefficient n m d) D) = _
  rw [map_eval₂Hom]
  have hC : ev.comp C = φ := by ext q; exact eval₂_C _ _ _
  have hX : (fun i => ev (universalRestrictionCoefficient n m d i)) = restrictedCoefficients a L :=
    funext (universalRestrictionCoefficient_eval φ a L)
  rw [hC, hX]
  rfl

theorem pullbackSectionOpen_ne_zero {d : Fin r → ℕ} (hm : m ≤ n)
    {D : MvPolynomial (CoefficientIndex m d) ℚ} (hD : D ≠ 0) :
    pullbackSectionOpen n D ≠ 0 := by
  obtain ⟨b, hb⟩ := exists_eval₂_rat_ne_zero (K := ℚ) hD
  let L : Matrix (Fin n) (Fin m) ℚ := coordinateInclusion hm
  obtain ⟨a, hres⟩ := restrictedCoefficients_surjective (d := d) L
    (fun i => restrictForms_coordinateInclusion_surjective hm (d i)) b
  change restrictedCoefficients a L = b at hres
  intro hz
  have he := pullbackSectionOpen_eval (algebraMap ℚ ℚ) a L D
  rw [hres, hz, eval₂_zero] at he
  exact hb he.symm

def universalEmbeddingMinor {d : Fin r → ℕ} (hm : m ≤ n) : LinearSectionRing n m d :=
  ((universalSectionMatrix n m d).submatrix (Fin.castLE hm) id).det

@[simp]
theorem universalEmbeddingMinor_eval {K : Type*} [Field K] {d : Fin r → ℕ} (φ : ℚ →+* K)
    (a : CoefficientIndex n d → K) (L : Matrix (Fin n) (Fin m) K) (hm : m ≤ n) :
    eval₂ φ (sectionParameters a L) (universalEmbeddingMinor (d := d) hm) =
      (L.submatrix (Fin.castLE hm) id).det := by
  let ev := eval₂Hom φ (sectionParameters a L)
  change ev ((universalSectionMatrix n m d).submatrix (Fin.castLE hm) id).det = _
  have hM : (universalSectionMatrix n m d).map ev = L := universalSectionMatrix_eval φ a L
  rw [RingHom.map_det, RingHom.mapMatrix_apply, ← Matrix.submatrix_map, hM]

theorem universalEmbeddingMinor_ne_zero (d : Fin r → ℕ) (hm : m ≤ n) :
    universalEmbeddingMinor (d := d) hm ≠ 0 := by
  let L : Matrix (Fin n) (Fin m) ℚ := coordinateInclusion hm
  have hL : L.submatrix (Fin.castLE hm) id = 1 := by
    ext i j
    simp [L, coordinateInclusion, Matrix.one_apply]
  intro hz
  have h := universalEmbeddingMinor_eval (RingHom.id ℚ) (fun _ : CoefficientIndex n d => 0) L hm
  rw [hz, eval₂_zero, hL, Matrix.det_one] at h
  exact zero_ne_one h

theorem mulVec_injective_of_embeddingMinor_ne_zero {K : Type*} [Field K]
    (L : Matrix (Fin n) (Fin m) K) (hm : m ≤ n)
    (h : (L.submatrix (Fin.castLE hm) id).det ≠ 0) : Function.Injective L.mulVec := by
  intro x y hxy
  apply Matrix.mulVec_injective_of_det_ne_zero h
  funext i
  exact congrFun hxy (Fin.castLE hm i)

/-- A joint rational open for the ambient coefficients and the linear
embedding. It is nonempty in every characteristic-zero field, lies over
the given ambient open, and has the predicted Hilbert function after restriction. -/
def RationalLinearSectionOpen {n m : ℕ} (d : Fin r → ℕ)
    (W : MvPolynomial (CoefficientIndex n d) ℚ) : Prop :=
  ∃ D : LinearSectionRing n m d, D ≠ 0 ∧
    ∀ (K : Type u) [Field K] [CharZero K],
      (∃ (a : CoefficientIndex n d → K) (L : Matrix (Fin n) (Fin m) K),
        eval₂ (algebraMap ℚ K) (sectionParameters a L) D ≠ 0) ∧
      ∀ (a : CoefficientIndex n d → K) (L : Matrix (Fin n) (Fin m) K),
        eval₂ (algebraMap ℚ K) (sectionParameters a L) D ≠ 0 →
        eval₂ (algebraMap ℚ K) a W ≠ 0 ∧ Function.Injective L.mulVec ∧
          ∀ t : ℕ,
            hilbertFunction K m (degreeIdeal K m d
              (fun i => restrictForms L (d i) (coefficientForms K n d a i))) t =
                predictedHilbertFunction m d t

/-- The coefficient formula in the target dimension gives the formula for
general pairs of an ambient tuple and an embedded linear subspace. The
ambient tuple may also be required to lie in any given rational principal open. -/
theorem rationalLinearSectionOpen_of_generic (hm : m ≤ n) (d : Fin r → ℕ)
    (hGeneric : RationalGenericHilbertAll.{u} m d)
    (W : MvPolynomial (CoefficientIndex n d) ℚ) (hW : W ≠ 0) :
    RationalLinearSectionOpen.{u} (m := m) d W := by
  classical
  obtain ⟨A, hA, hG⟩ := hGeneric
  let B : LinearSectionRing n m d := rename Sum.inl W
  let E : LinearSectionRing n m d := universalEmbeddingMinor hm
  let P := pullbackSectionOpen n A
  have hB : B ≠ 0 := (rename_eq_zero_iff_of_injective W Sum.inl_injective).not.mpr hW
  have hE : E ≠ 0 := universalEmbeddingMinor_ne_zero d hm
  have hP : P ≠ 0 := pullbackSectionOpen_ne_zero hm hA
  let D := (B * E) * P
  have hD : D ≠ 0 := mul_ne_zero (mul_ne_zero hB hE) hP
  refine ⟨D, hD, ?_⟩
  intro K _ _
  constructor
  · obtain ⟨c, hc⟩ := exists_eval₂_rat_ne_zero (K := K) hD
    let a : CoefficientIndex n d → K := c ∘ Sum.inl
    let L : Matrix (Fin n) (Fin m) K := fun i j => c (Sum.inr (i,j))
    have hparam : sectionParameters a L = c := by
      funext im
      cases im <;> rfl
    exact ⟨a, L, hparam ▸ hc⟩
  · intro a L ha
    let φ := algebraMap ℚ K
    change eval₂ φ (sectionParameters a L) ((B * E) * P) ≠ 0 at ha
    rw [eval₂_mul, eval₂_mul, mul_ne_zero_iff, mul_ne_zero_iff] at ha
    have hAmbient : eval₂ φ a W ≠ 0 := by
      have hb := ha.1.1
      change eval₂ φ (sectionParameters a L) (rename Sum.inl W) ≠ 0 at hb
      rw [eval₂_rename] at hb
      exact hb
    have hMinor : (L.submatrix (Fin.castLE hm) id).det ≠ 0 := by
      have he := ha.1.2
      change eval₂ φ (sectionParameters a L) (universalEmbeddingMinor (d := d) hm) ≠ 0 at he
      rwa [universalEmbeddingMinor_eval] at he
    have hFilt : eval₂ φ (restrictedCoefficients a L) A ≠ 0 := by
      have hp := ha.2
      change eval₂ φ (sectionParameters a L) (pullbackSectionOpen n A) ≠ 0 at hp
      rwa [pullbackSectionOpen_eval] at hp
    refine ⟨hAmbient, mulVec_injective_of_embeddingMinor_ne_zero L hm hMinor, ?_⟩
    intro t
    have h := (hG K).2 (restrictedCoefficients a L) hFilt t
    rwa [coefficientForms_restrictedCoefficients] at h

/-- The four-dimensional restriction assertion of Corollary 1.2 follows
from the main four-variable Hilbert theorem. A rational open of regular
ambient tuples can be used as the input open `W`. -/
theorem corollary_1_2_of_main (hMain : MainStatement.{u}) (hr : 4 ≤ r)
    (d : Fin r → ℕ) (hd : ∀ i, 0 < d i)
    (W : MvPolynomial (CoefficientIndex r d) ℚ) (hW : W ≠ 0) :
    RationalLinearSectionOpen.{u} (m := 4) d W :=
  rationalLinearSectionOpen_of_generic hr d (hMain r d hd) W hW

end FrobergFourMixed

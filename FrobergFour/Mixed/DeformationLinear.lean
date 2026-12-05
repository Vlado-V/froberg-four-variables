module

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.Localization.Integer

/-! # Directional derivatives of generic multiplication maps

The tangent condition for a polynomial matrix holds over the field of its parameters.
Clearing a kernel vector's denominators allows differentiation in the polynomial ring.
-/

@[expose] public section

namespace FrobergFour.Mixed

open Matrix MvPolynomial

variable {K L σ m n : Type*} [Field K] [Field L] [Fintype n]
  [Algebra (MvPolynomial σ K) L] [IsFractionRing (MvPolynomial σ K) L]

/-- Differentiating a polynomial matrix sends its generic kernel into its generic image. -/
theorem pderiv_mulVec_mem_range (M : Matrix m n (MvPolynomial σ K)) (p : σ)
    (x : n → L) (hx : M.map (algebraMap (MvPolynomial σ K) L) *ᵥ x = 0) :
    (M.map fun f => algebraMap (MvPolynomial σ K) L (pderiv p f)) *ᵥ x ∈
      LinearMap.range (M.map (algebraMap (MvPolynomial σ K) L)).mulVecLin := by
  classical
  let φ := algebraMap (MvPolynomial σ K) L
  let δ := pderiv (R := K) p
  let M₀ := M.map φ
  let M₁ := (M.map δ).map φ
  change M₁ *ᵥ x ∈ LinearMap.range M₀.mulVecLin
  obtain ⟨s, hs⟩ := IsLocalization.exist_integer_multiples_of_finite
    (nonZeroDivisors (MvPolynomial σ K)) x
  choose x₀ hx₀ using hs
  have hden : φ ∘ x₀ = φ (s : MvPolynomial σ K) • x := by
    funext j
    change φ (x₀ j) = φ (s : MvPolynomial σ K) * x j
    simpa only [Algebra.smul_def] using hx₀ j
  have hden_ne : φ (s : MvPolynomial σ K) ≠ 0 :=
    (map_ne_zero_iff φ (IsFractionRing.injective (MvPolynomial σ K) L)).mpr
      (nonZeroDivisors.ne_zero s.property)
  have hrel : M *ᵥ x₀ = 0 := by
    funext i
    apply IsFractionRing.injective (MvPolynomial σ K) L
    rw [RingHom.map_mulVec, hden, Matrix.mulVec_smul, hx]
    simp
  have hdiff : (M.map δ) *ᵥ x₀ + M *ᵥ (δ ∘ x₀) = 0 := by
    funext i
    have h := congrArg δ (congrFun hrel i)
    simpa only [Matrix.mulVec, dotProduct, Pi.add_apply, Pi.zero_apply, map_zero,
      Matrix.map_apply, Function.comp_apply, show ⇑δ = pderiv (R := K) p from rfl,
      map_sum, pderiv_mul, Finset.sum_add_distrib] using h
  let x₁ := φ ∘ δ ∘ x₀
  have hscaled : φ (s : MvPolynomial σ K) • (M₁ *ᵥ x) + M₀ *ᵥ x₁ = 0 := by
    rw [← Matrix.mulVec_smul, ← hden]
    funext i
    have h := congrArg φ (congrFun hdiff i)
    simpa only [Pi.add_apply, Pi.zero_apply, map_zero, map_add, RingHom.map_mulVec] using h
  have hneg : M₀ *ᵥ x₁ = -(φ (s : MvPolynomial σ K) • (M₁ *ᵥ x)) :=
    eq_neg_iff_add_eq_zero.mpr (by simpa only [add_comm] using hscaled)
  refine ⟨-(φ (s : MvPolynomial σ K))⁻¹ • x₁, ?_⟩
  rw [Matrix.mulVecLin_apply, Matrix.mulVec_smul, hneg, smul_neg, ← neg_smul,
    neg_neg, smul_smul, inv_mul_cancel₀ hden_ne, one_smul]

variable [Fintype σ]

/-- The matrix of an affine linear family, with one independent parameter per direction. -/
noncomputable def affineMatrix (A₀ : Matrix m n K) (A : σ → Matrix m n K) :
    Matrix m n (MvPolynomial σ K) :=
  A₀.map C + ∑ j, (X j : MvPolynomial σ K) • (A j).map C

omit [Fintype n] in
@[simp]
theorem pderiv_affineMatrix (A₀ : Matrix m n K) (A : σ → Matrix m n K) (p : σ) :
    (affineMatrix A₀ A).map (pderiv p) = (A p).map C := by
  classical
  ext i j
  simp only [affineMatrix, Matrix.map_apply, Matrix.add_apply, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul, map_add, map_sum, pderiv_C, zero_add, pderiv_mul,
    mul_zero, add_zero]
  rw [Finset.sum_eq_single p]
  · simp
  · intro q _ hqp
    simp [pderiv_X_of_ne hqp]
  · simp

/-- The directional pairing of Lemma 4.1. A linear functional that annihilates
the generic image also annihilates every coefficient direction on the generic kernel. -/
theorem affineMatrix_direction_pairing_eq_zero (A₀ : Matrix m n K) (A : σ → Matrix m n K)
    (p : σ) (x : n → L) (ell : (m → L) →ₗ[L] L)
    (hx : (affineMatrix A₀ A).map (algebraMap (MvPolynomial σ K) L) *ᵥ x = 0)
    (hell : ∀ y : n → L,
      ell ((affineMatrix A₀ A).map (algebraMap (MvPolynomial σ K) L) *ᵥ y) = 0) :
    ell (((A p).map C).map (algebraMap (MvPolynomial σ K) L) *ᵥ x) = 0 := by
  have h := pderiv_mulVec_mem_range (affineMatrix A₀ A) p x hx
  change ((affineMatrix A₀ A).map (pderiv p)).map (algebraMap (MvPolynomial σ K) L) *ᵥ x ∈ _ at h
  rw [pderiv_affineMatrix] at h
  obtain ⟨y, hy⟩ := h
  rw [← hy, Matrix.mulVecLin_apply]
  exact hell y

end FrobergFour.Mixed

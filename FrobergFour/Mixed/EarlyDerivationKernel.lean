module

public import Mathlib.Data.Matrix.Mul
public import Mathlib.RingTheory.Derivation.Basic
public import Mathlib.Algebra.DualNumber
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.RingTheory.Localization.FractionRing

/-!
# Differentiating a matrix kernel

These identities implement the kernel differentiation in Appendix A.
The coefficient partials are derivations of the fraction field.
The proof is adapted from the earlier equal-degree Fröberg formalization.
-/

@[expose] public section

noncomputable section

namespace FrobergFour

open Matrix

variable {k K m n : Type*} [CommRing k] [CommRing K] [Algebra k K]

/-- The product rule for the pairing of two finite coordinate vectors. -/
theorem derivation_dotProduct [Fintype n] (D : Derivation k K K) (u v : n → K) :
    D (u ⬝ᵥ v) = (D ∘ u) ⬝ᵥ v + u ⬝ᵥ (D ∘ v) := by
  simp only [dotProduct, map_sum, Derivation.leibniz, smul_eq_mul,
    Finset.sum_add_distrib, Function.comp_apply]
  rw [add_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  exact mul_comm _ _

/-- The product rule for multiplication of a matrix by a column vector. -/
theorem derivation_mulVec [Fintype n] (D : Derivation k K K)
    (A : Matrix m n K) (v : n → K) :
    D ∘ (A *ᵥ v) = (A.map D) *ᵥ v + A *ᵥ (D ∘ v) := by
  funext i
  exact derivation_dotProduct D (A i) v

/-- The product rule for multiplication of a row vector by a matrix. -/
theorem derivation_vecMul [Fintype m] (D : Derivation k K K)
    (φ : m → K) (A : Matrix m n K) :
    D ∘ (φ ᵥ* A) = (D ∘ φ) ᵥ* A + φ ᵥ* (A.map D) := by
  funext j
  exact derivation_dotProduct D φ (fun i => A i j)

/-- Differentiating `Av = 0` gives `A(Dv) = -(DA)v`. -/
theorem mulVec_derivation_of_mulVec_eq_zero [Fintype n]
    (D : Derivation k K K) (A : Matrix m n K) (v : n → K)
    (hv : A *ᵥ v = 0) :
    A *ᵥ (D ∘ v) = -((A.map D) *ᵥ v) := by
  have h : (A.map D) *ᵥ v + A *ᵥ (D ∘ v) = 0 := by
    rw [← derivation_mulVec, hv]
    funext i
    exact D.map_zero
  exact eq_neg_of_add_eq_zero_right h

/-- Differentiating `φA = 0` gives `(Dφ)A = -φ(DA)`. -/
theorem derivation_vecMul_of_vecMul_eq_zero [Fintype m]
    (D : Derivation k K K) (A : Matrix m n K) (φ : m → K)
    (hφ : φ ᵥ* A = 0) :
    (D ∘ φ) ᵥ* A = -(φ ᵥ* (A.map D)) := by
  have h : (D ∘ φ) ᵥ* A + φ ᵥ* (A.map D) = 0 := by
    rw [← derivation_vecMul, hφ]
    funext j
    exact D.map_zero
  exact eq_neg_of_add_eq_zero_left h

/-- A left-kernel vector pairs to zero with the derivative of the matrix
applied to a right-kernel vector. -/
theorem vecMul_derivation_mulVec_eq_zero [Fintype m] [Fintype n]
    (D : Derivation k K K) (A : Matrix m n K) (v : n → K) (φ : m → K)
    (hv : A *ᵥ v = 0) (hφ : φ ᵥ* A = 0) :
    φ ⬝ᵥ ((A.map D) *ᵥ v) = 0 := by
  have h := congrArg (fun w => φ ⬝ᵥ w)
    (mulVec_derivation_of_mulVec_eq_zero D A v hv)
  rw [dotProduct_mulVec, hφ, zero_dotProduct, dotProduct_neg] at h
  exact neg_eq_zero.mp h.symm

/-- All three identities in Lemma 2.3, for arbitrary finite coordinate sets. -/
theorem derivation_kernel_identities [Fintype m] [Fintype n]
    (D : Derivation k K K) (A : Matrix m n K) (v : n → K) (φ : m → K)
    (hv : A *ᵥ v = 0) (hφ : φ ᵥ* A = 0) :
    (A *ᵥ (D ∘ v) = -((A.map D) *ᵥ v)) ∧
    ((D ∘ φ) ᵥ* A = -(φ ᵥ* (A.map D))) ∧
    φ ⬝ᵥ ((A.map D) *ᵥ v) = 0 :=
  ⟨mulVec_derivation_of_mulVec_eq_zero D A v hv,
    derivation_vecMul_of_vecMul_eq_zero D A φ hφ,
    vecMul_derivation_mulVec_eq_zero D A v φ hv hφ⟩

end FrobergFour

namespace FrobergFour

section FractionDerivation

variable {k A F : Type*} [CommRing k] [CommRing A] [IsDomain A] [Field F]
  [Algebra k A] [Algebra k F] [Algebra A F] [IsScalarTower k A F]
  [IsFractionRing A F]

/-- The dual-number algebra map associated to a derivation with values in a
fraction field. Its first component is the canonical inclusion. -/
def derivationDualNumberHom (D : Derivation k A F) : A →ₐ[k] DualNumber F where
  toFun a := (algebraMap A F a, D a)
  map_one' := by
    apply TrivSqZeroExt.ext <;> simp
  map_mul' a b := by
    apply TrivSqZeroExt.ext
    · exact map_mul (algebraMap A F) a b
    · change D (a * b) = algebraMap A F a * D b + D a * algebraMap A F b
      rw [Derivation.leibniz]
      simp only [Algebra.smul_def]
      rw [mul_comm (D a)]
  map_zero' := by
    apply TrivSqZeroExt.ext <;> simp
  map_add' a b := by
    apply TrivSqZeroExt.ext
    · exact map_add (algebraMap A F) a b
    · exact D.map_add a b
  commutes' r := by
    apply TrivSqZeroExt.ext
    · exact (IsScalarTower.algebraMap_apply k A F r).symm
    · exact D.map_algebraMap r

/-- The dual-number map extends across localization because a dual number is
invertible whenever its first component is nonzero. -/
def fractionDerivationHom (D : Derivation k A F) : F →ₐ[k] DualNumber F :=
  IsLocalization.liftAlgHom (M := nonZeroDivisors A)
    (f := derivationDualNumberHom D) fun y => by
      apply TrivSqZeroExt.isUnit_iff_isUnit_fst.mpr
      exact isUnit_iff_ne_zero.mpr
        (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors y.property)

@[simp]
theorem fractionDerivationHom_algebraMap (D : Derivation k A F) (a : A) :
    fractionDerivationHom D (algebraMap A F a) = (algebraMap A F a, D a) := by
  change IsLocalization.lift _ (algebraMap A F a) = _
  rw [IsLocalization.lift_eq]
  rfl

@[simp]
theorem fractionDerivationHom_fst (D : Derivation k A F) (x : F) :
    (fractionDerivationHom D x).fst = x := by
  have h : (TrivSqZeroExt.fstHom k F F).comp (fractionDerivationHom D) =
      AlgHom.id k F := by
    apply AlgHom.toRingHom_injective
    apply IsLocalization.ringHom_ext (nonZeroDivisors A)
    ext a
    change (fractionDerivationHom D (algebraMap A F a)).fst = algebraMap A F a
    rw [fractionDerivationHom_algebraMap]
    rfl
  exact AlgHom.congr_fun h x

/-- Every derivation into a fraction field extends to an actual derivation of
that field. This construction uses the localization universal property. -/
def fractionDerivation (D : Derivation k A F) : Derivation k F F where
  toLinearMap := ((TrivSqZeroExt.sndHom F F).restrictScalars k).comp
    (fractionDerivationHom D).toLinearMap
  map_one_eq_zero' := by
    change (fractionDerivationHom D 1).snd = 0
    simp
  leibniz' a b := by
    change (fractionDerivationHom D (a * b)).snd =
      a * (fractionDerivationHom D b).snd + b * (fractionDerivationHom D a).snd
    rw [map_mul, DualNumber.snd_mul, fractionDerivationHom_fst,
      fractionDerivationHom_fst, mul_comm (fractionDerivationHom D a).snd]

@[simp]
theorem fractionDerivation_algebraMap (D : Derivation k A F) (a : A) :
    fractionDerivation D (algebraMap A F a) = D a := by
  change (fractionDerivationHom D (algebraMap A F a)).snd = D a
  rw [fractionDerivationHom_algebraMap]
  rfl

/-- The extension satisfies the quotient rule on fractions of polynomials. -/
theorem fractionDerivation_div (D : Derivation k A F) (a b : A) :
    fractionDerivation D (algebraMap A F a / algebraMap A F b) =
      (algebraMap A F b)⁻¹ ^ 2 *
        (algebraMap A F b * D a - algebraMap A F a * D b) := by
  simpa only [fractionDerivation_algebraMap, smul_eq_mul] using
    (fractionDerivation D).leibniz_div (algebraMap A F a) (algebraMap A F b)

omit [IsDomain A] [Algebra k A] [IsScalarTower k A F] in
/-- A derivation on the fraction field is determined by its values on the
original integral domain. -/
theorem fractionDerivation_ext {D E : Derivation k F F}
    (h : ∀ a : A, D (algebraMap A F a) = E (algebraMap A F a)) : D = E := by
  apply Derivation.ext
  intro x
  obtain ⟨a, b, _, rfl⟩ := IsFractionRing.div_surjective A x
  simp only [Derivation.leibniz_div, h]

end FractionDerivation

section CoefficientPartialDerivation

variable (k F : Type*) {σ : Type*} [Field k] [Field F]
  [Algebra k F] [Algebra (MvPolynomial σ k) F]
  [IsScalarTower k (MvPolynomial σ k) F] [IsFractionRing (MvPolynomial σ k) F]

/-- Partial differentiation in a coefficient variable, extended from the
polynomial coefficient ring to its rational function field. -/
def coefficientPartialDerivation (i : σ) : Derivation k F F :=
  fractionDerivation
    ((Algebra.linearMap (MvPolynomial σ k) F).compDer (MvPolynomial.pderiv i))

@[simp]
theorem coefficientPartialDerivation_algebraMap (i : σ) (p : MvPolynomial σ k) :
    coefficientPartialDerivation k F i (algebraMap (MvPolynomial σ k) F p) =
      algebraMap (MvPolynomial σ k) F (MvPolynomial.pderiv i p) := by
  rw [coefficientPartialDerivation, fractionDerivation_algebraMap]
  rfl

/-- A coefficient partial derivative takes value one on its own coordinate. -/
@[simp]
theorem coefficientPartialDerivation_X_self (i : σ) :
    coefficientPartialDerivation k F i
      (algebraMap (MvPolynomial σ k) F (MvPolynomial.X i)) = 1 := by
  simp

/-- It takes value zero on every other coordinate. -/
@[simp]
theorem coefficientPartialDerivation_X_of_ne {i j : σ} (h : j ≠ i) :
    coefficientPartialDerivation k F i
      (algebraMap (MvPolynomial σ k) F (MvPolynomial.X j)) = 0 := by
  simp [h]

/-- The coefficient partial derivatives have the Kronecker delta values on
the independent rational coordinates. -/
theorem coefficientPartialDerivation_X [DecidableEq σ] (i j : σ) :
    coefficientPartialDerivation k F i
      (algebraMap (MvPolynomial σ k) F (MvPolynomial.X j)) =
        if i = j then 1 else 0 := by
  by_cases h : i = j
  · subst j
    simp
  · simp [h, Ne.symm h]

@[simp]
theorem coefficientPartialDerivation_C (i : σ) (a : k) :
    coefficientPartialDerivation k F i
      (algebraMap (MvPolynomial σ k) F (MvPolynomial.C a)) = 0 := by
  simp

/-- The coefficient partial derivative agrees with the usual quotient rule. -/
theorem coefficientPartialDerivation_div (i : σ) (p q : MvPolynomial σ k) :
    coefficientPartialDerivation k F i
      (algebraMap (MvPolynomial σ k) F p / algebraMap (MvPolynomial σ k) F q) =
      (algebraMap (MvPolynomial σ k) F q)⁻¹ ^ 2 *
        (algebraMap (MvPolynomial σ k) F q *
            algebraMap (MvPolynomial σ k) F (MvPolynomial.pderiv i p) -
          algebraMap (MvPolynomial σ k) F p *
            algebraMap (MvPolynomial σ k) F (MvPolynomial.pderiv i q)) := by
  exact fractionDerivation_div _ p q

/-- Derivations of a rational function field are determined by their values
on the independent coefficient variables. -/
theorem coefficientDerivation_ext {D E : Derivation k F F}
    (h : ∀ i : σ,
      D (algebraMap (MvPolynomial σ k) F (MvPolynomial.X i)) =
        E (algebraMap (MvPolynomial σ k) F (MvPolynomial.X i))) : D = E := by
  apply fractionDerivation_ext (A := MvPolynomial σ k)
  intro p
  change D.compAlgebraMap (MvPolynomial σ k) p = E.compAlgebraMap (MvPolynomial σ k) p
  exact Derivation.congr_fun (MvPolynomial.derivation_ext h) p

/-- For finitely many coefficient variables, the coefficient partial
derivatives span all derivations of their rational function field. -/
theorem coefficientDerivation_eq_sum [Fintype σ] (D : Derivation k F F) :
    D = ∑ i : σ,
      D (algebraMap (MvPolynomial σ k) F (MvPolynomial.X i)) •
        coefficientPartialDerivation k F i := by
  classical
  apply coefficientDerivation_ext k F (σ := σ)
  intro j
  simp [Derivation.smul_apply, Pi.single_apply]

end CoefficientPartialDerivation

end FrobergFour

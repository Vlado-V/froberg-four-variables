module

public import FrobergFour.Mixed.GenericCurveFactorial
public import FrobergFour.Mixed.GradedPrincipalQuotient
public import FrobergFour.Mixed.Multiplication
public import Mathlib.Data.Nat.Choose.Cast
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Push

/-! The grading of the generic plane curve over its coefficient fraction field. -/

@[expose] public section

noncomputable section

namespace FrobergFour.Mixed

open Polynomial

attribute [local instance] MvPolynomial.gradedAlgebra

variable (K : Type*) [Field K] {σ : Type*} (a : ℕ) (c : TernaryRemainderIndex a → σ)

abbrev GenericCurveField (K σ : Type*) [Field K] :=
  FractionRing (MvPolynomial (Option (Option σ)) K)

def genericCurveEquation : MvPolynomial (Fin 3) (GenericCurveField K σ) :=
  MvPolynomial.map
    (algebraMap (MvPolynomial (Option (Option σ)) K) (GenericCurveField K σ))
    (genericCurvePolynomial K a c)

abbrev genericCurveIdeal : Ideal (MvPolynomial (Fin 3) (GenericCurveField K σ)) :=
  Ideal.span {genericCurveEquation K a c}

abbrev GenericCurveRing := MvPolynomial (Fin 3) (GenericCurveField K σ) ⧸
  genericCurveIdeal K a c

theorem genericCurveEquation_isHomogeneous :
    (genericCurveEquation K a c).IsHomogeneous a :=
  (genericCurvePolynomial_isHomogeneous K a c).map _

set_option maxSynthPendingDepth 8 in
theorem genericCurveEquation_ne_zero : genericCurveEquation K a c ≠ 0 := by
  let A := MvPolynomial (Option (Option σ)) K
  have h₀ : genericCurvePolynomial K a c ≠ 0 := by
    intro h
    have h' := congrArg (curvePolynomialEquiv K σ) h
    rw [curvePolynomialEquiv_genericCurvePolynomial, map_zero] at h'
    have hcoeff := congrArg (fun p : NestedCurveRing K σ ↦ p.coeff 1) h'
    have hpow : (Polynomial.X : (MvPolynomial σ K)[X][X][X][X]) ^ a = 0 := by
      change (C ((X : (MvPolynomial σ K)[X][X][X][X]) ^ a) * X +
        C (genericTernaryRemainder K a c)).coeff 1 = (0 : NestedCurveRing K σ).coeff 1 at hcoeff
      simpa only [Polynomial.coeff_add, Polynomial.coeff_C_mul_X, Polynomial.coeff_C,
        Nat.one_ne_zero, ↓reduceIte, add_zero, Polynomial.coeff_zero] using hcoeff
    exact pow_ne_zero a Polynomial.X_ne_zero hpow
  intro h
  apply h₀
  apply MvPolynomial.map_injective (algebraMap A (GenericCurveField K σ))
    (IsFractionRing.injective A (GenericCurveField K σ))
  rw [map_zero]
  exact h

def genericCurveGrade (i : ℕ) :
    Submodule (GenericCurveField K σ) (GenericCurveRing K a c) :=
  quotientGrade (MvPolynomial.homogeneousSubmodule (Fin 3) (GenericCurveField K σ))
    (genericCurveIdeal K a c) i

theorem genericCurveIdeal_isHomogeneous :
    (genericCurveIdeal K a c).IsHomogeneous
      (MvPolynomial.homogeneousSubmodule (Fin 3) (GenericCurveField K σ)) := by
  apply Ideal.homogeneous_span
  intro f hf
  obtain rfl := Set.mem_singleton_iff.mp hf
  exact ⟨a, genericCurveEquation_isHomogeneous K a c⟩

/-- The grading comes from homogeneous polynomial pieces via the quotient map. -/
@[instance_reducible]
def genericCurveGradedAlgebra : GradedAlgebra (genericCurveGrade K a c) :=
  quotientGradedAlgebra _ _ (genericCurveIdeal_isHomogeneous K a c)

/-- Every nonzero degree-zero curve element is a unit. -/
theorem isUnit_of_mem_genericCurveGrade_zero {f : GenericCurveRing K a c}
    (hf : f ∈ genericCurveGrade K a c 0) (h0 : f ≠ 0) : IsUnit f :=
  isUnit_of_mem_quotientGrade_zero (MvPolynomial.homogeneousSubmodule_zero _) hf h0

theorem genericCurveRing_factorial [Finite σ] (ha : 0 < a) :
    IsDomain (GenericCurveRing K a c) ∧ UniqueFactorizationMonoid (GenericCurveRing K a c) :=
  genericCurve_fractionField K a ha c

instance genericCurveGrade_finite (v : ℕ) :
    Module.Finite (GenericCurveField K σ) (genericCurveGrade K a c v) := by
  let H := MvPolynomial.homogeneousSubmodule (Fin 3) (GenericCurveField K σ)
  change Module.Finite (GenericCurveField K σ)
    (quotientGrade H (genericCurveIdeal K a c) v)
  let hH : Module.Finite (GenericCurveField K σ) (H v) := FrobergFourMixed.formsFinite v
  exact Module.Finite.of_surjective _ (quotientGradeMap_surjective H (genericCurveIdeal K a c) v)

/-- The plane curve Hilbert function is the difference of two ternary monomial counts. -/
theorem finrank_genericCurveGrade (t : ℕ) :
    Module.finrank (GenericCurveField K σ) (genericCurveGrade K a c t) =
      (t + 2).choose 2 - if a ≤ t then (t - a + 2).choose 2 else 0 := by
  let L := GenericCurveField K σ
  let H := MvPolynomial.homogeneousSubmodule (Fin 3) L
  let f : H a := ⟨genericCurveEquation K a c, genericCurveEquation_isHomogeneous K a c⟩
  have dimH (v : ℕ) : Module.finrank L (H v) = (v + 2).choose 2 := by
    change Module.finrank L (FrobergFourMixed.Forms L 3 v) = _
    rw [FrobergFourMixed.finrank_forms, show 3 + v - 1 = v + 2 by omega, Nat.choose_symm_add]
  change Module.finrank L (quotientGrade H (Ideal.span {f.val}) t) = _
  split_ifs with h
  ·
    let h₁ : FiniteDimensional L (H t) := FrobergFourMixed.formsFinite t
    have hdim := finrank_quotientGrade_add_finrank H f (genericCurveEquation_ne_zero K a c) h
    rw [dimH, dimH] at hdim
    omega
  · rw [Nat.sub_zero, finrank_quotientGrade_eq_of_lt_degree H f (Nat.lt_of_not_ge h), dimH]

theorem finrank_genericCurveGrade_below {t : ℕ} (h : t < a) :
    Module.finrank (GenericCurveField K σ) (genericCurveGrade K a c t) = (t + 2).choose 2 := by
  rw [finrank_genericCurveGrade]
  simp [Nat.not_le.mpr h]

/-- In low degree the coefficient basis of ternary forms maps bijectively to
the actual curve piece. -/
def genericCurveLowDegreeEquiv {t : ℕ} (ht : t < a) :
    FrobergFourMixed.Forms (GenericCurveField K σ) 3 t ≃ₗ[GenericCurveField K σ]
      genericCurveGrade K a c t :=
  LinearEquiv.ofBijective
    (quotientGradeMap
      (MvPolynomial.homogeneousSubmodule (Fin 3) (GenericCurveField K σ))
      (genericCurveIdeal K a c) t)
    ⟨quotientGradeMap_injective_of_lt_degree _
      ⟨genericCurveEquation K a c, genericCurveEquation_isHomogeneous K a c⟩ ht,
      quotientGradeMap_surjective _ _ _⟩

def genericCurveLowDegreeBasis {t : ℕ} (ht : t < a) :
    Module.Basis (Sym (Fin 3) t) (GenericCurveField K σ) (genericCurveGrade K a c t) :=
  (FrobergFourMixed.formsBasis (GenericCurveField K σ) 3 t).map
    (genericCurveLowDegreeEquiv K a c ht)

/-- Above the start of the linear range, the curve Hilbert function has slope equal to its degree. -/
theorem twice_finrank_genericCurveGrade {t : ℕ} (ht : a ≤ t + 2) :
    2 * (Module.finrank (GenericCurveField K σ) (genericCurveGrade K a c t) : ℚ) =
      (a : ℚ) * (2 * (t : ℚ) + 3 - (a : ℚ)) := by
  rw [finrank_genericCurveGrade]
  split_ifs with h
  · rw [Nat.cast_sub (Nat.choose_le_choose 2 (by omega)), Nat.cast_choose_two, Nat.cast_choose_two]
    push_cast [Nat.cast_sub h]
    ring
  · rw [Nat.sub_zero, Nat.cast_choose_two]
    have he : a = t + 1 ∨ a = t + 2 := by omega
    rcases he with rfl | rfl <;> push_cast <;> ring

/-- The divisor of a nonzero homogeneous curve element has degree the
product of the degree of the curve and of the element. The formula holds at
the first degree in which the divisor's Hilbert function reaches that value. -/
theorem finrank_genericCurveDivisorGrade [Finite σ] (ha : 2 ≤ a) {j t : ℕ}
    (Y : genericCurveGrade K a c j) (hY : Y.val ≠ 0) (ht : a + j ≤ t + 2) :
    Module.finrank (GenericCurveField K σ)
      (quotientGrade (genericCurveGrade K a c) (Ideal.span {Y.val}) t) = a * j := by
  let graded : GradedAlgebra (genericCurveGrade K a c) := genericCurveGradedAlgebra K a c
  let domain : IsDomain (GenericCurveRing K a c) :=
    (genericCurveRing_factorial K a c (by omega)).1
  have hjt : j ≤ t := by omega
  have h := finrank_quotientGrade_add_finrank (K := GenericCurveField K σ)
    (A := GenericCurveRing K a c) (genericCurveGrade K a c) Y hY hjt
  have hq := congrArg (fun n : ℕ ↦ (n : ℚ)) h
  push_cast at hq
  have h1 := twice_finrank_genericCurveGrade K a c (t := t) (by omega)
  have h2 := twice_finrank_genericCurveGrade K a c (t := t - j) (by omega)
  rw [Nat.cast_sub hjt] at h2
  have hlen : (Module.finrank (GenericCurveField K σ)
      (quotientGrade (genericCurveGrade K a c) (Ideal.span {Y.val}) t) : ℚ) =
      (a : ℚ) * (j : ℚ) := by nlinarith
  exact_mod_cast hlen

end FrobergFour.Mixed

module

public import FrobergFour.Mixed.GenericBinaryPrime
public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.Algebra.Polynomial.Eval.Degree
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-! Move two coefficient variables in a generic plane form into positions
where the polynomial equation and its restriction to a coordinate line are
linear in the distinguished coefficients. -/

@[expose] public section

noncomputable section

open Polynomial

namespace FrobergFour.Mixed

set_option maxSynthPendingDepth 8

abbrev CurvePolynomialRing (K σ : Type*) [CommRing K] :=
  MvPolynomial (Fin 3) (MvPolynomial (Option (Option σ)) K)

abbrev NestedCurveRing (K σ : Type*) [CommRing K] := (MvPolynomial σ K)[X][X][X][X][X]

abbrev CurveVariables (σ : Type*) := Option (Option (Option (Option (Option σ))))

def coordinateVariable {σ : Type*} (i : Fin 3) : CurveVariables σ :=
  if i = 0 then some none
  else if i = 1 then some (some (some none))
  else some (some (some (some none)))

def coefficientVariable {σ : Type*} : Option (Option σ) → CurveVariables σ
  | none => none
  | some none => some (some none)
  | some (some s) => some (some (some (some (some s))))

def curveVariableEquiv (σ : Type*) : Fin 3 ⊕ Option (Option σ) ≃ CurveVariables σ where
  toFun := Sum.elim coordinateVariable coefficientVariable
  invFun
    | none => Sum.inr none
    | some none => Sum.inl 0
    | some (some none) => Sum.inr (some none)
    | some (some (some none)) => Sum.inl 1
    | some (some (some (some none))) => Sum.inl 2
    | some (some (some (some (some v)))) => Sum.inr (some (some v))
  left_inv := by
    intro v
    cases v with
    | inl i => fin_cases i <;> rfl
    | inr c =>
      cases c with
      | none => rfl
      | some c => cases c <;> rfl
  right_inv := by
    rintro (_ | (_ | (_ | (_ | (_ | v))))) <;> rfl

def splitOption {K U σ : Type*} [CommRing K] [CommRing U]
    (e : MvPolynomial σ K ≃+* U) : MvPolynomial (Option σ) K ≃+* U[X] :=
  (MvPolynomial.optionEquivLeft K σ).toRingEquiv.trans (Polynomial.mapEquiv e)

@[simp]
private theorem splitOption_X_none {K U σ : Type*} [CommRing K] [CommRing U]
    (e : MvPolynomial σ K ≃+* U) : splitOption e (MvPolynomial.X none) = X := by
  simp [splitOption]

@[simp]
private theorem splitOption_X_some {K U σ : Type*} [CommRing K] [CommRing U]
    (e : MvPolynomial σ K ≃+* U) (i : σ) :
    splitOption e (MvPolynomial.X (some i)) = C (e (MvPolynomial.X i)) := by
  simp [splitOption]

/-- The five nested polynomial variables, outermost first, are `cₓ`, `x`,
`cᵧ`, `y`, and `z`. Every other coefficient retains its variable label. -/
def curvePolynomialEquiv (K σ : Type*) [CommRing K] :
    CurvePolynomialRing K σ ≃+* NestedCurveRing K σ :=
  (MvPolynomial.sumRingEquiv K (Fin 3) (Option (Option σ))).symm.trans <|
    (MvPolynomial.renameEquiv K (curveVariableEquiv σ)).toRingEquiv.trans <|
      splitOption (splitOption (splitOption (splitOption (splitOption (RingEquiv.refl _)))))

@[simp] theorem curvePolynomialEquiv_X₀ (K σ : Type*) [CommRing K] :
    curvePolynomialEquiv K σ (MvPolynomial.X 0) = C X := by
  simp [curvePolynomialEquiv, curveVariableEquiv, coordinateVariable]

@[simp] theorem curvePolynomialEquiv_X₁ (K σ : Type*) [CommRing K] :
    curvePolynomialEquiv K σ (MvPolynomial.X 1) = C (C (C X)) := by
  simp [curvePolynomialEquiv, curveVariableEquiv, coordinateVariable]

@[simp] theorem curvePolynomialEquiv_X₂ (K σ : Type*) [CommRing K] :
    curvePolynomialEquiv K σ (MvPolynomial.X 2) = C (C (C (C X))) := by
  simp [curvePolynomialEquiv, curveVariableEquiv, coordinateVariable]

@[simp] theorem curvePolynomialEquiv_coeff₀ (K σ : Type*) [CommRing K] :
    curvePolynomialEquiv K σ (MvPolynomial.C (MvPolynomial.X none)) = X := by
  simp [curvePolynomialEquiv, curveVariableEquiv, coefficientVariable]

@[simp] theorem curvePolynomialEquiv_coeff₁ (K σ : Type*) [CommRing K] :
    curvePolynomialEquiv K σ (MvPolynomial.C (MvPolynomial.X (some none))) = C (C X) := by
  simp [curvePolynomialEquiv, curveVariableEquiv, coefficientVariable]

@[simp] theorem curvePolynomialEquiv_coeff (K σ : Type*) [CommRing K] (s : σ) :
    curvePolynomialEquiv K σ (MvPolynomial.C (MvPolynomial.X (some (some s)))) =
      C (C (C (C (C (MvPolynomial.X s))))) := by
  simp [curvePolynomialEquiv, curveVariableEquiv, coefficientVariable]

/-- A ternary form whose pure `x` and `y` coefficients are the two distinguished
variables and whose other coefficients have labels given by `c`. -/
def genericCurvePolynomial (K : Type*) [CommRing K] {σ : Type*}
    (a : ℕ) (c : TernaryRemainderIndex a → σ) : CurvePolynomialRing K σ :=
  MvPolynomial.C (MvPolynomial.X none) * MvPolynomial.X 0 ^ a +
    (MvPolynomial.C (MvPolynomial.X (some none)) * MvPolynomial.X 1 ^ a +
      ∑ j : Fin a, MvPolynomial.C (MvPolynomial.X (some (some (c (Sum.inl j))))) *
        MvPolynomial.X 2 ^ (a - j.val) * MvPolynomial.X 1 ^ j.val) +
    ∑ i : Fin (a - 1), ∑ j : Fin (a - i.val),
      MvPolynomial.C (MvPolynomial.X (some (some (c (Sum.inr ⟨i, j⟩))))) *
        MvPolynomial.X 2 ^ (a - (i.val + 1) - j.val) * MvPolynomial.X 1 ^ j.val *
        MvPolynomial.X 0 ^ (i.val + 1)

theorem genericCurvePolynomial_isHomogeneous (K : Type*) [CommRing K] {σ : Type*}
    (a : ℕ) (c : TernaryRemainderIndex a → σ) :
    (genericCurvePolynomial K a c).IsHomogeneous a := by
  classical
  unfold genericCurvePolynomial
  apply MvPolynomial.IsHomogeneous.add
  · apply MvPolynomial.IsHomogeneous.add
    · exact MvPolynomial.isHomogeneous_C_mul_X_pow _ _ _
    · apply MvPolynomial.IsHomogeneous.add
      · exact MvPolynomial.isHomogeneous_C_mul_X_pow _ _ _
      · apply MvPolynomial.IsHomogeneous.sum
        intro j _
        have h := (MvPolynomial.isHomogeneous_C_mul_X_pow
          (MvPolynomial.X (R := K) (some (some (c (Sum.inl j))))) (2 : Fin 3) (a - j.val)).mul
          (MvPolynomial.isHomogeneous_X_pow 1 j.val)
        simpa only [Nat.sub_add_cancel j.isLt.le] using h
  · apply MvPolynomial.IsHomogeneous.sum
    intro i _
    apply MvPolynomial.IsHomogeneous.sum
    intro j _
    have h := ((MvPolynomial.isHomogeneous_C_mul_X_pow
      (MvPolynomial.X (R := K) (some (some (c (Sum.inr ⟨i, j⟩))))) (2 : Fin 3)
      (a - (i.val + 1) - j.val)).mul (MvPolynomial.isHomogeneous_X_pow 1 j.val)).mul
      (MvPolynomial.isHomogeneous_X_pow 0 (i.val + 1))
    convert h using 1
    have hi := i.isLt
    have hj := j.isLt
    omega

/-- Setting the coordinates to zero kills the generic polynomial of positive degree. -/
theorem genericCurvePolynomial_eval_zero (K : Type*) [CommRing K] {σ : Type*}
    (a : ℕ) (ha : 0 < a) (c : TernaryRemainderIndex a → σ) :
    MvPolynomial.eval (fun _ => 0) (genericCurvePolynomial K a c) = 0 := by
  classical
  simp only [genericCurvePolynomial, map_add, map_mul, map_pow, map_sum,
    MvPolynomial.eval_C, MvPolynomial.eval_X, zero_pow ha.ne', mul_zero, zero_add,
    zero_pow (Nat.succ_ne_zero _), Finset.sum_const_zero, add_zero]
  apply Finset.sum_eq_zero
  intro j _
  have hz : a - j.val ≠ 0 := Nat.sub_ne_zero_of_lt j.isLt
  simp [zero_pow hz]

/-- The equation becomes linear in the coefficient of `x ^ a`. -/
theorem curvePolynomialEquiv_genericCurvePolynomial (K : Type*) [CommRing K] {σ : Type*}
    (a : ℕ) (c : TernaryRemainderIndex a → σ) :
    curvePolynomialEquiv K σ (genericCurvePolynomial K a c) =
      (C ((X : (MvPolynomial σ K)[X][X][X][X]) ^ a) * X +
        C (genericTernaryRemainder K a c) : NestedCurveRing K σ) := by
  classical
  simp only [genericCurvePolynomial, genericTernaryRemainder, genericBinaryRemainder,
    map_sum, map_add, map_mul, map_pow, curvePolynomialEquiv_X₀, curvePolynomialEquiv_X₁,
    curvePolynomialEquiv_X₂, curvePolynomialEquiv_coeff₀, curvePolynomialEquiv_coeff₁,
    curvePolynomialEquiv_coeff, Function.comp_apply]
  ac_rfl

/-- The two presentations induce the corresponding quotient-ring isomorphism. -/
def curveQuotientPresentationEquiv (K : Type*) [CommRing K] {σ : Type*}
    (a : ℕ) (c : TernaryRemainderIndex a → σ) :
    CurvePolynomialRing K σ ⧸ Ideal.span {genericCurvePolynomial K a c} ≃+*
      NestedCurveRing K σ ⧸ Ideal.span
        {C ((X : (MvPolynomial σ K)[X][X][X][X]) ^ a) * X +
          C (genericTernaryRemainder K a c)} := by
  refine Ideal.quotientEquiv _ _ (curvePolynomialEquiv K σ) ?_
  rw [Ideal.map_span, Set.image_singleton, RingEquiv.coe_toRingHom,
    curvePolynomialEquiv_genericCurvePolynomial]

end FrobergFour.Mixed

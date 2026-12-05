module

public import Mathlib.RingTheory.Coprime.Lemmas
public import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-! Primeness of a generic binary relation in a distinguished coefficient. -/

@[expose] public section

open Polynomial

namespace FrobergFour.Mixed

/-- A linear polynomial with leading coefficient a power of a prime is prime
when its constant coefficient is not divisible by that prime. -/
theorem prime_C_pow_mul_X_add_C {R : Type*} [CommRing R] [IsDomain R]
    [UniqueFactorizationMonoid R] {p q : R} (hp : Prime p) (hq : ¬ p ∣ q) (a : ℕ) :
    Prime (C (p ^ a) * X + C q : R[X]) :=
  UniqueFactorizationMonoid.irreducible_iff_prime.mp
    (irreducible_C_mul_X_add_C (pow_ne_zero a hp.ne_zero)
      (hp.irreducible.isRelPrime_iff_not_dvd.mpr hq).pow_left)

/-- The relation for a binary form is prime when its distinguished coefficient
multiplies a pure power and the remaining form has a nonzero coefficient at
the opposite pure power. Here the inner polynomial variable is the first
coordinate and the outer variable is the distinguished coefficient. -/
theorem prime_binary_relation {R : Type*} [CommRing R] [IsDomain R]
    [UniqueFactorizationMonoid R] (a : ℕ) {q : R[X]} (hq : q.coeff 0 ≠ 0) :
    Prime (C ((X : R[X]) ^ a) * X + C q : R[X][X]) :=
  prime_C_pow_mul_X_add_C prime_X (fun h => hq (X_dvd_iff.mp h)) a

/-- The generic degree-`a` binary form omitting the pure power of the first
coordinate. The coefficient variables have labels `c i`, and the two nested
polynomial variables are the second and first coordinates, respectively. -/
noncomputable def genericBinaryRemainder (K : Type*) [CommRing K] {σ : Type*}
    (a : ℕ) (c : Fin a → σ) : (MvPolynomial σ K)[X][X] :=
  ∑ i : Fin a, C (C (MvPolynomial.X (c i)) * X ^ (a - i.val)) * X ^ i.val

theorem genericBinaryRemainder_coeff_zero (K : Type*) [CommRing K] {σ : Type*}
    (a : ℕ) (ha : 0 < a) (c : Fin a → σ) :
    (genericBinaryRemainder K a c).coeff 0 = C (MvPolynomial.X (c ⟨0, ha⟩)) * X ^ a := by
  classical
  simp only [genericBinaryRemainder, finsetSum_coeff, coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single (⟨0, ha⟩ : Fin a)]
  · simp
  · intro i _ hi
    have hi' : 0 ≠ i.val := fun h => hi (Fin.ext h.symm)
    simp [hi']
  · simp

theorem genericBinaryRemainder_coeff_zero_ne_zero (K : Type*) [CommRing K]
    [IsDomain K] {σ : Type*} (a : ℕ) (ha : 0 < a) (c : Fin a → σ) :
    (genericBinaryRemainder K a c).coeff 0 ≠ 0 := by
  rw [genericBinaryRemainder_coeff_zero K a ha c]
  exact mul_ne_zero (C_ne_zero.mpr (MvPolynomial.X_ne_zero _)) (pow_ne_zero _ X_ne_zero)

set_option maxSynthPendingDepth 4 in
/-- The universal binary form is prime in the polynomial ring containing its
coefficient variables and its two coordinate variables. -/
theorem prime_generic_binary (K : Type*) [Field K] {σ : Type*}
    (a : ℕ) (ha : 0 < a) (c : Fin a → σ) :
    Prime (C ((X : (MvPolynomial σ K)[X][X]) ^ a) * X + C (genericBinaryRemainder K a c) :
      (MvPolynomial σ K)[X][X][X]) :=
  prime_binary_relation a (genericBinaryRemainder_coeff_zero_ne_zero K a ha c)

/-- Labels of the monomials in a ternary form other than the pure powers of
the first and second coordinates. The left summand has first exponent zero.
The right summand has first exponent `i + 1` and second exponent `j`. -/
abbrev TernaryRemainderIndex (a : ℕ) := Fin a ⊕ (Σ i : Fin (a - 1), Fin (a - i.val))

set_option maxSynthPendingDepth 5 in
/-- The degree-`a` ternary form with its first pure power omitted. The nested
variables, from innermost to outermost, are `z`, `y`, the coefficient of
`y ^ a`, and `x`. The other coefficients have labels given by `c`. -/
noncomputable def genericTernaryRemainder (K : Type*) [CommRing K] {σ : Type*}
    (a : ℕ) (c : TernaryRemainderIndex a → σ) : (MvPolynomial σ K)[X][X][X][X] :=
  C (C ((X : (MvPolynomial σ K)[X][X]) ^ a) * X +
    C (genericBinaryRemainder K a (c ∘ Sum.inl))) +
  ∑ i : Fin (a - 1), ∑ j : Fin (a - i.val),
    C (C (C (C (MvPolynomial.X (c (Sum.inr ⟨i, j⟩))) * X ^ (a - (i.val + 1) - j.val)) *
      X ^ j.val)) * X ^ (i.val + 1)

set_option maxSynthPendingDepth 5 in
@[simp]
theorem genericTernaryRemainder_eval_zero (K : Type*) [CommRing K] {σ : Type*}
    (a : ℕ) (c : TernaryRemainderIndex a → σ) :
    (genericTernaryRemainder K a c).eval 0 =
      C ((X : (MvPolynomial σ K)[X][X]) ^ a) * X +
        C (genericBinaryRemainder K a (c ∘ Sum.inl)) := by
  classical
  simp [genericTernaryRemainder, eval_finsetSum]

set_option maxSynthPendingDepth 5 in
theorem prime_generic_ternary_remainder_eval_zero (K : Type*) [Field K] {σ : Type*}
    (a : ℕ) (ha : 0 < a) (c : TernaryRemainderIndex a → σ) :
    Prime ((genericTernaryRemainder K a c).eval 0) := by
  rw [genericTernaryRemainder_eval_zero]
  exact prime_generic_binary K a ha (c ∘ Sum.inl)

end FrobergFour.Mixed

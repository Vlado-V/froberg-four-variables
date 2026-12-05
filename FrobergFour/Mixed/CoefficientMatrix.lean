module

public import FrobergFour.Mixed.Multiplication
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.StdBasis

/-! The universal multiplication matrix and its specialization to the actual
degreewise linear map. The monomial-basis calculations are adapted from the
earlier equal-degree Fröberg formalization's universal matrix bridge. -/

@[expose] public section

noncomputable section

open scoped BigOperators

namespace FrobergFourMixed

open Module MvPolynomial

abbrev MultiplierMonomial (n d t : ℕ) := {_m : Sym (Fin n) (t - d) // d ≤ t}

abbrev MultiplicationColumn (n : ℕ) {r : ℕ} (d : Fin r → ℕ) (t : ℕ) :=
  Σ i : Fin r, MultiplierMonomial n (d i) t

def monomialExponent (n t : ℕ) (m : Sym (Fin n) t) : Fin n →₀ ℕ :=
  (Sym.equivNatSum (Fin n) t m).val

theorem monomialExponent_injective (n t : ℕ) : Function.Injective (monomialExponent n t) :=
  fun _ _ h => (Sym.equivNatSum (Fin n) t).injective (Subtype.ext h)

variable {K : Type*} [Field K] {n r : ℕ}

private theorem basis_transport_repr {V J : Type*} [AddCommGroup V] [Module K V]
    (P Q : Submodule K V) (h : P = Q) (b : Basis J K Q) (T : J → V → K)
    (hb : ∀ p i, b.repr p i = T i p.val) (p : P) (i : J) :
    ((congrArg (fun S : Submodule K V => Basis J K S) h).mpr b).repr p i = T i p.val := by
  subst Q
  exact hb p i

theorem formsBasis_equivFun_coeff {t : ℕ} (p : Forms K n t) (s : Sym (Fin n) t) :
    (formsBasis K n t).equivFun p s = p.val.coeff (monomialExponent n t s) := by
  rw [Basis.equivFun_apply]
  have h := basis_transport_repr (Forms K n t) _
      (homogeneousSubmodule_eq_finsupp_supported (Fin n) K t)
      ((basisRestrictSupport K {a : Fin n →₀ ℕ | a.degree = t}).reindex
        (Sym.equivNatSum (Fin n) t).symm)
      (fun s p => p.coeff (monomialExponent n t s)) (fun _ _ => rfl) p s
  simpa only [formsBasis, eq_mpr_eq_cast, id_eq] using h

theorem formsBasis_val {t : ℕ} (s : Sym (Fin n) t) :
    (formsBasis K n t s).val = monomial (monomialExponent n t s) (1 : K) := by
  classical
  let v : Forms K n t :=
    ⟨monomial (monomialExponent n t s) 1,
      isHomogeneous_monomial 1 (Sym.equivNatSum (Fin n) t s).property⟩
  have hv : v = formsBasis K n t s := by
    apply (formsBasis K n t).equivFun.injective
    funext a
    rw [formsBasis_equivFun_coeff, Basis.equivFun_self]
    simp [v, coeff_monomial, (monomialExponent_injective n t).eq_iff]
  exact congrArg Subtype.val hv.symm

theorem coefficientForms_val_sum {d : Fin r → ℕ} (a : CoefficientIndex n d → K) (i : Fin r) :
    (coefficientForms K n d a i).val =
      ∑ s : Sym (Fin n) (d i), monomial (monomialExponent n (d i) s) (a ⟨i, s⟩) := by
  classical
  simp [coefficientForms, Basis.equivFun_symm_apply, formsBasis_val,
    MvPolynomial.smul_monomial, smul_eq_mul]

def transportBasis {J : Type*} {P Q : Submodule K (Poly K n)}
    (h : P = Q) (b : Basis J K Q) : Basis J K P :=
  (congrArg (fun S : Submodule K (Poly K n) => Basis J K S) h).mpr b

private theorem transportBasis_val {J : Type*} {P Q : Submodule K (Poly K n)}
    (h : P = Q) (b : Basis J K Q) (j : J) :
    (transportBasis h b j).val = (b j).val := by
  subst Q
  rfl

def multiplierBasis (K : Type*) [Field K] (n d t : ℕ) :
    Basis (MultiplierMonomial n d t) K (Multipliers K n d t) :=
  if h : d ≤ t then
    transportBasis (P := Multipliers K n d t) (ite_eq_left h)
      ((formsBasis K n (t - d)).reindex
      (Equiv.subtypeUnivEquiv (fun _ => h)).symm)
  else by
    letI : IsEmpty (MultiplierMonomial n d t) := ⟨fun m => h m.property⟩
    exact transportBasis (P := Multipliers K n d t) (ite_eq_right h)
      (Basis.empty (⊥ : Submodule K (Poly K n)))

theorem multiplierBasis_val {d t : ℕ} (s : MultiplierMonomial n d t) :
    (multiplierBasis K n d t s).val = monomial (monomialExponent n (t - d) s.val) (1 : K) := by
  rw [multiplierBasis, dite_eq_left s.property]
  refine (transportBasis_val (P := Multipliers K n d t) (ite_eq_left s.property) _ s).trans ?_
  rw [Basis.reindex_apply]
  exact formsBasis_val s.val

def sourceBasis (K : Type*) [Field K] (n : ℕ) (d : Fin r → ℕ) (t : ℕ) :
    Basis (MultiplicationColumn n d t) K ((i : Fin r) → Multipliers K n (d i) t) :=
  Pi.basis (fun i => multiplierBasis K n (d i) t)

/-- Each entry is the coefficient of the target monomial in the corresponding
universal generator times a single multiplier monomial. -/
def universalMultiplicationMatrix (R : Type*) [CommSemiring R] (n : ℕ)
    (d : Fin r → ℕ) (t : ℕ) :
    Matrix (Sym (Fin n) t) (MultiplicationColumn n d t)
      (MvPolynomial (CoefficientIndex n d) R) := by
  classical
  exact fun row col => ∑ s : Sym (Fin n) (d col.1),
    if monomialExponent n (d col.1) s +
        monomialExponent n (t - d col.1) col.2.val = monomialExponent n t row then
      X ⟨col.1, s⟩ else 0

theorem universalMultiplicationMatrix_eval {R : Type*} [CommSemiring R] (φ : R →+* K)
    {d : Fin r → ℕ} (t : ℕ) (a : CoefficientIndex n d → K)
    (row : Sym (Fin n) t) (col : MultiplicationColumn n d t) :
    eval₂ φ a (universalMultiplicationMatrix R n d t row col) =
      ∑ s : Sym (Fin n) (d col.1),
        if monomialExponent n (d col.1) s +
            monomialExponent n (t - d col.1) col.2.val = monomialExponent n t row then
          a ⟨col.1, s⟩ else 0 := by
  classical
  simp only [universalMultiplicationMatrix, eval₂_sum]
  apply Finset.sum_congr rfl
  intro s _
  split_ifs <;> simp

theorem universalMultiplicationMatrix_specialization_eq_toMatrix
    {R : Type*} [CommSemiring R] (φ : R →+* K) {d : Fin r → ℕ} (t : ℕ)
    (a : CoefficientIndex n d → K) :
    (universalMultiplicationMatrix R n d t).map (eval₂ φ a) =
      LinearMap.toMatrix (sourceBasis K n d t) (formsBasis K n t)
        (multiplication (coefficientForms K n d a) t) := by
  classical
  ext row col
  rw [Matrix.map_apply, universalMultiplicationMatrix_eval, LinearMap.toMatrix_apply,
    ← Basis.equivFun_apply, formsBasis_equivFun_coeff]
  have hval : (multiplication (coefficientForms K n d a) t
      (sourceBasis K n d t col)).val =
      (coefficientForms K n d a col.1).val *
        monomial (monomialExponent n (t - d col.1) col.2.val) 1 := by
    rw [multiplication_val, sourceBasis, Pi.basis_apply, Finset.sum_eq_single col.1]
    · simp [multiplierBasis_val]
    · intro i _ hi
      simp [hi]
    · simp
  rw [hval, coefficientForms_val_sum, Finset.sum_mul, coeff_sum]
  simp [monomial_mul_monomial, coeff_monomial]

theorem universalMultiplicationMatrix_specialization_rank
    {R : Type*} [CommSemiring R] (φ : R →+* K) {d : Fin r → ℕ} (t : ℕ)
    (a : CoefficientIndex n d → K) :
    ((universalMultiplicationMatrix R n d t).map (eval₂ φ a)).rank =
      finrank K (multiplication (coefficientForms K n d a) t).range := by
  classical
  rw [universalMultiplicationMatrix_specialization_eq_toMatrix,
    Matrix.rank_eq_finrank_range_toLin _ (formsBasis K n t) (sourceBasis K n d t),
    Matrix.toLin_toMatrix]

theorem hilbertFunction_add_universalRank
    {R : Type*} [CommSemiring R] (φ : R →+* K) {d : Fin r → ℕ} (t : ℕ)
    (a : CoefficientIndex n d → K) :
    hilbertFunction K n (degreeIdeal K n d (coefficientForms K n d a)) t +
      ((universalMultiplicationMatrix R n d t).map (eval₂ φ a)).rank =
      (n + t - 1).choose t := by
  rw [universalMultiplicationMatrix_specialization_rank]
  exact hilbertFunction_add_rank (coefficientForms K n d a) t

end FrobergFourMixed

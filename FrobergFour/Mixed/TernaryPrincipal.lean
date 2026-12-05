module

public import FrobergFour.Mixed.CoefficientMatrix
public import FrobergFour.Mixed.MonomialCIHilbert
public import FrobergFour.Mixed.TernaryMonomialShift
public import FrobergFour.Mixed.TernaryProfiles
public import Mathlib.RingTheory.AlgebraicIndependent.Basic

/-! The initial profile and Hilbert function of a generic principal ideal. -/

@[expose] public section

noncomputable section

namespace FrobergFour.Mixed.Ternary

open FrobergFourMixed MvPolynomial

variable {K : Type*} [Field K]

theorem degreeIdeal_fin_one_eq_span {d : Fin 1 → ℕ}
    (f : (i : Fin 1) → Forms K 3 (d i)) :
    degreeIdeal K 3 d f = Ideal.span {(f 0).val} := by
  unfold degreeIdeal
  congr 1
  ext p
  constructor
  · rintro ⟨i, rfl⟩
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    exact Set.mem_singleton _
  · intro hp
    refine ⟨0, ?_⟩
    exact (Set.mem_singleton_iff.mp hp).symm

/-- The coefficient of the highest pure power in any generic ternary form
is its own algebraically independent coordinate. -/
theorem coefficientForms_thirdPowerCoeff_ne_zero [CharZero K] {r : ℕ} {d : Fin r → ℕ}
    {b : CoefficientIndex 3 d → K} (hb : AlgebraicIndependent ℚ b) (i : Fin r) :
    (coefficientForms K 3 d b i).val.coeff (Finsupp.single 2 (d i)) ≠ 0 := by
  let p : Sym (Fin 3) (d i) := (Sym.equivNatSum (Fin 3) (d i)).symm
    ⟨Finsupp.single 2 (d i), Finsupp.degree_single _ _⟩
  have h := formsBasis_equivFun_coeff (coefficientForms K 3 d b i) p
  rw [coefficientForms, LinearEquiv.apply_symm_apply] at h
  have hp : monomialExponent 3 (d i) p = Finsupp.single 2 (d i) := by
    simp [p, monomialExponent]
  rw [hp] at h
  exact h ▸ hb.ne_zero ⟨i, p⟩

theorem hilbertFunction_eq_of_homogeneousLeadingExponents_eq {I J : Ideal (Poly K 3)}
    (h : homogeneousLeadingExponents I = homogeneousLeadingExponents J) (k : ℕ) :
    hilbertFunction K 3 I k = hilbertFunction K 3 J k := by
  have hlead : leadingCoordinates (idealCoefficientSpace I k) =
      leadingCoordinates (idealCoefficientSpace J k) := by
    ext p
    rw [mem_leadingCoordinates_ideal_iff, mem_leadingCoordinates_ideal_iff, h]
  rw [hilbertFunction_eq_card_standardCells, hilbertFunction_eq_card_standardCells, hlead]

/-- The principal ideal has the same degreewise Hilbert function as its
leading pure-power ideal. -/
theorem hilbertFunction_principal_eq_predicted {d : Fin 1 → ℕ}
    (f : (i : Fin 1) → Forms K 3 (d i))
    (hf : (f 0).val.coeff (Finsupp.single 2 (d 0)) ≠ 0) (k : ℕ) :
    hilbertFunction K 3 (degreeIdeal K 3 d f) k = predictedHilbertFunction 3 d k := by
  let e : Fin 1 ↪ Fin 3 := ⟨fun _ => 2, fun _ _ _ => Subsingleton.elim _ _⟩
  let g := MonomialCI.coordinatePowerTuple K e d
  have hg : (g 0).val.coeff (Finsupp.single 2 (d 0)) ≠ 0 := by
    change ((MvPolynomial.X 2 : Poly K 3) ^ d 0).coeff (Finsupp.single 2 (d 0)) ≠ 0
    simp [X_pow_eq_monomial]
  have hlead : homogeneousLeadingExponents (degreeIdeal K 3 d f) =
      homogeneousLeadingExponents (degreeIdeal K 3 d g) := by
    rw [degreeIdeal_fin_one_eq_span f, degreeIdeal_fin_one_eq_span g,
      homogeneousLeadingExponents_span_singleton_form (f 0) hf,
      homogeneousLeadingExponents_span_singleton_form (g 0) hg]
  exact (hilbertFunction_eq_of_homogeneousLeadingExponents_eq hlead k).trans
    (MonomialCI.coordinatePower_hilbertFunction K (by decide) e d k)

/-- For the first algebraically independent generator, the excluded cells
are those divisible by its third pure power. -/
theorem genericPrincipal_sliceRepresents [CharZero K] {d : Fin 1 → ℕ}
    {b : CoefficientIndex 3 d → K} (hb : AlgebraicIndependent ℚ b) :
    SliceRepresents (homogeneousLeadingExponents (degreeIdeal K 3 d (coefficientForms K 3 d b)))
      (fun k j => min (d 0) (sliceWidth k j)) := by
  rw [degreeIdeal_fin_one_eq_span,
    homogeneousLeadingExponents_span_singleton_form _ (coefficientForms_thirdPowerCoeff_ne_zero hb 0)]
  intro k p
  exact thirdPower_standard_iff p

/-- The one-generator base case of the exact positive-truncated Hilbert formula. -/
theorem genericPrincipal_hilbertFunction_eq_predicted [CharZero K] {d : Fin 1 → ℕ}
    {b : CoefficientIndex 3 d → K} (hb : AlgebraicIndependent ℚ b) (k : ℕ) :
    hilbertFunction K 3 (degreeIdeal K 3 d (coefficientForms K 3 d b)) k =
      predictedHilbertFunction 3 d k :=
  hilbertFunction_principal_eq_predicted _ (coefficientForms_thirdPowerCoeff_ne_zero hb 0) k

end FrobergFour.Mixed.Ternary

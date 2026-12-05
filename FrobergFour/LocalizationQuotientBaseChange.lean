module

public import FrobergFour.IncidenceLocalization
public import Mathlib.RingTheory.Localization.Basic
public import Mathlib.RingTheory.Localization.FractionRing

/- Reused from the earlier equal-degree Fröberg development by Vlado Vojdanovski. -/

@[expose] public section

/-!
# Coefficient localization commutes with the actual polynomial quotient

The base-changed ring is explicitly the polynomial ring over the localized
coefficient ring, divided by the mapped ideal. Its natural map from the
original polynomial quotient is proved to be a localization. The same holds
after inverting a chart polynomial in both rings.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace FrobergFour.LocalizationQuotientBaseChange

open MvPolynomial

attribute [local instance] MvPolynomial.algebraMvPolynomial

variable {R F σ : Type*} [CommRing R] [CommRing F] [Algebra R F]

/-- The extended ideal in the actual polynomial ring over the new coefficients. -/
def extendedIdeal (F : Type*) [CommRing F] [Algebra R F] (J : Ideal (MvPolynomial σ R)) :
    Ideal (MvPolynomial σ F) := J.map (MvPolynomial.map (algebraMap R F))

abbrev Source (J : Ideal (MvPolynomial σ R)) := MvPolynomial σ R ⧸ J

/-- The actual coefficient-base-changed quotient, with no replacement by an
abstract ring assumed isomorphic to it. -/
abbrev Target (F : Type*) [CommRing F] [Algebra R F] (J : Ideal (MvPolynomial σ R)) :=
  MvPolynomial σ F ⧸ extendedIdeal F J

/-- The canonical quotient map induced by coefficient extension. -/
def quotientMap (F : Type*) [CommRing F] [Algebra R F] (J : Ideal (MvPolynomial σ R)) :
    Source J →+* Target F J :=
  Ideal.quotientMap (extendedIdeal F J) (MvPolynomial.map (algebraMap R F))
    Ideal.le_comap_map

instance quotientAlgebra (J : Ideal (MvPolynomial σ R)) : Algebra (Source J) (Target F J) :=
  (quotientMap F J).toAlgebra

@[simp] theorem algebraMap_mk (J : Ideal (MvPolynomial σ R)) (p : MvPolynomial σ R) :
    algebraMap (Source J) (Target F J) (Ideal.Quotient.mk J p) =
      Ideal.Quotient.mk (extendedIdeal F J) (MvPolynomial.map (algebraMap R F) p) := rfl

@[simp] theorem algebraMap_coefficient (J : Ideal (MvPolynomial σ R)) (r : R) :
    algebraMap (Source J) (Target F J) (Ideal.Quotient.mk J (C r)) =
      Ideal.Quotient.mk (extendedIdeal F J) (C (algebraMap R F r)) := by
  rw [algebraMap_mk, MvPolynomial.map_C]

@[simp] theorem algebraMap_variable (J : Ideal (MvPolynomial σ R)) (i : σ) :
    algebraMap (Source J) (Target F J) (Ideal.Quotient.mk J (X i)) =
      Ideal.Quotient.mk (extendedIdeal F J) (X i) := by
  rw [algebraMap_mk, MvPolynomial.map_X]

instance coefficientQuotientTower (J : Ideal (MvPolynomial σ R)) :
    IsScalarTower R (Source J) (Target F J) :=
  IsScalarTower.of_algebraMap_eq' (R := R) (S := Source J) (A := Target F J) <| by
    apply RingHom.ext
    intro r
    change Ideal.Quotient.mk (extendedIdeal F J) (C (algebraMap R F r)) =
      algebraMap (Source J) (Target F J) (Ideal.Quotient.mk J (C r))
    rw [algebraMap_coefficient]

/-- Images of coefficient denominators in the actual polynomial quotient. -/
def coefficientDenominators (M : Submonoid R) (J : Ideal (MvPolynomial σ R)) :
    Submonoid (Source J) :=
  (M.map (C : R →+* MvPolynomial σ R)).map (Ideal.Quotient.mk J)

/-- These are exactly the denominators mapped under `mk ∘ C`. -/
theorem coefficientDenominators_eq (M : Submonoid R) (J : Ideal (MvPolynomial σ R)) :
    coefficientDenominators M J = M.map ((Ideal.Quotient.mk J).comp (C : R →+* MvPolynomial σ R)) := by
  ext x
  constructor
  · rintro ⟨p, ⟨r, hr, rfl⟩, rfl⟩
    exact ⟨r, hr, rfl⟩
  · rintro ⟨r, hr, rfl⟩
    exact ⟨C r, ⟨r, hr, rfl⟩, rfl⟩

/-- Localizing the coefficient ring commutes with quotienting the polynomial
ring by its actual extended ideal. -/
instance target_isLocalization (M : Submonoid R) [IsLocalization M F]
    (J : Ideal (MvPolynomial σ R)) : IsLocalization (coefficientDenominators M J) (Target F J) := by
  have : IsLocalization (M.map (C : R →+* MvPolynomial σ R)) (MvPolynomial σ F) :=
    MvPolynomial.isLocalization M F
  apply IsLocalization.of_surjective (M.map (C : R →+* MvPolynomial σ R))
    (MvPolynomial σ F) (Ideal.Quotient.mk J) Ideal.Quotient.mk_surjective
    (Ideal.Quotient.mk (extendedIdeal F J)) Ideal.Quotient.mk_surjective
  · apply RingHom.ext
    intro p
    change Ideal.Quotient.mk (extendedIdeal F J)
        (algebraMap (MvPolynomial σ R) (MvPolynomial σ F) p) =
      algebraMap (Source J) (Target F J) (Ideal.Quotient.mk J p)
    rw [algebraMap_mk, MvPolynomial.algebraMap_def]
  · rw [Ideal.mk_ker, Ideal.mk_ker, MvPolynomial.algebraMap_def]
    exact le_rfl

/-- In particular the actual quotient over the coefficient fraction field is
obtained by inverting all nonzero original coefficient scalars. -/
theorem target_isLocalization_fraction [IsDomain R] [IsFractionRing R F]
    (J : Ideal (MvPolynomial σ R)) :
    IsLocalization ((nonZeroDivisors R).map
      ((Ideal.Quotient.mk J).comp (C : R →+* MvPolynomial σ R))) (Target F J) := by
  rw [← coefficientDenominators_eq]
  infer_instance

/-- The original chart ring, with its actual quotient class of `f` inverted. -/
abbrev AwaySource (J : Ideal (MvPolynomial σ R)) (f : MvPolynomial σ R) :=
  Localization.Away (Ideal.Quotient.mk J f)

/-- The actual base-changed chart ring, with the image of the same polynomial
inverted after coefficient extension and quotienting. -/
abbrev AwayTarget (F : Type*) [CommRing F] [Algebra R F]
    (J : Ideal (MvPolynomial σ R)) (f : MvPolynomial σ R) :=
  Localization.Away (Ideal.Quotient.mk (extendedIdeal F J)
    (MvPolynomial.map (algebraMap R F) f))

instance awayTarget_powers_isLocalization
    (J : Ideal (MvPolynomial σ R)) (f : MvPolynomial σ R) :
    IsLocalization (Algebra.algebraMapSubmonoid (Target F J)
      (Submonoid.powers (Ideal.Quotient.mk J f))) (AwayTarget F J f) := by
  change IsLocalization ((Submonoid.powers (Ideal.Quotient.mk J f)).map
    (algebraMap (Source J) (Target F J))) (AwayTarget F J f)
  rw [Submonoid.map_powers, algebraMap_mk]
  infer_instance

/-- The canonical map between the two actual principal-open rings. -/
instance awayAlgebra (J : Ideal (MvPolynomial σ R)) (f : MvPolynomial σ R) :
    Algebra (AwaySource J f) (AwayTarget F J f) :=
  localizationAlgebra (Submonoid.powers (Ideal.Quotient.mk J f)) (Target F J)

instance awayTower (J : Ideal (MvPolynomial σ R)) (f : MvPolynomial σ R) :
    IsScalarTower (Source J) (AwaySource J f) (AwayTarget F J f) :=
  isScalarTower_localizationAlgebra (Submonoid.powers (Ideal.Quotient.mk J f)) (Target F J)

/-- The same coefficient denominators, now mapped into the original chart. -/
def awayCoefficientDenominators (M : Submonoid R)
    (J : Ideal (MvPolynomial σ R)) (f : MvPolynomial σ R) : Submonoid (AwaySource J f) :=
  (coefficientDenominators M J).map (algebraMap (Source J) (AwaySource J f))

/-- Localizing coefficients and inverting the chart polynomial commute.
Thus the base-changed principal-open ring is an actual further localization
of the original chart at its coefficient denominators. -/
instance awayTarget_isLocalization (M : Submonoid R) [IsLocalization M F]
    (J : Ideal (MvPolynomial σ R)) (f : MvPolynomial σ R) :
    IsLocalization (awayCoefficientDenominators M J f) (AwayTarget F J f) :=
  IsLocalization.commutes (AwaySource J f) (Target F J) (AwayTarget F J f)
    (Submonoid.powers (Ideal.Quotient.mk J f)) (coefficientDenominators M J)

/-- Denominators in the chart are precisely the images of the original
coefficient denominators under `R → P/J → (P/J)_f`. -/
theorem awayCoefficientDenominators_eq (M : Submonoid R)
    (J : Ideal (MvPolynomial σ R)) (f : MvPolynomial σ R) :
    awayCoefficientDenominators M J f = M.map
      ((algebraMap (Source J) (AwaySource J f)).comp
        ((Ideal.Quotient.mk J).comp (C : R →+* MvPolynomial σ R))) := by
  ext x
  constructor
  · rintro ⟨u, ⟨p, ⟨r, hr, rfl⟩, rfl⟩, rfl⟩
    exact ⟨r, hr, rfl⟩
  · rintro ⟨r, hr, rfl⟩
    exact ⟨Ideal.Quotient.mk J (C r), ⟨C r, ⟨r, hr, rfl⟩, rfl⟩, rfl⟩

theorem awayTarget_isLocalization_fraction [IsDomain R] [IsFractionRing R F]
    (J : Ideal (MvPolynomial σ R)) (f : MvPolynomial σ R) :
    IsLocalization ((nonZeroDivisors R).map
      ((algebraMap (Source J) (AwaySource J f)).comp
        ((Ideal.Quotient.mk J).comp (C : R →+* MvPolynomial σ R)))) (AwayTarget F J f) := by
  rw [← awayCoefficientDenominators_eq]
  infer_instance

/-- The natural ring homomorphism between the actual two chart rings. -/
def awayMap (F : Type*) [CommRing F] [Algebra R F]
    (J : Ideal (MvPolynomial σ R)) (f : MvPolynomial σ R) :
    AwaySource J f →+* AwayTarget F J f := algebraMap _ _

/-- The localization square commutes on every original quotient class. -/
@[simp] theorem awayMap_base (J : Ideal (MvPolynomial σ R)) (f : MvPolynomial σ R)
    (u : Source J) :
    awayMap F J f (algebraMap (Source J) (AwaySource J f) u) =
      algebraMap (Target F J) (AwayTarget F J f) (algebraMap (Source J) (Target F J) u) := by
  change algebraMap (AwaySource J f) (AwayTarget F J f)
    (algebraMap (Source J) (AwaySource J f) u) = _
  rw [← IsScalarTower.algebraMap_apply (Source J) (AwaySource J f) (AwayTarget F J f),
    IsScalarTower.algebraMap_apply (Source J) (Target F J) (AwayTarget F J f)]

@[simp] theorem awayMap_polynomial (J : Ideal (MvPolynomial σ R))
    (f p : MvPolynomial σ R) :
    awayMap F J f (algebraMap (Source J) (AwaySource J f) (Ideal.Quotient.mk J p)) =
      algebraMap (Target F J) (AwayTarget F J f)
        (Ideal.Quotient.mk (extendedIdeal F J) (MvPolynomial.map (algebraMap R F) p)) := by
  rw [awayMap_base, algebraMap_mk]

@[simp] theorem awayMap_coefficient (J : Ideal (MvPolynomial σ R))
    (f : MvPolynomial σ R) (r : R) :
    awayMap F J f (algebraMap (Source J) (AwaySource J f) (Ideal.Quotient.mk J (C r))) =
      algebraMap (Target F J) (AwayTarget F J f)
        (Ideal.Quotient.mk (extendedIdeal F J) (C (algebraMap R F r))) := by
  rw [awayMap_polynomial, MvPolynomial.map_C]

@[simp] theorem awayMap_variable (J : Ideal (MvPolynomial σ R))
    (f : MvPolynomial σ R) (i : σ) :
    awayMap F J f (algebraMap (Source J) (AwaySource J f) (Ideal.Quotient.mk J (X i))) =
      algebraMap (Target F J) (AwayTarget F J f)
        (Ideal.Quotient.mk (extendedIdeal F J) (X i)) := by
  rw [awayMap_polynomial, MvPolynomial.map_X]

/-- A domain quotient remains a domain after nontrivial coefficient
localization. The condition needed is on the actual base-changed quotient. -/
theorem target_isDomain (M : Submonoid R) [IsLocalization M F]
    (J : Ideal (MvPolynomial σ R)) [IsDomain (Source J)] [Nontrivial (Target F J)] :
    IsDomain (Target F J) :=
  Incidence.isDomain_of_nontrivial_localization (coefficientDenominators M J)

theorem quotientMap_injective (M : Submonoid R) [IsLocalization M F]
    (J : Ideal (MvPolynomial σ R)) [IsDomain (Source J)] [Nontrivial (Target F J)] :
    Function.Injective (quotientMap F J) :=
  Incidence.localization_injective_of_nontrivial (coefficientDenominators M J)

/-- A proved universal domain chart stays a domain on the actual coefficient
function-field chart whenever that generic chart is nontrivial. -/
theorem awayTarget_isDomain (M : Submonoid R) [IsLocalization M F]
    (J : Ideal (MvPolynomial σ R)) (f : MvPolynomial σ R)
    [IsDomain (AwaySource J f)] [Nontrivial (AwayTarget F J f)] :
    IsDomain (AwayTarget F J f) :=
  Incidence.isDomain_of_nontrivial_localization (awayCoefficientDenominators M J f)

/-- Under the same hypotheses, the canonical map of actual charts is
injective, as required to transfer identities from the universal chart. -/
theorem awayMap_injective (M : Submonoid R) [IsLocalization M F]
    (J : Ideal (MvPolynomial σ R)) (f : MvPolynomial σ R)
    [IsDomain (AwaySource J f)] [Nontrivial (AwayTarget F J f)] :
    Function.Injective (awayMap F J f) :=
  Incidence.localization_injective_of_nontrivial (awayCoefficientDenominators M J f)

/-- Fraction-field specialization of the domain statement for actual quotients. -/
theorem target_isDomain_fraction [IsDomain R] [IsFractionRing R F]
    (J : Ideal (MvPolynomial σ R)) [IsDomain (Source J)] [Nontrivial (Target F J)] :
    IsDomain (Target F J) := target_isDomain (nonZeroDivisors R) J

theorem quotientMap_injective_fraction [IsDomain R] [IsFractionRing R F]
    (J : Ideal (MvPolynomial σ R)) [IsDomain (Source J)] [Nontrivial (Target F J)] :
    Function.Injective (quotientMap F J) := quotientMap_injective (nonZeroDivisors R) J

/-- A universal domain chart transfers to the coefficient fraction field as
soon as the actual generic chart is nontrivial. -/
theorem awayTarget_isDomain_fraction [IsDomain R] [IsFractionRing R F]
    (J : Ideal (MvPolynomial σ R)) (f : MvPolynomial σ R)
    [IsDomain (AwaySource J f)] [Nontrivial (AwayTarget F J f)] :
    IsDomain (AwayTarget F J f) := awayTarget_isDomain (nonZeroDivisors R) J f

theorem awayMap_injective_fraction [IsDomain R] [IsFractionRing R F]
    (J : Ideal (MvPolynomial σ R)) (f : MvPolynomial σ R)
    [IsDomain (AwaySource J f)] [Nontrivial (AwayTarget F J f)] :
    Function.Injective (awayMap F J f) := awayMap_injective (nonZeroDivisors R) J f

end FrobergFour.LocalizationQuotientBaseChange

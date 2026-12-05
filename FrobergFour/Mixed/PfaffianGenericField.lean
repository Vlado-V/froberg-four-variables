module

public import FrobergFour.IncidenceOverlapLocalization
public import FrobergFour.LocalizationQuotientBaseChange
public import FrobergFour.Mixed.PfaffianGeometryAffine
public import Mathlib.RingTheory.Polynomial.Basic

/-! Principal charts of the actual weighted Pfaffian quotient are obtained
from the independent value-coordinate charts by adjoining the spatial
variables, translating the entry coordinates, and localizing coefficients. -/

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace FrobergFourMixed

open MvPolynomial Matrix
open FrobergFour.PfaffianResolution
open FrobergFour.LocalizationQuotientBaseChange

variable {B U : Type*} [CommRing B]

def coefficientPolynomialQuotientEquiv (U : Type*) (J : Ideal B) :
    (MvPolynomial U B ⧸ J.map C) ≃+* MvPolynomial U (B ⧸ J) :=
  (Ideal.quotEquivOfEq (by rw [MvPolynomial.ker_map, Ideal.mk_ker])).trans
    (RingHom.quotientKerEquivOfSurjective (MvPolynomial.map_surjective
      (Ideal.Quotient.mk J) Ideal.Quotient.mk_surjective))

@[simp] theorem coefficientPolynomialQuotientEquiv_mk (J : Ideal B)
    (q : MvPolynomial U B) :
    coefficientPolynomialQuotientEquiv U J (Ideal.Quotient.mk _ q) =
      MvPolynomial.map (Ideal.Quotient.mk J) q := rfl

attribute [local instance] MvPolynomial.algebraMvPolynomial

theorem polynomialAway_isLocalization (U : Type*) (g : B) :
    IsLocalization.Away (C g : MvPolynomial U B) (MvPolynomial U (Localization.Away g)) := by
  have h := MvPolynomial.isLocalization (σ := U) (Submonoid.powers g) (Localization.Away g)
  rwa [Submonoid.map_powers] at h

/-- A principal chart defined using coefficient values is unchanged by
adjoining freely varying spatial coordinates, except for the new spatial
polynomial variables. -/
def coefficientPolynomialChartEquiv (U : Type*) (J : Ideal B) (p : B) :
    Localization.Away (Ideal.Quotient.mk (J.map (C (σ := U))) (C p)) ≃+*
      MvPolynomial U (Localization.Away (Ideal.Quotient.mk J p)) := by
  let _ := polynomialAway_isLocalization U (Ideal.Quotient.mk J p)
  apply IsLocalization.ringEquivOfRingEquiv
    (M := Submonoid.powers (Ideal.Quotient.mk (J.map (C (σ := U))) (C p)))
    (T := Submonoid.powers (C (σ := U) (Ideal.Quotient.mk J p))) _ _
    (coefficientPolynomialQuotientEquiv U J)
  rw [Submonoid.map_powers]
  congr 1
  simp

theorem coefficientPolynomialChartEquiv_base (J : Ideal B) (p q : B) :
    coefficientPolynomialChartEquiv U J p
      (algebraMap (MvPolynomial U B ⧸ J.map C) _ (Ideal.Quotient.mk _ (C q))) =
      C (algebraMap (B ⧸ J) (Localization.Away (Ideal.Quotient.mk J p)) (Ideal.Quotient.mk J q)) := by
  let _ := polynomialAway_isLocalization U (Ideal.Quotient.mk J p)
  rw [coefficientPolynomialChartEquiv, IsLocalization.ringEquivOfRingEquiv_eq,
    coefficientPolynomialQuotientEquiv_mk, MvPolynomial.map_C, MvPolynomial.algebraMap_def,
    MvPolynomial.map_C]

section Weighted

variable {R I : Type*} [CommRing R] [Algebra ℚ R] {d : ℕ}
variable (tail : I → MvPolynomial U R)
variable (V : Matrix (Fin (2 * d + 1)) (Fin (2 * d + 1)) (MvPolynomial I R))

abbrev weightedValueIdeal := maximalPfaffianIdeal (MvPolynomial I R) d V

abbrev weightedSourceIdeal :=
  maximalPfaffianIdeal (AffinePfaffianRing I U R) d (affinePfaffianMatrix tail V)

/-- The same principal pivot written in the translated incidence coordinates. -/
def weightedChartPolynomial (p : MvPolynomial I R) : AffinePfaffianRing I U R :=
  affineCoefficientChange tail (C p)

theorem affinePfaffianQuotientEquiv_chart (hV : ∀ i j, V i j = -V j i)
    (p : MvPolynomial I R) :
    affinePfaffianQuotientEquiv tail V hV
        (Ideal.Quotient.mk ((weightedValueIdeal V).map C) (C p)) =
      Ideal.Quotient.mk (weightedSourceIdeal tail V) (weightedChartPolynomial tail p) := rfl

/-- A weighted incidence chart is a polynomial ring over its value-coordinate
principal chart. This is an isomorphism of the actual localized quotients. -/
def weightedIncidenceChartEquiv (hV : ∀ i j, V i j = -V j i) (p : MvPolynomial I R) :
    AwaySource (weightedSourceIdeal tail V) (weightedChartPolynomial tail p) ≃+*
      MvPolynomial U (Localization.Away (Ideal.Quotient.mk (weightedValueIdeal V) p)) := by
  let q := affinePfaffianQuotientEquiv tail V hV
  let j := Ideal.Quotient.mk ((weightedValueIdeal V).map (C (σ := U))) (C p)
  let e : AwaySource (weightedSourceIdeal tail V) (weightedChartPolynomial tail p) ≃+*
      Localization.Away j := IsLocalization.ringEquivOfRingEquiv
    (M := Submonoid.powers (Ideal.Quotient.mk (weightedSourceIdeal tail V)
      (weightedChartPolynomial tail p)))
    (T := Submonoid.powers (Ideal.Quotient.mk ((weightedValueIdeal V).map (C (σ := U))) (C p)))
    (AwaySource (weightedSourceIdeal tail V) (weightedChartPolynomial tail p)) (Localization.Away j)
    q.symm (by
      rw [Submonoid.map_powers]
      congr 1
      exact q.symm_apply_eq.mpr (affinePfaffianQuotientEquiv_chart tail V hV p).symm)
  exact e.trans (coefficientPolynomialChartEquiv U (weightedValueIdeal V) p)

set_option synthInstance.maxHeartbeats 100000 in
theorem weightedIncidenceChartEquiv_base (hV : ∀ i j, V i j = -V j i)
    (p q : MvPolynomial I R) :
    weightedIncidenceChartEquiv tail V hV p
      (algebraMap (Source (weightedSourceIdeal tail V)) _
        (Ideal.Quotient.mk (weightedSourceIdeal tail V) (weightedChartPolynomial tail q))) =
      C (algebraMap (MvPolynomial I R ⧸ weightedValueIdeal V)
        (Localization.Away (Ideal.Quotient.mk (weightedValueIdeal V) p))
        (Ideal.Quotient.mk (weightedValueIdeal V) q)) := by
  rw [weightedIncidenceChartEquiv, RingEquiv.trans_apply,
    IsLocalization.ringEquivOfRingEquiv_eq]
  have he := (affinePfaffianQuotientEquiv tail V hV).symm_apply_eq.mpr
    (affinePfaffianQuotientEquiv_chart tail V hV q).symm
  rw [he, coefficientPolynomialChartEquiv_base]

end Weighted

section Generic

variable {R I : Type*} [CommRing R] [Algebra ℚ R] [IsDomain R] {d : ℕ}
variable (tail : I → MvPolynomial U R)
variable (V : Matrix (Fin (2 * d + 1)) (Fin (2 * d + 1)) (MvPolynomial I R))

abbrev WeightedPfaffianField (I R : Type*) [CommRing R] [IsDomain R] :=
  FractionRing (MvPolynomial I R)

abbrev WeightedPfaffianFibre :=
  Target (WeightedPfaffianField I R) (weightedSourceIdeal tail V)

def weightedGenericPivot (p : MvPolynomial I R) : WeightedPfaffianFibre tail V :=
  Ideal.Quotient.mk _ (MvPolynomial.map
    (algebraMap (MvPolynomial I R) (WeightedPfaffianField I R)) (weightedChartPolynomial tail p))

/-- After inverting all nonzero coefficient scalars, the actual finite
Pfaffian quotient is a field if its value-coordinate principal charts are
domains with common overlaps and the generic pivots cover. The hypotheses
refer only to the value-coordinate quotient and to the unit cover, not to
generic primeness or reducedness. -/
theorem weightedPfaffianFibre_isField_of_charts {J : Type*} (pivots : J → MvPolynomial I R)
    (hV : ∀ i j, V i j = -V j i)
    [Nontrivial (WeightedPfaffianFibre tail V)]
    [Module.Finite (WeightedPfaffianField I R) (WeightedPfaffianFibre tail V)]
    (hcover : Ideal.span (Set.range (fun i => weightedGenericPivot tail V (pivots i))) = ⊤)
    (hDomain : ∀ i, IsDomain (Localization.Away (Ideal.Quotient.mk (weightedValueIdeal V) (pivots i))))
    (hOverlap : ∀ i j,
      algebraMap (MvPolynomial I R ⧸ weightedValueIdeal V)
        (Localization.Away (Ideal.Quotient.mk (weightedValueIdeal V) (pivots i)))
        (Ideal.Quotient.mk (weightedValueIdeal V) (pivots j)) ≠ 0) :
    IsField (WeightedPfaffianFibre tail V) := by
  let S := weightedSourceIdeal tail V
  let F := WeightedPfaffianField I R
  let p := fun i => weightedChartPolynomial tail (pivots i)
  let q := fun i => weightedGenericPivot tail V (pivots i)
  have hsource (i : J) : IsDomain (AwaySource S (p i)) := by
    let _ := hDomain i
    exact (weightedIncidenceChartEquiv tail V hV (pivots i)).toMulEquiv.isDomain _
  have htarget (i : J) (h : Nontrivial (Localization.Away (q i))) :
      IsDomain (Localization.Away (q i)) := by
    let _ : Nontrivial (AwayTarget F S (p i)) := h
    let _ := hsource i
    exact awayTarget_isDomain_fraction (F := F) S (p i)
  apply FrobergFour.IncidenceChartGluing.isField_of_nontrivial_cover F q hcover htarget
  intro i j hi _hj
  let _ : Nontrivial (AwayTarget F S (p i)) := hi
  let _ := hsource i
  let _ := htarget i hi
  apply FrobergFour.Incidence.nontrivial_overlap_of_domain_chart
  have hsrc : algebraMap (Source S) (AwaySource S (p i)) (Ideal.Quotient.mk S (p j)) ≠ 0 := by
    intro hz
    have he := congrArg (weightedIncidenceChartEquiv tail V hV (pivots i)) hz
    rw [weightedIncidenceChartEquiv_base, map_zero] at he
    exact hOverlap i j (MvPolynomial.C_injective U _ (he.trans (MvPolynomial.C_0).symm))
  have hnt := (awayMap_injective_fraction (F := F) S (p i)).ne hsrc
  rw [awayMap_polynomial, map_zero] at hnt
  exact hnt

end Generic

end FrobergFourMixed

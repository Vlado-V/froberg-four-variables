module

public import FrobergFour.IncidencePfaffianChart
public import Mathlib.RingTheory.Localization.Ideal
public import Mathlib.RingTheory.MvPolynomial.Localization

/- Reused from the earlier equal-degree Fröberg development by Vlado Vojdanovski. -/

@[expose] public section

/-!
Localization of the actual polynomial Pfaffian chart.

An even pivot need not be invertible in the coefficient ring. Inverting
its nonzero determinant gives the actual principal-open coordinate ring,
whose domain property follows from the proved Schur elimination.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace FrobergFour.Incidence

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]

/-- A nontrivial localization of a domain cannot invert zero. -/
theorem localization_denominators_regular [IsDomain R] [Nontrivial S]
    (M : Submonoid R) [IsLocalization M S] : M ≤ nonZeroDivisors R := by
  intro x hx
  apply mem_nonZeroDivisors_of_ne_zero
  intro hx0
  have hunit := IsLocalization.map_units S (⟨x, hx⟩ : M)
  change IsUnit (algebraMap R S x) at hunit
  rw [hx0, map_zero] at hunit
  exact hunit.ne_zero rfl

/-- Domain chart rings remain domains after any further localization that
is nontrivial, including localization in the base coefficient parameters. -/
theorem isDomain_of_nontrivial_localization [IsDomain R] [Nontrivial S]
    (M : Submonoid R) [IsLocalization M S] : IsDomain S :=
  IsLocalization.isDomain_of_le_nonZeroDivisors S (localization_denominators_regular (S := S) M)

theorem localization_injective_of_nontrivial [IsDomain R] [Nontrivial S]
    (M : Submonoid R) [IsLocalization M S] : Function.Injective (algebraMap R S) :=
  IsLocalization.injective S (localization_denominators_regular (S := S) M)

/-- Localizing a quotient at one element agrees with quotienting the
localization by the mapped ideal. Consequently a prime mapped ideal
proves that the actual quotient's principal-open ring is a domain. -/
theorem quotientAway_isDomain_of_map_isPrime (f : R) [IsLocalization.Away f S]
    (I : Ideal R) (hI : (I.map (algebraMap R S)).IsPrime) :
    IsDomain (Localization.Away (Ideal.Quotient.mk I f)) := by
  let J := I.map (algebraMap R S)
  let Q := S ⧸ J
  let : IsDomain Q := (Ideal.Quotient.isDomain_iff_prime J).mpr hI
  let : IsLocalization.Away (Ideal.Quotient.mk I f) Q := by
    convert (inferInstance :
      IsLocalization (Algebra.algebraMapSubmonoid (R ⧸ I) (Submonoid.powers f)) Q) using 1
    simp [Algebra.algebraMapSubmonoid, Submonoid.map_powers]
  exact (IsLocalization.algEquiv (Submonoid.powers (Ideal.Quotient.mk I f))
    (Localization.Away (Ideal.Quotient.mk I f)) Q).toMulEquiv.isDomain Q

section PolynomialChart

attribute [local instance] MvPolynomial.algebraMvPolynomial

variable (T : Type*) [CommRing T] [Algebra ℚ T] [IsDomain T]

/-- The actual quotient ring of the polynomial Pfaffian matrix, localized
at its pivot determinant, is a domain. Invertibility and primeness are
proved after localization, not supplied as hypotheses. -/
theorem polynomialPfaffianChartAway_isDomain (m : ℕ)
    (A : Matrix (Fin (2*m)) (Fin (2*m)) T)
    (B : Matrix (Fin (2*m)) (Fin 3) T)
    (e : Fin (2*m+3) ≃ Fin (2*m) ⊕ Fin 3)
    (hA : A.transpose = -A) (hdet : A.det ≠ 0) :
    IsDomain (Localization.Away (Ideal.Quotient.mk
      (polynomialPfaffianChartIdeal T m A B e) (MvPolynomial.C A.det))) := by
  let L := Localization.Away A.det
  let φ : T →+* L := algebraMap T L
  let : IsDomain L := Localization.Away.isDomain hdet
  let : Invertible (A.map φ) := Matrix.invertibleOfIsUnitDet _ (by
    change IsUnit (φ.mapMatrix A).det
    rw [← φ.map_det]
    exact IsLocalization.Away.algebraMap_isUnit A.det)
  let : IsLocalization.Away (MvPolynomial.C A.det : MvPolynomial (Fin 3) T)
      (MvPolynomial (Fin 3) L) := by
    convert (MvPolynomial.isLocalization (σ := Fin 3) (Submonoid.powers A.det) L) using 1
    rw [Submonoid.map_powers]
  have hA' : (A.map φ).transpose = -(A.map φ) := by
    funext i j
    change φ (A j i) = -φ (A i j)
    rw [show A j i = -A i j from congrArg (fun M => M i j) hA, map_neg]
  have hmap : (polynomialPfaffianChartIdeal T m A B e).map
      (algebraMap (MvPolynomial (Fin 3) T) (MvPolynomial (Fin 3) L)) =
      polynomialPfaffianChartIdeal L m (A.map φ) (B.map φ) e := by
    exact map_polynomialPfaffianChartIdeal T φ m A B e hA
  apply quotientAway_isDomain_of_map_isPrime
    (S := MvPolynomial (Fin 3) L) (MvPolynomial.C A.det)
    (polynomialPfaffianChartIdeal T m A B e)
  rw [hmap]
  exact polynomialPfaffianChartIdeal_isPrime L m (A.map φ) (B.map φ) e hA'

end PolynomialChart

end FrobergFour.Incidence

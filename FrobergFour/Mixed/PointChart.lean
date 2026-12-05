module

public import FrobergFour.Mixed.AffineChart
public import FrobergFour.Mixed.GenericChartCoefficients
public import FrobergFour.Mixed.GenericCoordinateSection
public import FrobergFour.Mixed.GenericLefschetz
public import FrobergFour.Mixed.PointChartDegree
public import FrobergFour.Mixed.QuotientGrading
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! The field of the generic projective complete intersection in its
first coordinate chart. Its degree equals the stable Hilbert value once
the chart coordinate is regular on the homogeneous quotient. -/

@[expose] public section

noncomputable section

namespace FrobergFourMixed

open MvPolynomial HomogeneousLocalization

attribute [local instance] MvPolynomial.gradedAlgebra

variable {n : ℕ}

abbrev GenericPointRing (d : Fin n → ℕ) :=
  Poly (GenericField (n + 1) d) (n + 1) ⧸ genericPointIdeal d

abbrev genericPointGradation (d : Fin n → ℕ) :=
  FrobergFour.Mixed.quotientGrade (Forms (GenericField (n + 1) d) (n + 1)) (genericPointIdeal d)

theorem genericPointIdeal_isHomogeneous (d : Fin n → ℕ) :
    (genericPointIdeal d).IsHomogeneous (Forms (GenericField (n + 1) d) (n + 1)) := by
  apply Ideal.homogeneous_span
  rintro _ ⟨i, rfl⟩
  exact ⟨d i, (coefficientForms (GenericField (n + 1) d) (n + 1) d
    (genericCoefficients (n + 1) d) i).property⟩

@[instance_reducible]
def genericPointGradedAlgebra (d : Fin n → ℕ) : GradedAlgebra (genericPointGradation d) :=
  FrobergFour.Mixed.quotientGradedAlgebra _ _ (genericPointIdeal_isHomogeneous d)

attribute [local instance] genericPointGradedAlgebra homogeneousAwayAlgebra

abbrev genericChartCoordinate (d : Fin n → ℕ) : GenericPointRing d :=
  Ideal.Quotient.mk (genericPointIdeal d) (X 0)

theorem genericChartCoordinate_mem (d : Fin n → ℕ) :
    genericChartCoordinate d ∈ genericPointGradation d 1 := by
  exact ⟨X 0, isHomogeneous_X _ _, rfl⟩

abbrev GenericPointChart (d : Fin n → ℕ) :=
  Away (genericPointGradation d) (genericChartCoordinate d)

def genericPointChartEquiv (d : Fin n → ℕ) :
    GenericPointChart d ≃+*
      Poly (GenericField (n + 1) d) n ⧸ genericDehomogeneousIdeal d :=
  (FrobergFour.Mixed.awayEquivAffineSection _ (genericChartCoordinate_mem d)).trans
    (coordinateAtOneReductionEquiv n (genericPointIdeal d)).toRingEquiv

/-- The degree-zero homogeneous localization is the actual point field. -/
theorem genericPointChart_isField (d : Fin n → ℕ) (hd : ∀ i, 0 < d i) :
    IsField (GenericPointChart d) :=
  (genericPointChartEquiv d).toMulEquiv.isField (genericDehomogeneousQuotient_isField d hd)

@[instance_reducible]
def genericPointChartField (d : Fin n → ℕ) (hd : ∀ i, 0 < d i) : Field (GenericPointChart d) :=
  (genericPointChart_isField d hd).toField

theorem genericPointGradation_eq_range (d : Fin n → ℕ) (t : ℕ) :
    genericPointGradation d t =
      (formToRingQuotient (GenericField (n + 1) d) (n + 1) (genericPointIdeal d) t).range := by
  ext q
  constructor
  · rintro ⟨p, hp, hq⟩
    exact ⟨⟨p, hp⟩, hq⟩
  · rintro ⟨p, hp⟩
    exact ⟨p, p.property, hp⟩

theorem genericPointGradation_finite (d : Fin n → ℕ) (t : ℕ) :
    Module.Finite (GenericField (n + 1) d) (genericPointGradation d t) :=
  Module.Finite.of_surjective (FrobergFour.Mixed.quotientGradeMap _ _ t)
    (FrobergFour.Mixed.quotientGradeMap_surjective _ _ t)

theorem genericPointGradation_finrank_of_socle_le (d : Fin n → ℕ) (t : ℕ)
    (ht : pointSocleDegree d ≤ t) :
    Module.finrank (GenericField (n + 1) d) (genericPointGradation d t) = ∏ i, d i := by
  rw [genericPointGradation_eq_range]
  change genericHilbertFunction (n + 1) d t = _
  exact_mod_cast (genericHilbertFunction_eq_coefficient_of_le (Nat.succ_pos n)
    (Nat.le_succ n) d t).trans (predictionCoefficient_pointChart_eq_product d t ht)

private theorem genericPointGradeStep_injective (d : Fin n → ℕ)
    (hreg : genericChartCoordinate d ∈ nonZeroDivisors (GenericPointRing d)) (t : ℕ) :
    Function.Injective (gradeStep (genericPointGradation d) (genericChartCoordinate_mem d) t) := by
  intro p q hpq
  apply Subtype.ext
  have he : genericChartCoordinate d * p.val = genericChartCoordinate d * q.val :=
    congrArg Subtype.val hpq
  apply sub_eq_zero.mp
  apply (mem_nonZeroDivisors_iff_left.mp hreg)
  rw [mul_sub, sub_eq_zero]
  exact he

/-- A homogeneous degree at or above the socle maps isomorphically
to the chart by dividing by the corresponding power of the coordinate. -/
def genericPointGradeEquivChart (d : Fin n → ℕ)
    (hreg : genericChartCoordinate d ∈ nonZeroDivisors (GenericPointRing d))
    (s : ℕ) (hs : pointSocleDegree d ≤ s) :
    genericPointGradation d s ≃ₗ[GenericField (n + 1) d] GenericPointChart d := by
  let G := genericPointGradation d
  let hL := genericChartCoordinate_mem d
  have htop := dehomogeneousPiece_top G hL s (fun t ht => by
    let _ := genericPointGradation_finite d t
    let _ := genericPointGradation_finite d (t + 1)
    have hts := hs.trans ht
    have he := (genericPointGradation_finrank_of_socle_le d t hts).trans
      (genericPointGradation_finrank_of_socle_le d (t + 1) (hts.trans (Nat.le_succ _))).symm
    exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank he).mp
      (genericPointGradeStep_injective d hreg t))
  have hsurj : Function.Surjective (dehomogenize G hL s) :=
    LinearMap.range_eq_top.mp (by simpa only [dehomogeneousPiece_nat] using htop)
  exact LinearEquiv.ofBijective (dehomogenize G hL s)
    ⟨dehomogenize_injective G hL hreg s, hsurj⟩

theorem genericPointChart_moduleFinite (d : Fin n → ℕ)
    (hreg : genericChartCoordinate d ∈ nonZeroDivisors (GenericPointRing d)) :
    Module.Finite (GenericField (n + 1) d) (GenericPointChart d) := by
  let s := pointSocleDegree d
  let _ := genericPointGradation_finite d s
  let e := genericPointGradeEquivChart d hreg s le_rfl
  exact Module.Finite.of_surjective e.toLinearMap e.surjective

/-- The homogeneous localization has dimension equal to the product of
the generator degrees. -/
theorem genericPointChart_finrank (d : Fin n → ℕ)
    (hreg : genericChartCoordinate d ∈ nonZeroDivisors (GenericPointRing d)) :
    Module.finrank (GenericField (n + 1) d) (GenericPointChart d) = ∏ i, d i :=
  (genericPointGradeEquivChart d hreg (pointSocleDegree d) le_rfl).finrank_eq.symm.trans
    (genericPointGradation_finrank_of_socle_le d _ le_rfl)

theorem genericPointChart_moduleFinite_three (d : Fin 2 → ℕ) (hd : ∀ i, 0 < d i) :
    Module.Finite (GenericField 3 d) (GenericPointChart d) :=
  genericPointChart_moduleFinite d (genericCoordinate_nonZeroDivisor_three d hd)

theorem genericPointChart_moduleFinite_four (d : Fin 3 → ℕ) (hd : ∀ i, 0 < d i) :
    Module.Finite (GenericField 4 d) (GenericPointChart d) :=
  genericPointChart_moduleFinite d (genericCoordinate_nonZeroDivisor_four d hd)

theorem genericPointChart_finrank_three (d : Fin 2 → ℕ) (hd : ∀ i, 0 < d i) :
    Module.finrank (GenericField 3 d) (GenericPointChart d) = ∏ i, d i :=
  genericPointChart_finrank d (genericCoordinate_nonZeroDivisor_three d hd)

theorem genericPointChart_finrank_four (d : Fin 3 → ℕ) (hd : ∀ i, 0 < d i) :
    Module.finrank (GenericField 4 d) (GenericPointChart d) = ∏ i, d i :=
  genericPointChart_finrank d (genericCoordinate_nonZeroDivisor_four d hd)

end FrobergFourMixed

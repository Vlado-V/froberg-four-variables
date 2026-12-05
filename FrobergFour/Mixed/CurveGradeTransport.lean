module

public import FrobergFour.Mixed.CurveCoefficientField
public import FrobergFour.Mixed.CurveIncidenceGraded
public import FrobergFour.Mixed.SectionDeformation

/-! Homogeneous quotient pieces and products after transporting the
coefficient field of the actual plane section. -/

@[expose] public section

noncomputable section

namespace FrobergFour.Mixed

open FrobergFourMixed MvPolynomial

local instance ringEquivPair {F L : Type*} [Semiring F] [Semiring L] (e : F ≃+* L) :
    RingHomInvPair e.toRingHom e.symm.toRingHom := RingHomInvPair.of_ringEquiv e

local instance ringEquivPairReverse {F L : Type*} [Semiring F] [Semiring L] (e : F ≃+* L) :
    RingHomInvPair e.symm.toRingHom e.toRingHom :=
  RingHomInvPair.symm e.toRingHom e.symm.toRingHom

section Principal

variable {F L : Type*} [Field F] [Field L] {n a : ℕ}
  (e : F ≃+* L) (p : Forms F n a) (q : Forms L n a)
  (hp : MvPolynomial.map e.toRingHom p.val = q.val)

def principalCoefficientRingEquiv : PrincipalFormQuotient p ≃+* PrincipalFormQuotient q :=
  Ideal.quotientEquiv _ _ (MvPolynomial.mapEquiv (Fin n) e) (by
    rw [Ideal.map_span, Set.image_singleton]
    exact congrArg Ideal.span (congrArg (fun x => ({x} : Set _)) hp.symm))

@[simp]
theorem principalCoefficientRingEquiv_mk (x : Poly F n) :
    principalCoefficientRingEquiv e p q hp (Ideal.Quotient.mk _ x) =
      Ideal.Quotient.mk _ (MvPolynomial.map e.toRingHom x) := rfl

/-- Coefficientwise transport preserves the scalar action semilinearly. -/
def principalCoefficientLinearEquiv :
    PrincipalFormQuotient p ≃ₛₗ[e.toRingHom] PrincipalFormQuotient q where
  toAddEquiv := (principalCoefficientRingEquiv e p q hp).toAddEquiv
  map_smul' r x := by
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    change principalCoefficientRingEquiv e p q hp (Ideal.Quotient.mk _ (r • x)) =
      Ideal.Quotient.mk _ (e r • MvPolynomial.map e.toRingHom x)
    rw [principalCoefficientRingEquiv_mk]
    congr 1
    rw [MvPolynomial.smul_eq_C_mul, MvPolynomial.smul_eq_C_mul, map_mul, map_C]
    rfl

theorem principalCoefficientLinearEquiv_map_grade (u : ℕ) :
    (principalGrade p u).map (principalCoefficientLinearEquiv e p q hp).toLinearMap =
      principalGrade q u := by
  ext z
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨MvPolynomial.map e.toRingHom x, hx.map _, rfl⟩
  · rintro ⟨z, hz, rfl⟩
    let x := MvPolynomial.map e.symm.toRingHom z
    have hx : x.IsHomogeneous u := hz.map _
    refine ⟨Ideal.Quotient.mk _ x, ⟨x, hx, rfl⟩, ?_⟩
    change principalCoefficientRingEquiv e p q hp (Ideal.Quotient.mk _ x) =
      Ideal.Quotient.mk _ z
    rw [principalCoefficientRingEquiv_mk]
    change Ideal.Quotient.mk _ ((MvPolynomial.mapEquiv (Fin n) e)
      ((MvPolynomial.mapEquiv (Fin n) e).symm z)) = _
    rw [RingEquiv.apply_symm_apply]

def principalCoefficientGradeEquiv (u : ℕ) :
    principalGrade p u ≃ₛₗ[e.toRingHom] principalGrade q u :=
  (principalCoefficientLinearEquiv e p q hp).ofSubmodules _ _
    (principalCoefficientLinearEquiv_map_grade e p q hp u)

@[simp]
theorem principalCoefficientGradeEquiv_apply (u : ℕ) (x : principalGrade p u) :
    (principalCoefficientGradeEquiv e p q hp u x).val =
      principalCoefficientRingEquiv e p q hp x.val := rfl

@[simp]
theorem principalCoefficientGradeEquiv_mk (u : ℕ) (x : Forms F n u) :
    (principalCoefficientGradeEquiv e p q hp u
      (quotientGradeMap (Forms F n) (Ideal.span {p.val}) u x)).val =
        Ideal.Quotient.mk _ (MvPolynomial.map e.toRingHom x.val) := rfl

end Principal

section CoordinatePlane

variable {F L : Type*} [Field F] [Field L] {a : ℕ}
  (e : F ≃+* L) (p : Forms F 4 a) (q : Forms L 3 a)
  (hp : MvPolynomial.map e.toRingHom (coordinateSectionForms 3 a p).val = q.val)

abbrev coefficientPlaneFixedIdeal := (Ideal.span {p.val} : Ideal (Poly F 4))
abbrev coefficientPlaneFixedGrade := quotientGrade (Forms F 4) (coefficientPlaneFixedIdeal p)
abbrev coefficientPlaneMarkedCoordinate : coefficientPlaneFixedGrade p 1 :=
  quotientGradeMap (Forms F 4) (coefficientPlaneFixedIdeal p) 1 ⟨X 0, isHomogeneous_X _ 0⟩
abbrev coefficientPlaneCoordinateIdeal :=
  Ideal.span {Ideal.Quotient.mk (coefficientPlaneFixedIdeal p) (X 0)}
abbrev coefficientPlaneSectionGrade :=
  quotientGrade (coefficientPlaneFixedGrade p) (coefficientPlaneCoordinateIdeal p)

theorem coordinateSection_span_singleton :
    (coefficientPlaneFixedIdeal p).map (coordinateSection 3).toRingHom =
      Ideal.span {(coordinateSectionForms 3 a p).val} := by
  rw [Ideal.map_span, Set.image_singleton]
  rfl

theorem quotientPiece_eq_quotientGrade (I : Ideal (Poly F 3)) (u : ℕ) :
    QuotientPiece I u = quotientGrade (Forms F 3) I u := by
  ext z
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨x.val, x.property, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨⟨x, hx⟩, rfl⟩

def quotientGradeEquivOfEq {I J : Ideal (Poly F 3)} (h : I = J) (u : ℕ) :
    quotientGrade (Forms F 3) I u ≃ₗ[F] quotientGrade (Forms F 3) J u := by
  subst J
  exact LinearEquiv.refl _ _

@[simp]
theorem quotientGradeEquivOfEq_apply {I J : Ideal (Poly F 3)} (h : I = J) (u : ℕ)
    (x : quotientGrade (Forms F 3) I u) :
    (quotientGradeEquivOfEq h u x).val = Ideal.quotEquivOfEq h x.val := by
  subst J
  obtain ⟨z, hz⟩ := x
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective z
  rw [Ideal.quotEquivOfEq_mk]
  rfl

set_option maxHeartbeats 500000 in
/-- The actual double quotient is the single plane curve quotient over the
split parameter field. -/
def coefficientPlaneSectionRingEquiv :
    (PrincipalFormQuotient p ⧸ coefficientPlaneCoordinateIdeal p) ≃+* PrincipalFormQuotient q :=
  (coordinateReductionEquiv 3 (coefficientPlaneFixedIdeal p)).toRingEquiv.trans
    ((Ideal.quotEquivOfEq (coordinateSection_span_singleton p)).trans
      (principalCoefficientRingEquiv e (coordinateSectionForms 3 a p) q hp))

set_option maxHeartbeats 500000 in
/-- The same comparison on the actual inherited degree pieces. -/
def coefficientPlaneSectionGradeEquiv (u : ℕ) :
    coefficientPlaneSectionGrade p u ≃ₛₗ[e.toRingHom] principalGrade q u :=
  (coordinateReductionGradeEquiv 3 (coefficientPlaneFixedIdeal p) u).trans
    ((LinearEquiv.ofEq _ _ (quotientPiece_eq_quotientGrade _ u)).trans
      ((quotientGradeEquivOfEq (coordinateSection_span_singleton p) u).trans
        (principalCoefficientGradeEquiv e (coordinateSectionForms 3 a p) q hp u)))

set_option maxHeartbeats 500000 in
@[simp]
theorem coefficientPlaneSectionGradeEquiv_apply (u : ℕ) (x : coefficientPlaneSectionGrade p u) :
    (coefficientPlaneSectionGradeEquiv e p q hp u x).val =
      coefficientPlaneSectionRingEquiv e p q hp x.val := by
  let r := coordinateReductionGradeEquiv 3 (coefficientPlaneFixedIdeal p) u x
  let eta := LinearEquiv.ofEq _ _ (quotientPiece_eq_quotientGrade _ u) r
  let w := quotientGradeEquivOfEq (coordinateSection_span_singleton p) u eta
  change (principalCoefficientGradeEquiv e (coordinateSectionForms 3 a p) q hp u w).val = _
  rw [principalCoefficientGradeEquiv_apply]
  unfold w eta r
  rw [quotientGradeEquivOfEq_apply, LinearEquiv.coe_ofEq_apply,
    coordinateReductionGradeEquiv_apply]
  rfl

@[simp]
theorem coefficientPlaneSectionRingEquiv_mk (x : Poly F 4) :
    coefficientPlaneSectionRingEquiv e p q hp
      (Ideal.Quotient.mk _ (Ideal.Quotient.mk (coefficientPlaneFixedIdeal p) x)) =
        Ideal.Quotient.mk _ (MvPolynomial.map e.toRingHom (coordinateSection 3 x)) := by
  change principalCoefficientRingEquiv e (coordinateSectionForms 3 a p) q hp
    (Ideal.quotEquivOfEq (coordinateSection_span_singleton p)
      (coordinateReductionEquiv 3 (coefficientPlaneFixedIdeal p)
        (Ideal.Quotient.mk _ (Ideal.Quotient.mk _ x)))) = _
  rw [coordinateReductionEquiv_apply_mk, Ideal.quotEquivOfEq_mk, principalCoefficientRingEquiv_mk]

@[simp]
theorem coefficientPlaneSectionGradeEquiv_mk (u : ℕ) (x : Forms F 4 u) :
    (coefficientPlaneSectionGradeEquiv e p q hp u
      (quotientGradeMap (coefficientPlaneFixedGrade p) (coefficientPlaneCoordinateIdeal p)
        u (quotientGradeMap (Forms F 4)
          (coefficientPlaneFixedIdeal p) u x))).val =
        Ideal.Quotient.mk _ (MvPolynomial.map e.toRingHom (coordinateSectionForms 3 u x).val) := by
  rw [coefficientPlaneSectionGradeEquiv_apply]
  exact coefficientPlaneSectionRingEquiv_mk e p q hp x.val

end CoordinatePlane


section SameCoefficientField

variable {K : Type*} [Field K] {a : ℕ} (I : Ideal (Poly K 4))
  (p : Forms K 4 a) (q : Forms K 3 a) (hI : I = Ideal.span {p.val})
  (hp : coordinateSectionForms 3 a p = q)

/-- A one-element degree list generates the ideal of its only entry. -/
theorem degreeIdeal_singleton_eq_span {n : ℕ} (d : Fin 1 → ℕ)
    (f : ∀ i, Forms K n (d i)) : degreeIdeal K n d f = Ideal.span {(f 0).val} := by
  unfold degreeIdeal
  congr 1
  ext x
  constructor
  · rintro ⟨i, rfl⟩
    fin_cases i
    simp
  · rintro (rfl : x = (f 0).val)
    exact ⟨0, rfl⟩

abbrev curveSectionCoordinateIdeal : Ideal (Poly K 4 ⧸ I) :=
  Ideal.span {Ideal.Quotient.mk I (X 0)}

abbrev curveSectionGrade := quotientGrade (quotientGrade (Forms K 4) I)
  (curveSectionCoordinateIdeal I)

include hI hp in
theorem map_planeSection_eq_principal :
    I.map (coordinateSection 3).toRingHom = Ideal.span {q.val} := by
  rw [hI, ← hp]
  exact coordinateSection_span_singleton p

/-- Reduction to the plane curve over the existing coefficient field. -/
def planeCurveSectionRingEquiv :
    ((Poly K 4 ⧸ I) ⧸ curveSectionCoordinateIdeal I) ≃+* PrincipalFormQuotient q :=
  (coordinateReductionEquiv 3 I).toRingEquiv.trans
    (Ideal.quotEquivOfEq (map_planeSection_eq_principal I p q hI hp))

/-- Degree-piece comparison over the original field of the ambient tuple, with
the curve presented by its fixed equation. -/
def planeCurveSectionGradeEquiv (u : ℕ) : curveSectionGrade I u ≃ₗ[K] principalGrade q u :=
  (coordinateReductionGradeEquiv 3 I u).trans
    ((LinearEquiv.ofEq _ _ (quotientPiece_eq_quotientGrade _ u)).trans
      (quotientGradeEquivOfEq (map_planeSection_eq_principal I p q hI hp) u))

@[simp]
theorem planeCurveSectionGradeEquiv_apply (u : ℕ) (x : curveSectionGrade I u) :
    (planeCurveSectionGradeEquiv I p q hI hp u x).val =
      planeCurveSectionRingEquiv I p q hI hp x.val := by
  let r := coordinateReductionGradeEquiv 3 I u x
  let eta := LinearEquiv.ofEq _ _ (quotientPiece_eq_quotientGrade _ u) r
  change (quotientGradeEquivOfEq (map_planeSection_eq_principal I p q hI hp) u eta).val = _
  unfold eta r
  rw [quotientGradeEquivOfEq_apply, LinearEquiv.coe_ofEq_apply, coordinateReductionGradeEquiv_apply]
  rfl

@[simp]
theorem planeCurveSectionRingEquiv_mk (x : Poly K 4) :
    planeCurveSectionRingEquiv I p q hI hp
      (Ideal.Quotient.mk _ (Ideal.Quotient.mk I x)) =
        Ideal.Quotient.mk _ (coordinateSection 3 x) := by
  change Ideal.quotEquivOfEq (map_planeSection_eq_principal I p q hI hp)
    (coordinateReductionEquiv 3 I (Ideal.Quotient.mk _ (Ideal.Quotient.mk _ x))) = _
  rw [coordinateReductionEquiv_apply_mk, Ideal.quotEquivOfEq_mk]

/-- Lifting a four-variable form to the two successive degree quotients gives
the class of its ordinary coordinate restriction. -/
@[simp]
theorem planeCurveSectionGradeEquiv_mk (u : ℕ) (x : Forms K 4 u) :
    planeCurveSectionGradeEquiv I p q hI hp u
      (quotientGradeMap (quotientGrade (Forms K 4) I) (curveSectionCoordinateIdeal I) u
        (quotientGradeMap (Forms K 4) I u x)) =
      quotientGradeMap (Forms K 3) (Ideal.span {q.val}) u (coordinateSectionForms 3 u x) := by
  apply Subtype.ext
  rw [planeCurveSectionGradeEquiv_apply]
  exact planeCurveSectionRingEquiv_mk I p q hI hp x.val

/-- The bases transported by the degree equivalence use the same product
structure constants as the curve quotient. -/
theorem planeCurveSectionGradeEquiv_mul_val {u v w : ℕ}
    {x : curveSectionGrade I u} {y : curveSectionGrade I v} {z : curveSectionGrade I w}
    (hz : z.val = x.val * y.val) :
    (planeCurveSectionGradeEquiv I p q hI hp w z).val =
      (planeCurveSectionGradeEquiv I p q hI hp u x).val *
        (planeCurveSectionGradeEquiv I p q hI hp v y).val := by
  simp only [planeCurveSectionGradeEquiv_apply, hz, map_mul]

set_option backward.isDefEq.respectTransparency false in
/-- On each pair of homogeneous pieces the linear comparisons intertwine
the actual graded bilinear multiplications. -/
theorem planeCurveSectionGradeEquiv_product
    [GradedAlgebra (R := K) (A := (Poly K 4 ⧸ I) ⧸ curveSectionCoordinateIdeal I)
      (curveSectionGrade I)]
    [GradedAlgebra (R := K) (A := PrincipalFormQuotient q) (principalGrade q)]
    {u v w : ℕ} (h : u + v = w) (x : curveSectionGrade I u) (y : curveSectionGrade I v) :
    planeCurveSectionGradeEquiv I p q hI hp w
      (gradedBilinearProduct (F := K) (A := (Poly K 4 ⧸ I) ⧸ curveSectionCoordinateIdeal I)
        (curveSectionGrade I) h x y) =
      gradedBilinearProduct (F := K) (A := PrincipalFormQuotient q) (principalGrade q) h
        (planeCurveSectionGradeEquiv I p q hI hp u x)
        (planeCurveSectionGradeEquiv I p q hI hp v y) := by
  apply Subtype.ext
  exact planeCurveSectionGradeEquiv_mul_val I p q hI hp rfl

end SameCoefficientField

end FrobergFour.Mixed

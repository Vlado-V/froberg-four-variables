module

public import FrobergFour.Mixed.PlaneInductionTuple
public import FrobergFour.Mixed.IndependentPointChart
public import FrobergFour.Mixed.GradedChartTransport
public import FrobergFour.Mixed.SectionInterpolation

/-! The point chart of the simultaneous generic plane pair. The coefficients
of the retained and lowered blocks remain independent throughout. -/

@[expose] public section

noncomputable section

namespace FrobergFourMixed.PlaneInductionTuple

open FrobergFourMixed FrobergFour.Mixed MvPolynomial HomogeneousLocalization

variable {m k : ℕ} (d : Fin 2 → ℕ) (a : Fin m → ℕ) (e : Fin k → ℕ)

attribute [local instance] MvPolynomial.gradedAlgebra homogeneousAwayAlgebra

instance sectionGradedAlgebra : GradedAlgebra (sectionGrade d a e) :=
  quotientGradedAlgebra _ _ (span_singleton_isHomogeneous (grade d a e) (H d a e))

abbrev planeFixed (i : Fin 2) : Forms (F d a e) 3 (d i) :=
  coordinateSectionForms 3 (d i) (fixed d a e i)

def planeFixedIndex : Fin 2 ↪ Fin (2 + m + k) :=
  (Fin.castAddEmb m).trans (Fin.castAddEmb k)

theorem planeFixedIndex_degree (i : Fin 2) :
    degrees d a e (planeFixedIndex (m := m) (k := k) i) = d i :=
  (Fin.append_left (Fin.append d a) e (i.castAdd m)).trans (Fin.append_left d a i)

abbrev planeFixedCoefficientIndex :=
  planeSublistCoefficientIndex 3 (degrees d a e) d
    (planeFixedIndex (m := m) (k := k)) (planeFixedIndex_degree d a e)

theorem planeFixed_eq_embedded :
    planeFixed d a e =
      coefficientForms (F d a e) 3 d
        (embeddedChartCoefficients (planeFixedCoefficientIndex d a e)) := by
  refine (funext fun i => Subtype.ext rfl).trans ?_
  exact coordinateSectionForms_coefficientSublist 3 (degrees d a e) d
    (planeFixedIndex (m := m) (k := k)) (planeFixedIndex_degree d a e)
    (genericCoefficients 4 (degrees d a e))

theorem coordinateSection_fixedIdeal_eq_planeCI :
    (fixedIdeal d a e).map (coordinateSection 3).toRingHom =
      planeCIIdeal (planeFixed d a e 0) (planeFixed d a e 1) := by
  rw [coordinateSection_map_degreeIdeal]
  unfold degreeIdeal planeCIIdeal
  congr 1
  ext x
  simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff, Fin.exists_fin_two]
  exact or_congr eq_comm eq_comm

/-- The coordinate-plane reduction as a three-variable complete intersection. -/
def planePairEquiv :
    sectionRing d a e ≃ₐ[F d a e] planeCIQuotient (planeFixed d a e 0) (planeFixed d a e 1) :=
  (coordinateReductionEquiv 3 (fixedIdeal d a e)).trans
    (Ideal.quotientEquivAlgOfEq (F d a e) (coordinateSection_fixedIdeal_eq_planeCI d a e))

@[simp] theorem planePairEquiv_apply_mk (x : Poly (F d a e) 4) :
    planePairEquiv d a e (Ideal.Quotient.mk _ (Ideal.Quotient.mk _ x)) =
      Ideal.Quotient.mk _ (coordinateSection 3 x) := by
  let E := Ideal.quotientEquivAlgOfEq (F d a e) (coordinateSection_fixedIdeal_eq_planeCI d a e)
  exact (congrArg E (coordinateReductionEquiv_apply_mk 3 (fixedIdeal d a e) x)).trans
    (Ideal.quotientEquivAlgOfEq_mk (F d a e) _ _)

theorem planePairEquiv_map_grade (i : ℕ) :
    (sectionGrade d a e i).map (planePairEquiv d a e).toLinearMap =
      planeCIGrade (planeFixed d a e 0) (planeFixed d a e 1) i := by
  ext z
  constructor
  · rintro ⟨_, ⟨_, ⟨x, hx, rfl⟩, rfl⟩, rfl⟩
    refine ⟨coordinateSection 3 x, (coordinateSectionForms 3 i ⟨x, hx⟩).property, ?_⟩
    exact (planePairEquiv_apply_mk d a e x).symm
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨x, hx⟩ := coordinateSectionForms_surjective 3 i ⟨y, hy⟩
    refine ⟨Ideal.Quotient.mk _ (Ideal.Quotient.mk _ x.val),
      ⟨_, ⟨x.val, x.property, rfl⟩, rfl⟩, ?_⟩
    exact (planePairEquiv_apply_mk d a e x.val).trans
      (congrArg (Ideal.Quotient.mk _) (congrArg Subtype.val hx))

def planePairGradeEquiv (i : ℕ) :
    sectionGrade d a e i ≃ₗ[F d a e] planeCIGrade (planeFixed d a e 0) (planeFixed d a e 1) i :=
  (planePairEquiv d a e).toLinearEquiv.ofSubmodules _ _ (planePairEquiv_map_grade d a e i)

@[simp] theorem planePairGradeEquiv_apply (i : ℕ) (x : sectionGrade d a e i) :
    (planePairGradeEquiv d a e i x).val = planePairEquiv d a e x.val :=
  LinearEquiv.ofSubmodules_apply (planePairEquiv d a e).toLinearEquiv _ x

/-- The second original coordinate, corresponding to the first coordinate
in the polynomial ring after taking the plane section. -/
abbrev planeChartCoordinate : sectionRing d a e :=
  Ideal.Quotient.mk _ (Ideal.Quotient.mk _ (X 1))

theorem planeChartCoordinate_mem : planeChartCoordinate d a e ∈ sectionGrade d a e 1 :=
  ⟨_, ⟨X 1, isHomogeneous_X _ 1, rfl⟩, rfl⟩

@[simp] theorem planePairEquiv_planeChartCoordinate :
    planePairEquiv d a e (planeChartCoordinate d a e) =
      planeCISection (planeFixed d a e 0) (planeFixed d a e 1) := by
  rw [planeChartCoordinate, planePairEquiv_apply_mk]
  exact congrArg (Ideal.Quotient.mk _) (coordinateSection_X_succ 3 0)

abbrev PlanePairChart := Away (sectionGrade d a e) (planeChartCoordinate d a e)

def planePairChartEquiv :
    PlanePairChart d a e ≃ₐ[F d a e] PlaneCIChart (planeFixed d a e 0) (planeFixed d a e 1) := by
  let f := planeFixed d a e 0
  let g := planeFixed d a e 1
  let _ := quotientGradedAlgebra (Forms (F d a e) 3) (planeCIIdeal f g)
    (planeCIIdeal_homogeneous f g)
  exact gradedChartEquiv (sectionGrade d a e) (planeCIGrade f g)
    (planePairEquiv d a e) (planePairEquiv_planeChartCoordinate d a e)
    (planeChartCoordinate_mem d a e) (planeCISection_mem f g)

theorem planePairChartEquiv_dehomogenize (i : ℕ) (x : sectionGrade d a e i) :
    planePairChartEquiv d a e (dehomogenize (sectionGrade d a e) (planeChartCoordinate_mem d a e) i x) =
    dehomogenize (planeCIGrade (planeFixed d a e 0) (planeFixed d a e 1))
      (planeCISection_mem (planeFixed d a e 0) (planeFixed d a e 1)) i (planePairGradeEquiv d a e i x) := by
  let f := planeFixed d a e 0
  let g := planeFixed d a e 1
  let _ := quotientGradedAlgebra (Forms (F d a e) 3) (planeCIIdeal f g)
    (planeCIIdeal_homogeneous f g)
  exact gradedChartEquiv_dehomogenize (sectionGrade d a e) (planeCIGrade f g)
    (planePairEquiv d a e) (planePairEquiv_planeChartCoordinate d a e)
    (planeChartCoordinate_mem d a e) (planeCISection_mem f g) (planePairEquiv_map_grade d a e) i x

theorem planePairChartEquiv_map_piece (v : ℤ) :
    (dehomogeneousPiece (sectionGrade d a e) (planeChartCoordinate_mem d a e) v).map
      (planePairChartEquiv d a e).toLinearMap =
        planeCIPiece (planeFixed d a e 0) (planeFixed d a e 1) v := by
  let f := planeFixed d a e 0
  let g := planeFixed d a e 1
  let _ := quotientGradedAlgebra (Forms (F d a e) 3) (planeCIIdeal f g)
    (planeCIIdeal_homogeneous f g)
  exact gradedChartEquiv_map_piece (sectionGrade d a e) (planeCIGrade f g)
    (planePairEquiv d a e) (planePairEquiv_planeChartCoordinate d a e)
    (planeChartCoordinate_mem d a e) (planeCISection_mem f g) (planePairEquiv_map_grade d a e) v

theorem planePairChart_data (hd : ∀ i, 0 < d i) :
    IsField (PlanePairChart d a e) ∧
      planeChartCoordinate d a e ∈ nonZeroDivisors (sectionRing d a e) ∧
      ∀ i : ℕ, d 0 + d 1 - 2 < i →
        reductionMap (sectionGrade d a e) (planeChartCoordinate d a e) i = 0 := by
  let emb := planeFixedCoefficientIndex d a e
  let f := planeFixed d a e 0
  let g := planeFixed d a e 1
  have hField : IsField (PlaneCIChart f g) := by
    exact Eq.mp (congrArg (fun q : ∀ i, Forms (F d a e) 3 (d i) =>
      IsField (PlaneCIChart (q 0) (q 1))) (planeFixed_eq_embedded d a e).symm)
      (embeddedPlaneCI_chart_isField emb hd)
  have hBinary :
      coordinateSection 2 f.val ≠ 0 ∧ coordinateSection 2 g.val ≠ 0 ∧
        IsRelPrime (coordinateSection 2 f.val) (coordinateSection 2 g.val) := by
    dsimp only [f, g]
    rw [planeFixed_eq_embedded]
    exact embeddedPlaneCI_binaryRestrictions emb hd
  have hreg := coordinateSection_regular_on_pair 2 f.val g.val hBinary.2.1 hBinary.2.2
  have htop := (planeCIReduction_top f g (hd 0) (hd 1) hBinary.2.1 hBinary.2.2).2.1
  let _ := quotientGradedAlgebra (Forms (F d a e) 3) (planeCIIdeal f g)
    (planeCIIdeal_homogeneous f g)
  exact gradedChartData_of_equiv (sectionGrade d a e) (planeCIGrade f g)
    (planePairEquiv d a e) (planePairEquiv_map_grade d a e)
    (planePairEquiv_planeChartCoordinate d a e) (planeChartCoordinate_mem d a e)
    (planeCISection_mem f g) (d 0 + d 1 - 2) hField hreg htop

end FrobergFourMixed.PlaneInductionTuple

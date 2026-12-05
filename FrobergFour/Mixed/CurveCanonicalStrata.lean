module

public import FrobergFour.Mixed.CurveCanonicalPointBound
public import FrobergFour.Mixed.CurveDirectionBaseChange
public import FrobergFour.Mixed.CurveCanonicalCoefficients
public import FrobergFour.Mixed.CurvePlaneRank
public import FrobergFour.Mixed.CurveTailCoker
public import FrobergFour.Mixed.CurveSectionDirectionTransport
public import FrobergFour.Mixed.CurveCanonicalFactorial

/-! Applying the fixed-curve incidence estimate to the actual retained forms and
to the raised moving degrees of the universal plane deformation. -/

@[expose] public section

noncomputable section

namespace FrobergFour.Mixed

open FrobergFourMixed Module Matrix Cardinal
open scoped BigOperators

attribute [local instance] MvPolynomial.gradedAlgebra principalQuotientGradedAlgebra

section Principal

variable {H K E : Type*} [Field H] [Field K] [Field E] [Algebra H K] [Algebra H E]
  [Algebra K E] [IsScalarTower H K E] {A : ℕ} (f : Forms H 3 A)

local notation "CK" => principalGradedMultiplicationCoordinates K f
local notation "GK" => principalGrade (homogeneousCoefficientMap K 3 A f)
local notation "GE" => principalGrade (homogeneousCoefficientMap E 3 A f)

set_option backward.isDefEq.respectTransparency false in
/-- In the original coefficient field the retained transpose equations imply precisely
the apolar conditions of the fixed-curve estimate. The moving degrees and target may
be expressed using the lowered tuple. -/
theorem canonicalCurvePrincipalStrata [Infinite E]
    [IsDomain (PrincipalFormQuotient (homogeneousCoefficientMap E 3 A f))]
    [UniqueFactorizationMonoid (PrincipalFormQuotient (homogeneousCoefficientMap E 3 A f))]
    (hf : f.val ≠ 0) {r m t T : ℕ} (d : Fin r → ℕ) (hm : m < r)
    (ht : 2*A ≤ t+2) (hact : ∀ i, d i < t) (data : CurveDegreeData d hm A t)
    (g : ∀ i, GK (planeRetainedDegrees d hm.le i))
    (hind : AlgebraicIndependent H (retainedGradedCoefficients CK (planeRetainedDegrees d hm.le) g))
    (hT : T = t) (retCof : Fin m → ℕ)
    (hret : ∀ i, planeRetainedDegrees d hm.le i + retCof i = T)
    {β : Type*} [Fintype β] [DecidableEq β]
    (bs : Basis β K (gradedFamilyMultiplication GK g hret).range)
    (move cof : Fin (r-m) → ℕ) (hmove : move = planeTailDegrees d hm.le)
    (hsum : ∀ j, move j + cof j = T) (p : Fin ((CK).dim T) → E) (hp : ∃ i, p i = 1)
    (hnull : (LinearMap.toMatrix bs ((CK).basis T)
        (gradedFamilyMultiplication GK g hret).range.subtype)ᵀ.map (algebraMap K E) *ᵥ p = 0) :
    let z := (predictionCoefficient 3 (Fin.append (fun _ : Fin 1 => A)
      (planeRetainedDegrees d hm.le)) t).toNat
    let D := gradedDirectionDefect GK hsum (fun j => (CK).basis (move j))
      (fun j => (CK).basis (cof j)) ((CK).basis T) p
    0 < D → D < z ∧ Algebra.trdeg K (IntermediateField.adjoin K (Set.range p)) ≤
      ((z-1-D : ℕ) : Cardinal) := by
  subst T
  subst move
  have hc : cof = fun j => t - planeTailDegrees d hm.le j := by
    funext j
    have := hsum j
    omega
  subst cof
  dsimp only
  rw [principalDirectionDefect_eq_fixed (K := K) f (planeTailDegrees d hm.le)
    (fun j => (hact (planeTailIndex hm.le j)).le) p]
  exact canonicalCurvePrincipalPointBound (K := K) (E := E) f hf d hm ht hact data g hind
    retCof hret bs p hp hnull

end Principal

end FrobergFour.Mixed

namespace FrobergFourMixed

open FrobergFour.Mixed PlaneInductionTuple Module Matrix Cardinal

attribute [local instance] MvPolynomial.gradedAlgebra principalQuotientGradedAlgebra

section Abstract
variable (H K : Type) [Field H] [Field K] [Algebra H K] (σ : Type) (q : ℕ)

@[instance_reducible]
private def directionFieldAlgebra : Algebra H (DirectionPointField K σ q) :=
  inferInstance

private theorem directionFieldTower :
    let _ := directionFieldAlgebra H K σ q
    IsScalarTower H K (DirectionPointField K σ q) := by
  dsimp only [directionFieldAlgebra]
  infer_instance

private theorem directionFieldInfinite [Infinite H] :
    let _ := directionFieldAlgebra H K σ q
    Infinite (DirectionPointField K σ q) := by
  let _ := directionFieldAlgebra H K σ q
  exact Infinite.of_injective _ (algebraMap H _).injective
end Abstract

section Canonical
open CurveCanonical

variable {m k : ℕ} (A : ℕ) (b : Fin m → ℕ) (l : Fin k → ℕ) (hA : 0 < A)
  (σ : Type) (q : ℕ)

local notation "H" => Base A
local notation "K" => F (fixedDegree A) b l
local notation "E" => DirectionPointField K σ q

private theorem directionFieldProperties :
    let _ : Algebra H K := algebra A b l hA
    let _ : Algebra H E := directionFieldAlgebra H K σ q
    IsScalarTower H K E ∧ Infinite E ∧
      IsDomain (PrincipalFormQuotient (homogeneousCoefficientMap E 3 A (equation A))) ∧
      UniqueFactorizationMonoid (PrincipalFormQuotient (homogeneousCoefficientMap E 3 A (equation A))) := by
  let _ : Algebra H K := algebra A b l hA
  let _ : Algebra H E := directionFieldAlgebra H K σ q
  let hK : IsScalarTower H K E := directionFieldTower H K σ q
  let iH : Infinite H := Infinite.of_injective (algebraMap ℚ H) (algebraMap ℚ H).injective
  have hE : Infinite E := @directionFieldInfinite H K _ _ _ σ q iH
  obtain ⟨hdom, hfac⟩ := directionPoint_domain_factorial A b l hA σ q
  exact ⟨hK, hE, hdom, hfac⟩
end Canonical

private theorem incidenceBound_of_eq {x z d : ℕ} {c : Cardinal}
    (h : x = z) (u : 0 < d → d < z ∧ c ≤ ((z-1-d : ℕ) : Cardinal)) :
    0 < d → d < x ∧ c ≤ ((x-1-d : ℕ) : Cardinal) := h.symm ▸ u

set_option maxHeartbeats 1500000 in
set_option backward.isDefEq.respectTransparency false in
/-- The canonical plane specialization of the fixed-curve incidence argument produces
the deformation rank for the retained segment of the degree induction. -/
theorem curvePlaneRankAt {r m t A : ℕ} (d : Fin r → ℕ) (hm : m < r)
    (ht : 2 ≤ t) (hA : 0 < A) (hnum : 2*A ≤ t+2) (hact : ∀ i, d i < t)
    (hd : ∀ i, 0 < d i)
    (hdef : NegativePlaneDefect (fun _ : Fin 1 => A) d hm t)
    (data : CurveDegreeData d hm A t) :
    PlaneRankAt (fun _ : Fin 1 => A) d hm.le ht hact := by
  classical
  let d₀ := fun _ : Fin 1 => A
  let b := planeRetainedDegrees d hm.le
  let l := loweredMoving d hm.le
  let K := F d₀ b l
  let H := CurveCanonical.Base A
  let _ : Algebra H K := CurveCanonical.algebra A b l hA
  let f₀ := CurveCanonical.equation A
  let p := homogeneousCoefficientMap K 3 A f₀
  let C := principalGradedMultiplicationCoordinates K f₀
  let φ := CurveCanonical.sectionEquiv A b l hA
  let g := CurveCanonical.projected A b l hA
  let hf := retainedCofactorDegree d hm.le ht hact
  let hg := loweredCofactorDegree d hm.le ht hact
  let T := 1 + (1 + (t-2))
  have hT : T = t := curveTargetDegree_eq ht
  let RS := curveRetainedImage d₀ b l hf
  let PS := curvePrincipalRetainedImage d₀ b l p g hf
  let hφ := @CurveCanonical.sectionEquiv_product _ _ A b l hA
  let hret := CurveCanonical.sectionEquiv_projection A b l hA
  have hST : RS.map (φ T).toLinearMap = PS :=
    curveRetainedImage_map_principal d₀ b l φ hφ hf hret
  let z := (predictionCoefficient 3 (Fin.append d₀ b) t).toNat
  have hz : finrank K ((principalGrade p T) ⧸ PS) = z :=
    (Submodule.Quotient.equiv RS PS (φ T) hST).finrank_eq.symm.trans
      (curveRetainedCoker_finrank_normalized ht hact hd hA hdef)
  let _ : FiniteDimensional K (principalGrade p T) := principalGradeFinite p T
  let _ : FiniteDimensional K PS := FiniteDimensional.finiteDimensional_submodule PS
  let _ : Module.Free K PS := Module.Free.of_divisionRing K PS
  let bs := Module.finBasis K PS
  let bu := fun j => C.basis (1 + l j)
  let bc := fun j => C.basis (t - 1 - l j)
  let bw := C.basis T
  have hstrata := curvePositiveStrata_of_principal d₀ b l φ hφ hf hg hret bs bu bc bw (by
    intro q E point hnorm hnull
    let σ := Σ j : Fin (r-m), Fin (C.dim (1 + l j))
    let _ : Algebra H E := directionFieldAlgebra H K σ q
    let prop := directionFieldProperties A b l hA σ q
    let _ := prop.1
    let _ := prop.2.1
    let _ := prop.2.2.1
    let _ := prop.2.2.2
    have htail : (fun j => 1 + l j) = planeTailDegrees d hm.le :=
      curveRaisedMoving_eq_tail d hm.le hd
    apply incidenceBound_of_eq hz
    exact canonicalCurvePrincipalStrata (K := K) (E := E) f₀
      (genericCurveEquation_ne_zero ℚ A id) d hm hnum hact data g
      (CurveCanonical.projected_independent A b l hA) hT
      (fun i => 1 + (t-1-b i)) (fun i => by
        change b i + (1 + (t-1-b i)) = 1+(1+(t-2))
        have hi : b i + (t-1-b i) = 1+(t-2) := hf i
        omega) bs
      (fun j => 1 + l j) (fun j => t-1-l j) htail (curveRaisedCofactorDegree hg)
      point hnorm hnull)
  let ψ := (φ T).ofSubmodules RS PS hST
  exact planeRankAt_of_curvePositiveStrata d₀ d hm ht hact (fun _ => hA) hd hdef
    (bs.map ψ.symm) (fun j => (bu j).map (φ (1 + l j)).symm)
    (fun j => (bc j).map (φ (t - 1 - l j)).symm) (bw.map (φ T).symm) hstrata

/-- The one-fixed-equation branch of the four-variable Fröberg degree induction. -/
theorem NonlinearDegreeTest.curvePlaneDefectBound {s t : ℕ} {D : Fin (4 + (s+2)) → ℕ}
    (h : NonlinearDegreeTest D t) (hcurve : t < degreeAt D 0 + degreeAt D 1 - 2) :
    PlaneDefectBound D (by omega : 1 ≤ 4 + (s+2)) t := by
  apply h.curve_of_planeRank hcurve
  intro hp e d m hm hdef data
  have hfixed : d = (fun _ : Fin 1 => D 0) := by
    funext i
    fin_cases i
    rfl
  rw [hfixed] at hdef ⊢
  have hA := h.minimum 0
  have hact0 := h.active 0
  exact curvePlaneRankAt e hm (by omega) (by omega) (by have := h.afterEarly; omega)
    (fun i => h.active (planeTailIndex hp i))
    (fun i => lt_of_lt_of_le (by decide : 0 < 2) (h.minimum (planeTailIndex hp i))) hdef data

end FrobergFourMixed

module

public import FrobergFour.Mixed.CurveStratum
public import FrobergFour.Mixed.CurveDeformationBound
public import FrobergFour.Mixed.CurvePrincipalAnnihilator
public import FrobergFour.Mixed.CurveFirstAnnihilator
public import FrobergFour.Mixed.AdjoinTrdegBaseChange
public import FrobergFour.Mixed.CurveTailIndices

/-! A normalized point of positive defect on the actual plane curve satisfies
the relative dimension bound over the field of the lowered tuple. -/

@[expose] public section

noncomputable section

namespace FrobergFour.Mixed

open FrobergFourMixed Module Matrix
open scoped BigOperators

attribute [local instance] MvPolynomial.gradedAlgebra principalQuotientGradedAlgebra

variable {H K E : Type*} [Field H] [Field K] [Field E]
  [Algebra H K] [Algebra K E] [Algebra H E] [IsScalarTower H K E]
  {a : ℕ} (f : Forms H 3 a)

local notation "GE" => principalGrade (homogeneousCoefficientMap E 3 a f)
local notation "CE" => principalGradedMultiplicationCoordinates E f

/-- The defect is measured in the multiplication tables of the fixed plane equation.
The retained forms already have their coefficients in the tuple field K. -/
theorem fixedCurve_positiveStrata [Infinite E]
    [IsDomain (PrincipalFormQuotient (homogeneousCoefficientMap E 3 a f))]
    [UniqueFactorizationMonoid (PrincipalFormQuotient (homogeneousCoefficientMap E 3 a f))]
    (hf : f.val ≠ 0) {r m t : ℕ} (d : Fin r → ℕ) (hm : m < r)
    (ht : 2*a ≤ t+2) (hact : ∀ i, d i < t) (data : CurveDegreeData d hm a t)
    (g : ∀ i, GE (planeRetainedDegrees d hm.le i))
    (hind : AlgebraicIndependent H (retainedGradedCoefficients CE (planeRetainedDegrees d hm.le) g))
    (hinK : ∀ i, retainedGradedCoefficients CE (planeRetainedDegrees d hm.le) g i ∈
      (IsScalarTower.toAlgHom H K E).fieldRange)
    (p : Fin ((CE).dim t) → E) (hp : ∃ i, p i = 1)
    (hann : ∀ i, (g i).val ∈ apolarIdeal (extendGradedFunctional GE (((CE).basis t).constr E p))) :
    let e := planeTailDegrees d hm.le
    let D := ∑ i, ((CE).dim (t-e i) - (pointConstraintMatrix ((CE).table (e i) t
      (hact (planeTailIndex hm.le i)).le) p).rank)
    let z := (predictionCoefficient 3 (Fin.append (fun _ : Fin 1 => a) (planeRetainedDegrees d hm.le)) t).toNat
    0 < D → D < z ∧ Algebra.trdeg K (IntermediateField.adjoin K (Set.range p)) ≤
      ((z-1-D : ℕ) : Cardinal) := by
  classical
  intro e D z hD
  let C := CE
  let G := GE
  let b := planeRetainedDegrees d hm.le
  let y := curveCofactor d t
  let φ := (C.basis t).constr E p
  have hcoords : (fun i => φ (C.basis t i)) = p := by
    funext i
    exact Basis.constr_basis _ _ _ _
  have hcof (i : Fin r) : y i = t - d i := curveCofactor_fin d t i
  have hret (i : Fin m) : t - b i = y i := (hcof (i.castLE hm.le)).symm
  have htail (i : Fin (r-m)) : t - e i = y (planeTailIndex hm.le i) :=
    (hcof (planeTailIndex hm.le i)).symm
  have hle (i : Fin (r-m)) : t - e i ≤ y m := by
    rw [htail]
    exact data.decreasing (show m ≤ (planeTailIndex hm.le i).val from Nat.le_add_right m i.val)
      (planeTailIndex hm.le i).isLt
  have hqt : y m ≤ t := (hcof ⟨m,hm⟩) ▸ Nat.sub_le _ _
  have hunit (x : G 0) (hx : x.val ≠ 0) : IsUnit x.val :=
    isUnit_of_mem_quotientGrade_zero (MvPolynomial.homogeneousSubmodule_zero _) x.property hx
  obtain ⟨j,hjm,hj,Y,hY₀,hY,hmin⟩ := first_annihilator_of_product_matrix_defect G C p hp hunit
    e (fun i => t - e i) (fun i => Nat.add_sub_of_le (hact (planeTailIndex hm.le i)).le)
    hle hqt hD
  have hsmall (i : Fin m) : t-b i+3 ≤ a := by
    rw [hret]
    exact data.small i (i.isLt.trans hm)
  have hjcof (i : Fin m) : j ≤ t-b i := by
    rw [hret]
    exact hjm.trans (data.decreasing i.isLt.le hm)
  have hprincipal (v : ℕ) (hv : v < r) (x : G (y v)) :
      x.val ∈ apolarIdeal (extendGradedFunctional G φ) ↔ x.val ∈ Ideal.span {Y.val} := by
    have hm₀ := data.retainedCount
    let i : Fin m := ⟨0, by omega⟩
    have hlim : y v ≤ t - b i := by
      rw [hret]
      exact data.decreasing (Nat.zero_le v) hv
    exact coefficientExtendedCurve_annihilator_eq_principal_of_independent_retained f hf
      data.retainedCount ht b (fun i => (hact (i.castLE hm.le)).le) hsmall hjcof g hind
      φ hann Y hY₀ hY hmin ⟨i,hlim⟩ x
  have hfE : (homogeneousCoefficientMap E 3 a f).val ≠ 0 := by
    intro hz
    exact hf (MvPolynomial.map_injective _ (RingHom.injective _) (hz.trans (map_zero _).symm))
  have hHilbert := twiceGradedFinrank_planeEquation (homogeneousCoefficientMap E 3 a f) hfE
  have hat : a ≤ t := by have := data.small m hm; have := data.positive m hm; omega
  have hbase : finrank E (G t) = (predictionCoefficient 3 (fun _ : Fin 1 => a) t).toNat := by
    exact_mod_cast (curveSize_eq_finrank_of_hilbert G hHilbert hat).symm.trans data.baseSize
  obtain ⟨hr,hdef,hrel⟩ := graded_curve_rank_stratum_of_principal C hHilbert ht
    data.decreasing data.positive data.small hm hj hjm
    (hbase ▸ data.crossing) data.preceding b (fun i => (hact (i.castLE hm.le)).le)
    hret g hind φ (by obtain ⟨i,hi⟩ := hp; exact ⟨i,(congrFun hcoords i).trans hi⟩) hann Y hY₀ hY hprincipal
  have hz : z = finrank E (G t) - ∑ i ∈ Finset.range m, ternaryNat (y i) := by
    rw [hbase]
    exact data.targetSize
  have hdterm (i : Fin (r-m)) :
      C.dim (t-e i) - (pointConstraintMatrix (C.table (e i) t (hact (planeTailIndex hm.le i)).le) p).rank =
        shiftedTernaryNat (t-e i) j := by
    have h := gradedPointConstraint_cofactor_rank G C φ
      (Nat.add_sub_of_le (hact (planeTailIndex hm.le i)).le)
    rw [hcoords] at h
    have ha : t-e i < a := by
      rw [htail]
      have hi : y (planeTailIndex hm.le i) + 3 ≤ a := data.small _ (planeTailIndex hm.le i).isLt
      omega
    have hdim : C.dim (t-e i) = ternaryNat (t-e i) := by
      rw [← Fintype.card_fin (C.dim (t-e i)), ← Module.finrank_eq_card_basis (C.basis (t-e i))]
      exact finrank_curveGrade_below_of_hilbert G hHilbert ha
    have hri : gradedContractionRank G φ (t-e i) = principalContractionRank (t-e i) j := by
      rw [htail]
      exact hr _ (planeTailIndex hm.le i).isLt
    refine (congrArg₂ Nat.sub hdim (h.trans hri)).trans ?_
    change ternaryNat (t-e i) - principalContractionRank (t-e i) j = shiftedTernaryNat (t-e i) j
    rw [← principalContractionRank_add_shifted (t-e i) j, Nat.add_sub_cancel_left]
  have hd : D = ∑ i ∈ Finset.range r \ Finset.range m, shiftedTernaryNat (y i) j := by
    exact (Finset.sum_congr rfl (fun i _ => hdterm i)).trans
      (sum_curveTailCofactors (t := t) d hm.le (fun v => shiftedTernaryNat v j))
  rw [hcoords] at hrel
  rw [hz,hd]
  exact ⟨hdef,(trdeg_adjoin_le_of_retained_in_fieldRange
    (H := H) (K := K) (retainedGradedCoefficients C b g) hinK (Set.range p)).trans hrel⟩

end FrobergFour.Mixed

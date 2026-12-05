module

public import FrobergFour.Mixed.CurveSingleWitness

/-! The parameter and defect bounds for an actual principal apolar stratum
on a plane curve. -/

@[expose] public section

noncomputable section

namespace FrobergFour.Mixed

open Matrix Module

variable {F A : Type*} [Field F] [CommRing A] [Algebra F A]
  (grade : ℕ → Submodule F A)

private theorem twiceTernaryHilbert_nat (v : ℕ) :
    twiceTernaryHilbert v = 2 * (ternaryNat v : ℤ) := by
  have hv : (2 : ℚ) * (ternaryNat v : ℚ) = ((v : ℚ) + 1) * ((v : ℚ) + 2) := by
    rw [cast_ternaryNat]
    unfold ternarySize
    ring
  unfold twiceTernaryHilbert
  rw [max_eq_left (by positivity), max_eq_left (by positivity)]
  exact_mod_cast hv.symm

/-- The curve has the full ternary homogeneous piece below its defining degree. -/
theorem finrank_curveGrade_below_of_hilbert {a v : ℕ}
    (hHilbert : ∀ w : ℤ, twiceGradedFinrank grade w =
      twiceTernaryHilbert w - twiceTernaryHilbert (w - a))
    (hv : v < a) : finrank F (grade v) = ternaryNat v := by
  have h := hHilbert v
  rw [twiceGradedFinrank_of_nat, twiceTernaryHilbert_nat,
    twiceTernaryHilbert_eq_zero_of_neg (by omega), sub_zero] at h
  omega

private theorem twice_finrank_curveGrade_of_ge {a v : ℕ}
    (hHilbert : ∀ w : ℤ, twiceGradedFinrank grade w =
      twiceTernaryHilbert w - twiceTernaryHilbert (w - a))
    (hv : a ≤ v) : 2 * (finrank F (grade v) : ℤ) =
      (a : ℤ) * (2 * v + 3 - a) := by
  have h := hHilbert v
  rw [twiceGradedFinrank_of_nat] at h
  unfold twiceTernaryHilbert at h
  rw [max_eq_left (by omega), max_eq_left (by omega),
    max_eq_left (by omega), max_eq_left (by omega)] at h
  rw [h]
  ring

theorem curveSize_eq_finrank_of_hilbert {a t : ℕ}
    (hHilbert : ∀ w : ℤ, twiceGradedFinrank grade w =
      twiceTernaryHilbert w - twiceTernaryHilbert (w - a))
    (ht : a ≤ t) : curveSize a ((t : ℚ) - 2 * a) = (finrank F (grade t) : ℚ) := by
  have h : (2 : ℚ) * (finrank F (grade t) : ℚ) = (a : ℚ) * (2 * t + 3 - a) := by
    exact_mod_cast twice_finrank_curveGrade_of_ge grade hHilbert ht
  unfold curveSize
  nlinarith

variable [GradedAlgebra grade]

private theorem finrank_curveDivisor_of_hilbert [IsDomain A] [∀ i, FiniteDimensional F (grade i)]
    {a j t : ℕ}
    (hHilbert : ∀ w : ℤ, twiceGradedFinrank grade w =
      twiceTernaryHilbert w - twiceTernaryHilbert (w - a))
    (ht : a + j ≤ t) (Y : grade j) (hY : Y.val ≠ 0) :
    finrank F (quotientGrade grade (Ideal.span {Y.val}) t) = a * j := by
  have hjt : j ≤ t := by omega
  have h := finrank_quotientGrade_add_finrank grade Y hY hjt
  have h' : (finrank F (quotientGrade grade (Ideal.span {Y.val}) t) : ℤ) +
      (finrank F (grade (t - j)) : ℤ) = (finrank F (grade t) : ℤ) := by
    exact_mod_cast h
  have hs := twice_finrank_curveGrade_of_ge grade hHilbert (show a ≤ t - j by omega)
  have ht' := twice_finrank_curveGrade_of_ge grade hHilbert (show a ≤ t by omega)
  rw [Nat.cast_sub hjt] at hs
  have hdiff : (finrank F (quotientGrade grade (Ideal.span {Y.val}) t) : ℤ) =
      (a : ℤ) * j := by
    nlinarith [h', hs, ht']
  exact_mod_cast hdiff

private theorem gradedContractionRank_symm {t i : ℕ}
    [FiniteDimensional F (grade i)] (φ : Module.Dual F (grade t)) (hi : i ≤ t) :
    gradedContractionRank grade φ i = gradedContractionRank grade φ (t - i) := by
  rw [gradedContractionRank, gradedContractionRank,
    ← finrank_toApolarQuotient_eq_contraction grade φ hi,
    ← finrank_toApolarQuotient_eq_contraction grade φ (Nat.sub_le t i)]
  exact finrank_toApolarQuotient_symm grade φ hi

private theorem gradedContractionRank_of_principal
    [IsDomain A] {a j t i : ℕ} [FiniteDimensional F (grade i)]
    (hHilbert : ∀ w : ℤ, twiceGradedFinrank grade w =
      twiceTernaryHilbert w - twiceTernaryHilbert (w - a))
    (hia : i < a) (hit : i ≤ t) (φ : Module.Dual F (grade t))
    (Y : grade j) (hY : Y.val ≠ 0)
    (hPrincipal : ∀ x : grade i, x.val ∈ apolarIdeal (extendGradedFunctional grade φ) ↔
      x.val ∈ Ideal.span {Y.val}) :
    gradedContractionRank grade φ i = principalContractionRank i j := by
  unfold gradedContractionRank principalContractionRank shiftedTernaryNat
  by_cases hji : j ≤ i
  · rw [ite_eq_left hji,
      finrank_apolarContraction_eq_sub_of_principal_annihilator grade φ Y hY hji hit hPrincipal,
      finrank_curveGrade_below_of_hilbert grade hHilbert hia,
      finrank_curveGrade_below_of_hilbert grade hHilbert ((Nat.sub_le i j).trans_lt hia)]
  · rw [ite_eq_right hji, Nat.sub_zero,
      finrank_apolarContraction_eq_quotientGrade_of_annihilator_eq grade φ _ hit hPrincipal,
      finrank_quotientGrade_eq_of_lt_degree grade Y (lt_of_not_ge hji),
      finrank_curveGrade_below_of_hilbert grade hHilbert hia]

variable {grade}
variable {H : Type*} [Field H] [Algebra H F]

/-- For a functional with a principal apolar ideal in the cofactor degrees,
the retained equations and its least annihilator bound the remaining defect. -/
theorem graded_curve_rank_stratum_of_principal [IsDomain A]
    (C : GradedMultiplicationCoordinates grade H) {a j m n t : ℕ} {y : ℕ → ℕ}
    (hHilbert : ∀ w : ℤ, twiceGradedFinrank grade w =
      twiceTernaryHilbert w - twiceTernaryHilbert (w - a))
    (ht : 2 * a ≤ t + 2)
    (hy : ∀ ⦃i s⦄, i ≤ s → s < n → y s ≤ y i)
    (hypos : ∀ i < n, 1 ≤ y i) (hymax : ∀ i < n, y i + 3 ≤ a)
    (hmn : m < n) (hj : 1 ≤ j) (hjm : j ≤ y m)
    (hprefix : finrank F (grade t) ≤ ∑ i ∈ Finset.range (m + 1), ternaryNat (y i))
    (hbefore : (∑ i ∈ Finset.range n, quaternaryPredecessorSize (y i)) <
      a * curvePolynomial a ((t : ℚ) - 2 * a) / 6)
    (d : Fin m → ℕ) (hd : ∀ i, d i ≤ t) (hcof : ∀ i, t - d i = y i)
    (g : ∀ i, grade (d i)) (hind : AlgebraicIndependent H (retainedGradedCoefficients C d g))
    (φ : Module.Dual F (grade t)) (hpoint : ∃ k, φ (C.basis t k) = 1)
    (hann : ∀ i, (g i).val ∈ apolarIdeal (extendGradedFunctional grade φ))
    (Y : grade j) (hY₀ : Y.val ≠ 0) (hY : Y.val ∈ apolarIdeal (extendGradedFunctional grade φ))
    (hPrincipal : ∀ i < n, ∀ x : grade (y i),
      x.val ∈ apolarIdeal (extendGradedFunctional grade φ) ↔ x.val ∈ Ideal.span {Y.val}) :
    (∀ i < n, gradedContractionRank grade φ (y i) = principalContractionRank (y i) j) ∧
    let u := retainedGradedCoefficients C d g
    let point := fun k => φ (C.basis t k)
    let z := finrank F (grade t) - ∑ i ∈ Finset.range m, ternaryNat (y i)
    let defect := ∑ i ∈ Finset.range n \ Finset.range m, shiftedTernaryNat (y i) j
    defect < z ∧
      Algebra.trdeg (IntermediateField.adjoin H (Set.range u))
        (IntermediateField.adjoin (IntermediateField.adjoin H (Set.range u))
          (Set.range point)) ≤ ((z - 1 - defect : ℕ) : Cardinal) := by
  classical
  let (i : ℕ) : FiniteDimensional F (grade i) := Module.Finite.of_basis (C.basis i)
  have hdim (i : ℕ) : C.dim i = finrank F (grade i) := by
    rw [Module.finrank_eq_card_basis (C.basis i), Fintype.card_fin]
  have haj : a + j ≤ t := by have := hymax m hmn; omega
  have hh : (-2 : ℚ) ≤ (t : ℚ) - 2 * a := by exact_mod_cast (show (-2 : ℤ) ≤ (t : ℤ) - 2 * a by omega)
  have hsize := curveSize_eq_finrank_of_hilbert grade hHilbert (show a ≤ t by omega)
  have hranks (i : ℕ) (hi : i < n) :
      gradedContractionRank grade φ (y i) = principalContractionRank (y i) j := by
    have h := hymax i hi
    exact gradedContractionRank_of_principal grade hHilbert (by omega) (by omega) φ Y hY₀
      (hPrincipal i hi)
  refine ⟨hranks, ?_⟩
  obtain ⟨s, hs, k, hk, hannS⟩ :=
    exists_normalized_graded_witness C φ Y (fun h => hY₀ (congrArg Subtype.val h)) hY
  let Y' := s • Y
  have hY' : Y'.val ≠ 0 := smul_ne_zero hs hY₀
  let y' := (C.basis j).equivFun Y'
  let point := fun k => φ (C.basis t k)
  let R := fun i => pointConstraintMatrix (C.table (d i) t (hd i)) point
  let U := retainedGradedCoefficients C d g
  let B := singleGradedWitnessConstraint C (show j ≤ t by omega) Y'
  have hB : B.map (algebraMap (IntermediateField.adjoin H (Set.range y')) F) *ᵥ point = 0 := by
    rw [show B = singleGradedWitnessConstraint C (show j ≤ t by omega) Y' from rfl,
      singleGradedWitnessConstraint_map]
    exact (gradedWitnessConstraint_mulVec_eq_zero_iff C (show j ≤ t by omega) Y' φ).mpr hannS
  have hnull : Fintype.card (Fin (C.dim t)) - B.rank ≤ a * j := by
    rw [Fintype.card_fin, show B = singleGradedWitnessConstraint C (show j ≤ t by omega) Y' from rfl,
      singleGradedWitnessConstraint_nullity, finrank_curveDivisor_of_hilbert grade hHilbert haj Y' hY']
  have hR : (Matrix.blockDiagonal' R).map
      (algebraMap (IntermediateField.adjoin H (Set.range point)) F) *ᵥ U = 0 := by
    apply (blockDiagonal_conditions_eq_zero R U).mpr
    intro i
    rw [show R i = pointConstraintMatrix (C.table (d i) t (hd i)) point from rfl,
      pointConstraintMatrix_map, ← witnessConstraintMatrix_mulVec]
    exact (gradedWitnessConstraint_mulVec_eq_zero_iff C (hd i) (g i) φ).mpr (hann i)
  have hRank (i : Fin m) : (R i).rank = principalContractionRank (y i) j := by
    calc
      _ = gradedContractionRank grade φ (d i) := gradedPointConstraint_rank C (hd i) φ
      _ = gradedContractionRank grade φ (y i) := by
        rw [gradedContractionRank_symm grade φ (hd i), hcof i]
      _ = _ := hranks i (i.isLt.trans hmn)
  have hRanks : (∑ i ∈ Finset.range m, principalContractionRank (y i) j) ≤
      (Matrix.blockDiagonal' R).rank := by
    rw [rank_blockDiagonal_conditions]
    simp only [hRank]
    rw [Fin.sum_univ_eq_sum_range (fun i => principalContractionRank (y i) j)]
  have hYdim : Fintype.card (Fin (C.dim j)) = ternaryNat j := by
    rw [Fintype.card_fin, hdim, finrank_curveGrade_below_of_hilbert grade hHilbert]
    have := hymax m hmn
    omega
  exact curve_rank_stratum_estimate hy hypos hymax hmn hj hjm hh hsize hprefix hbefore
    y' point U ⟨k, hk⟩ hpoint hind hYdim B hB hnull (Matrix.blockDiagonal' R) hR hRanks

end FrobergFour.Mixed

module

public import FrobergFour.Mixed.GenericCISocle
public import FrobergFour.Mixed.PointChart
public import FrobergFour.Mixed.PointChartGeneration
public import FrobergFour.Mixed.BinaryCIResidue

/-! # The residue pairing of a generic complete-intersection point chart -/

@[expose] public section

noncomputable section

namespace FrobergFourMixed

open MvPolynomial HomogeneousLocalization Module FrobergFour.Mixed

attribute [local instance] MvPolynomial.gradedAlgebra genericPointGradedAlgebra homogeneousAwayAlgebra

variable {n : ℕ}

abbrev ambientPointForms (d : Fin n → ℕ) :=
  coefficientForms (GenericField (n + 1) d) (n + 1) d (genericCoefficients (n + 1) d)

abbrev restrictedPointForms (d : Fin n → ℕ) (i : Fin n) :=
  coordinateSectionForms n (d i) (ambientPointForms d i)

theorem genericCI_coordinateSection_ker (hn : 0 < n) (d : Fin n → ℕ) (t : ℕ)
    (ht : t < pointSocleDegree d) :
    let L := GenericField (n + 1) d
    let g := restrictedPointForms d
    (coordinateQuotientMap g t).ker = (formToRingQuotient L n (degreeIdeal L n d g) t).ker := by
  dsimp only
  let K := GenericField n d
  let L := GenericField (n + 1) d
  let f := coefficientForms K n d (genericCoefficients n d)
  let g := restrictedPointForms d
  let e := coordinateCoefficientIndex n d
  let a := genericCoefficients (n + 1) d ∘ e
  let M := universalSocleAugmentedMatrix ℚ n d t
  have hg : g = coefficientForms L n d a := by
    funext i
    exact coordinateSectionForms_coefficientForms (genericCoefficients (n + 1) d) i
  obtain ⟨D, hD, htest⟩ := matrix_rank_principal_open (F := K) M
  have hne : eval₂ (algebraMap ℚ L) a D ≠ 0 := by
    change eval₂ (algebraMap ℚ L) (genericCoefficients (n + 1) d ∘ e) D ≠ 0
    rw [← eval₂_rename, eval₂_genericCoefficients]
    apply (map_ne_zero_iff _ (IsFractionRing.injective (MvPolynomial (CoefficientIndex (n + 1) d) ℚ) L)).mpr
    exact fun hz => hD ((rename_eq_zero_iff_of_injective D e.injective).mp hz)
  have hr := htest (algebraMap ℚ L) a hne
  rw [universalSocleAugmentedMatrix_specialization_rank, ← hg, ← eval₂_genericCoefficients_eq,
    universalSocleAugmentedMatrix_specialization_rank] at hr
  have hdim (v : ℕ) : hilbertFunction L n (degreeIdeal L n d g) v =
      hilbertFunction K n (degreeIdeal K n d f) v := genericHilbertFunction_coordinateSection n d v
  exact ker_coordinateQuotientMap_of_rank_le f g t (genericCI_ker_coordinateQuotientMap hn d t ht)
    hdim hr.ge

private def genericPointCoordinateReductionEquiv (d : Fin n → ℕ) :
    (GenericPointRing d ⧸ Ideal.span {genericChartCoordinate d}) ≃ₐ[GenericField (n + 1) d]
      Poly (GenericField (n + 1) d) n ⧸ degreeIdeal (GenericField (n + 1) d) n d (restrictedPointForms d) :=
  (coordinateReductionEquiv n (genericPointIdeal d)).trans
    (Ideal.quotientEquivAlgOfEq _ (coordinateSection_map_degreeIdeal (ambientPointForms d)))

@[simp]
private theorem genericPointCoordinateReductionEquiv_apply (d : Fin n → ℕ)
    (v : ℕ) (p : Forms (GenericField (n + 1) d) (n + 1) v) :
    genericPointCoordinateReductionEquiv d
      (reductionMap (genericPointGradation d) (genericChartCoordinate d) v
        (quotientGradeMap (Forms (GenericField (n + 1) d) (n + 1)) (genericPointIdeal d) v p)) =
      Ideal.Quotient.mk _ (coordinateSection n p.val) := by
  unfold genericPointCoordinateReductionEquiv
  rw [AlgEquiv.trans_apply]
  have h := coordinateReductionEquiv_apply_mk n (genericPointIdeal d) p.val
  rw [show coordinateReductionEquiv n (genericPointIdeal d)
      (reductionMap (genericPointGradation d) (genericChartCoordinate d) v
        (quotientGradeMap (Forms (GenericField (n + 1) d) (n + 1)) (genericPointIdeal d) v p)) = _ from h]
  exact Ideal.quotientEquivAlgOfEq_mk _ _ _

theorem finrank_genericPointReductionMap (d : Fin n → ℕ) (v : ℕ) :
    finrank (GenericField (n + 1) d)
      (reductionMap (genericPointGradation d) (genericChartCoordinate d) v).range =
      genericHilbertFunction n d v := by
  change finrank _ (reductionMap (quotientGrade (Forms (GenericField (n + 1) d) (n + 1))
    (genericPointIdeal d)) (Ideal.Quotient.mk (genericPointIdeal d) (X 0)) v).range = _
  rw [finrank_coordinateReductionMap, coordinateSection_map_degreeIdeal]
  exact genericHilbertFunction_coordinateSection n d v

/-- The coordinate reduction is a ternary complete intersection when the
point chart arises from three generic forms in four variables. This proof also
applies to any number of variables. -/
theorem genericPointReduction_top (hn : 0 < n) (d : Fin n → ℕ) (hd : ∀ i, 0 < d i) :
    let L := GenericField (n + 1) d
    let G := genericPointGradation d
    let s := pointSocleDegree d
    let r := reductionMap G (genericChartCoordinate d)
    finrank L (r s).range = 1 ∧
      (∀ i > s, r i = 0) ∧
      ∀ i ≤ s, ∀ x : G i, r i x ≠ 0 → ∃ y : G (s - i), r i x * r (s - i) y ≠ 0 := by
  let L := GenericField (n + 1) d
  let G := genericPointGradation d
  let s := pointSocleDegree d
  let r := reductionMap G (genericChartCoordinate d)
  let g := restrictedPointForms d
  let J := degreeIdeal L n d g
  let e := genericPointCoordinateReductionEquiv d
  obtain ⟨hs, hv⟩ := genericCI_hilbert_top hn d hd
  have hdim (v : ℕ) : finrank L (r v).range = genericHilbertFunction n d v :=
    finrank_genericPointReductionMap d v
  change finrank L (r s).range = 1 ∧ (∀ i > s, r i = 0) ∧ _
  refine ⟨(hdim s).trans hs, ?_, ?_⟩
  · intro i hi
    let _ := genericPointGradation_finite d i
    have hsub := Module.finrank_zero_iff.mp ((hdim i).trans (hv i hi))
    ext x
    exact congrArg Subtype.val (hsub.elim ⟨r i x, ⟨x, rfl⟩⟩ 0)
  · intro i hi x hx
    obtain ⟨p, rfl⟩ := quotientGradeMap_surjective (Forms L (n + 1)) (genericPointIdeal d) i x
    have hp : (coordinateSectionForms n i p).val ∉ J := by
      intro h
      apply hx
      apply e.injective
      rw [map_zero]
      exact (genericPointCoordinateReductionEquiv_apply d i p).trans (Ideal.Quotient.eq_zero_iff_mem.mpr h)
    obtain ⟨q, hq⟩ := exists_top_multiplier_of_coordinate_kernels g s (genericCI_coordinateSection_ker hn d)
      i hi (coordinateSectionForms n i p) hp
    obtain ⟨q', hq'⟩ := coordinateSectionForms_surjective n (s - i) q
    refine ⟨quotientGradeMap (Forms L (n + 1)) (genericPointIdeal d) (s - i) q', fun h => hq ?_⟩
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    have hz := congrArg e h
    change genericPointCoordinateReductionEquiv d
      (r i (quotientGradeMap (Forms L (n + 1)) (genericPointIdeal d) i p) *
        r (s - i) (quotientGradeMap (Forms L (n + 1)) (genericPointIdeal d) (s - i) q')) = _ at hz
    rw [map_mul, map_zero]
      at hz
    change genericPointCoordinateReductionEquiv d
      (reductionMap G (genericChartCoordinate d) i (quotientGradeMap (Forms L (n + 1)) (genericPointIdeal d) i p)) *
      genericPointCoordinateReductionEquiv d
      (reductionMap G (genericChartCoordinate d) (s - i)
        (quotientGradeMap (Forms L (n + 1)) (genericPointIdeal d) (s - i) q')) = 0 at hz
    rw [genericPointCoordinateReductionEquiv_apply, genericPointCoordinateReductionEquiv_apply, ← map_mul] at hz
    exact (congrArg (fun z => Ideal.Quotient.mk J (coordinateSection n p.val * z.val)) hq') ▸ hz

theorem genericPointChart_residue (hn : 0 < n) (d : Fin n → ℕ) (hd : ∀ i, 0 < d i)
    (hreg : genericChartCoordinate d ∈ nonZeroDivisors (GenericPointRing d)) :
    let s := pointSocleDegree d
    let P := dehomogeneousPiece (genericPointGradation d) (genericChartCoordinate_mem d)
    ∃ ρ : Module.Dual (GenericField (n + 1) d) (GenericPointChart d),
      ρ ≠ 0 ∧ P s = ⊤ ∧
      ∀ v : ℤ, (P v).dualAnnihilator.comap (residuePairing ρ) = P ((s : ℤ) - 1 - v) := by
  let G := genericPointGradation d
  let hH := genericChartCoordinate_mem d
  let s := pointSocleDegree d
  let _ := genericPointGradation_finite d s
  obtain ⟨hsocle, hvanish, hperfect⟩ := genericPointReduction_top hn d hd
  have hsurj := (genericPointGradeEquivChart d hreg s le_rfl).surjective
  change Function.Surjective (dehomogenize G hH s) at hsurj
  have hcodim := (finrank_dehomogeneousPiece_quotient G hH hreg s hsurj).trans hsocle
  obtain ⟨ρ, hρ, hker⟩ := exists_residueFunctional _ hcodim
  have hr := residuePairing_of_artinian_reduction G hH hreg s hvanish hsocle hperfect ρ hρ hker.ge
  exact ⟨ρ, hρ, hr.1, hr.2.2.2⟩

theorem finrank_genericPointPiece (d : Fin n → ℕ)
    (hreg : genericChartCoordinate d ∈ nonZeroDivisors (GenericPointRing d)) (v : ℕ) :
    finrank (GenericField (n + 1) d)
      (dehomogeneousPiece (genericPointGradation d) (genericChartCoordinate_mem d) v) =
      genericHilbertFunction (n + 1) d v := by
  rw [dehomogeneousPiece_nat, LinearMap.finrank_range_of_inj
    (dehomogenize_injective (genericPointGradation d) (genericChartCoordinate_mem d) hreg _),
    genericPointGradation_eq_range]
  rfl

/-- Up to the socle, each successive level of the point filtration is
strictly larger because its Artinian reduction is nonzero. -/
theorem genericPointPiece_strict (hn : 0 < n) (d : Fin n → ℕ) (hd : ∀ i, 0 < d i)
    (hreg : genericChartCoordinate d ∈ nonZeroDivisors (GenericPointRing d))
    (v : ℕ) (hv : v ≤ pointSocleDegree d) :
    let P := dehomogeneousPiece (genericPointGradation d) (genericChartCoordinate_mem d)
    P ((v : ℤ) - 1) < P v := by
  let P := dehomogeneousPiece (genericPointGradation d) (genericChartCoordinate_mem d)
  refine lt_of_le_of_ne (dehomogeneousPiece_mono _ _ (by omega)) ?_
  intro h
  have hr : reductionMap (genericPointGradation d) (genericChartCoordinate d) v = 0 := by
    ext x
    apply (dehomogenize_mem_previous_iff_reduction_zero _ _ hreg v x).mp
    rw [h]
    change dehomogenize (genericPointGradation d) (genericChartCoordinate_mem d) v x ∈ P v
    unfold P
    rw [dehomogeneousPiece_nat]
    exact LinearMap.mem_range_self _ _
  have hz : genericHilbertFunction n d v = 0 := by
    rw [← finrank_genericPointReductionMap, hr, LinearMap.range_zero, finrank_bot]
  have htop := (genericCI_hilbert_top hn d hd).1
  have hz' := hilbertFunction_zero_of_le _ hv hz
  change genericHilbertFunction n d (pointSocleDegree d) = 0 at hz'
  change genericHilbertFunction n d (pointSocleDegree d) = 1 at htop
  omega

/-- At a stable target degree, any one cofactor and its complementary
cofactor have dimensions whose sum exceeds the point count. -/
theorem genericPointHilbert_complement_exceeds (hn : 0 < n) (d : Fin n → ℕ)
    (hd : ∀ i, 0 < d i) (hreg : genericChartCoordinate d ∈ nonZeroDivisors (GenericPointRing d))
    (v t : ℕ) (ht : pointSocleDegree d ≤ t) :
    (∏ i, d i) < genericHilbertFunction (n + 1) d v + genericHilbertFunction (n + 1) d (t - v) := by
  let L := GenericField (n + 1) d
  let E := GenericPointChart d
  let s := pointSocleDegree d
  let P := dehomogeneousPiece (genericPointGradation d) (genericChartCoordinate_mem d)
  let _ : Field E := genericPointChartField d hd
  let _ : Module.Finite L E := genericPointChart_moduleFinite d hreg
  obtain ⟨ρ, hρ, htop, horth⟩ := genericPointChart_residue hn d hd hreg
  have hdual : residueOrthogonal ρ (P v) = P ((s : ℤ) - 1 - v) := by
    unfold P s
    rw [← horth (v : ℤ)]
    ext x
    rw [mem_residueOrthogonal, Submodule.mem_comap, Submodule.mem_dualAnnihilator]
    simp only [residuePairing_apply, mul_comm x]
  have hdim := finrank_add_finrank_residueOrthogonal ρ hρ (P v)
  rw [hdual, genericPointChart_finrank d hreg] at hdim
  have hpmono : Monotone P := dehomogeneousPiece_mono _ _
  have hlt : P ((s : ℤ) - 1 - v) < P (t - v : ℕ) := by
    by_cases hvs : v ≤ s
    · have h := genericPointPiece_strict hn d hd hreg (s - v) (Nat.sub_le _ _)
      have hleft : ((s - v : ℕ) : ℤ) - 1 = (s : ℤ) - 1 - v := by
        rw [Int.ofNat_sub hvs]
        omega
      rw [hleft] at h
      exact h.trans_le (hpmono (by exact_mod_cast Nat.sub_le_sub_right ht v))
    · have h := genericPointPiece_strict hn d hd hreg 0 (Nat.zero_le _)
      have hle : (s : ℤ) - 1 - v ≤ (0 : ℤ) - 1 := by omega
      exact (hpmono hle).trans_lt (h.trans_le (hpmono (Int.natCast_nonneg _)))
  have hstrict := Submodule.finrank_lt_finrank_of_lt hlt
  rw [← finrank_genericPointPiece d hreg v, ← finrank_genericPointPiece d hreg (t - v)]
  change (∏ i, d i) < finrank L (P v) + finrank L (P (t - v : ℕ))
  rw [← hdim]
  exact Nat.add_lt_add_left hstrict _

set_option maxHeartbeats 1000000 in
/-- The specialization in the stable range of the first projective point
scheme. The selected remaining forms are genuine homogeneous polynomials over
the first forms' coefficient field. -/
theorem exists_genericPointChart_hilbertFunction (hn : 0 < n) (d : Fin n → ℕ)
    (hd : ∀ i, 0 < d i) (hreg : genericChartCoordinate d ∈ nonZeroDivisors (GenericPointRing d))
    {r : ℕ} (e : Fin r → ℕ) (t : ℕ) (ht : pointSocleDegree d ≤ t) (he : ∀ i, e i ≤ t) :
    let L := GenericField (n + 1) d
    ∃ f : (i : Fin r) → Forms L (n + 1) (e i),
      hilbertFunction L (n + 1) (genericPointIdeal d ⊔ Ideal.span (Set.range (fun i => (f i).val))) t =
        (∏ i, d i) - ∑ i, genericHilbertFunction (n + 1) d (t - e i) := by
  let L := GenericField (n + 1) d
  let f₀ := ambientPointForms d
  let H := genericChartCoordinate d
  let hH : H ∈ PointChart.grade f₀ 1 := genericChartCoordinate_mem d
  let E := GenericPointChart d
  let s := pointSocleDegree d
  let _ : Infinite L := Infinite.of_injective (algebraMap ℚ L) (algebraMap ℚ L).injective
  let P := PointChart.piece f₀ hH
  let ev := PointChart.evaluation f₀ hH
  let v : CoefficientIndex (n + 1) e → E :=
    fun p => ev (e p.1) ((formsBasis L (n + 1) (e p.1)) p.2)
  obtain ⟨ρ, hρ, htop, horth⟩ := genericPointChart_residue hn d hd hreg
  have hspan (i : Fin r) : P (e i) = Submodule.span L (v '' {p | p.1 = i}) := by
    let b := formsBasis L (n + 1) (e i)
    have hr : v '' {p | p.1 = i} = (ev (e i)) '' Set.range b := by
      ext x
      constructor
      · rintro ⟨⟨j, p⟩, hj, rfl⟩
        change j = i at hj
        subst j
        exact ⟨b p, ⟨p, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨p, rfl⟩, rfl⟩
        exact ⟨⟨i, p⟩, rfl, rfl⟩
    rw [hr, ← Submodule.map_span, b.span_eq, Submodule.map_top]
    exact (PointChart.range_evaluation f₀ hH (e i)).symm
  obtain ⟨f, hf⟩ := PointChart.exists_hilbertFunction_specialization f₀ hH
    (genericPointChart_isField d hd) hreg e t s ht he (PointChart.adjoin_piece_one_eq_top f₀ hH)
    ρ hρ htop horth Sigma.fst v hspan
  refine ⟨f, hf.trans ?_⟩
  change finrank L E - (∑ i, finrank L (P ((t : ℤ) - e i))) = _
  have hdim (i : Fin r) : finrank L (P ((t : ℤ) - e i)) =
      genericHilbertFunction (n + 1) d (t - e i) := by
    change finrank L (dehomogeneousPiece (genericPointGradation d) (genericChartCoordinate_mem d)
      ((t : ℤ) - e i)) = _
    rw [← Int.ofNat_sub (he i), finrank_genericPointPiece d hreg]
  rw [genericPointChart_finrank d hreg]
  simp only [hdim]

end FrobergFourMixed

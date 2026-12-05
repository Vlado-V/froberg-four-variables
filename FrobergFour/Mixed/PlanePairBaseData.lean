module

public import FrobergFour.Mixed.PlanePairCoefficients
public import FrobergFour.Mixed.GenericPlaneCIResidue

/-! The actual fixed ternary pair descends to its own rational coefficient
field, together with its dehomogeneous chart and residue pairing. -/

@[expose] public section

noncomputable section

namespace FrobergFourMixed.PlaneInductionTuple

open FrobergFour.Mixed FrobergFourMixed MvPolynomial HomogeneousLocalization

attribute [local instance] MvPolynomial.gradedAlgebra homogeneousAwayAlgebra

variable {m k : ℕ} (d : Fin 2 → ℕ) (a : Fin m → ℕ) (e : Fin k → ℕ)

abbrev planePairBaseCoefficients (i : CoefficientIndex 3 d) : PlanePairBase d a e :=
  ⟨fixedPlaneCoefficients d a e i, IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩⟩

abbrev planePairBaseFixed (i : Fin 2) : Forms (PlanePairBase d a e) 3 (d i) :=
  coefficientForms (PlanePairBase d a e) 3 d (planePairBaseCoefficients d a e) i

theorem planePairBaseFixed_map (i : Fin 2) :
    MvPolynomial.map (algebraMap (PlanePairBase d a e) (F d a e))
      (planePairBaseFixed d a e i).val = (planeFixed d a e i).val := by
  rw [planeFixed_eq_embedded, coefficientForms_val_sum, coefficientForms_val_sum, map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [MvPolynomial.map_monomial]
  rfl

private theorem planePairBaseFixed_map_generic (i : Fin 2) :
    MvPolynomial.map (planePairBaseEquiv d a e).toRingHom
      (coefficientForms (GenericField 3 d) 3 d (genericCoefficients 3 d) i).val =
      (planePairBaseFixed d a e i).val := by
  rw [coefficientForms_val_sum, coefficientForms_val_sum, map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [MvPolynomial.map_monomial]
  apply congrArg (monomial (monomialExponent 3 (d i) j))
  apply Subtype.ext
  exact planePairBaseEquiv_coefficient d a e ⟨i, j⟩

private theorem coordinateSection_map {K L : Type*} [Field K] [Field L] (φ : K →+* L)
    (n : ℕ) (p : Poly K (n+1)) :
    coordinateSection n (MvPolynomial.map φ p) = MvPolynomial.map φ (coordinateSection n p) := by
  have h : (coordinateSection (K := L) n).toRingHom.comp (MvPolynomial.map φ) =
      (MvPolynomial.map φ).comp (coordinateSection (K := K) n).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.map_C]
      rw [show coordinateSection (K := L) n (C (φ c)) = C (φ c) from (coordinateSection n).commutes _,
        show coordinateSection (K := K) n (C c) = C c from (coordinateSection n).commutes _,
        MvPolynomial.map_C]
    · intro i
      induction i using Fin.cases with
      | zero => simp
      | succ i => simp
  exact DFunLike.congr_fun h p

theorem planePairBase_binaryRestrictions (hd : ∀ i, 0 < d i) :
    let f := planePairBaseFixed d a e
    coordinateSection 2 (f 0).val ≠ 0 ∧ coordinateSection 2 (f 1).val ≠ 0 ∧
      IsRelPrime (coordinateSection 2 (f 0).val) (coordinateSection 2 (f 1).val) := by
  let φ := MvPolynomial.mapEquiv (Fin 2) (planePairBaseEquiv d a e)
  let f := coefficientForms (GenericField 3 d) 3 d (genericCoefficients 3 d)
  have hv (i : Fin 2) : φ (coordinateSection 2 (f i).val) =
      coordinateSection 2 (planePairBaseFixed d a e i).val := by
    change MvPolynomial.map (planePairBaseEquiv d a e).toRingHom (coordinateSection 2 (f i).val) = _
    rw [← coordinateSection_map, planePairBaseFixed_map_generic]
  obtain ⟨h₀, h₁, hrel⟩ := genericPlaneCI_binaryRestrictions d hd
  dsimp only
  rw [← hv 0, ← hv 1]
  refine ⟨(map_ne_zero_iff _ φ.injective).2 h₀, (map_ne_zero_iff _ φ.injective).2 h₁, ?_⟩
  apply IsRelPrime.of_map (f := φ.symm)
  simpa only [RingEquiv.symm_apply_apply] using hrel

abbrev PlanePairBaseChart :=
  PlaneCIChart (planePairBaseFixed d a e 0) (planePairBaseFixed d a e 1)

theorem planePairBaseChart_isField (hd : ∀ i, 0 < d i) :
    IsField (PlanePairBaseChart d a e) := by
  let K := PlanePairBase d a e
  let f := planePairBaseFixed d a e 0
  let g := planePairBaseFixed d a e 1
  let I := planeCIIdeal f g
  let J := I.map (coordinateAtOne 2).toRingHom
  let φ := MvPolynomial.mapEquiv (Fin 2) (planePairBaseEquiv d a e)
  have hmap : J = (genericDehomogeneousIdeal d).map φ.toRingHom := by
    unfold J I genericDehomogeneousIdeal genericPointIdeal degreeIdeal planeCIIdeal
    simp only [Ideal.map_span, Set.image_insert_eq, Set.image_singleton]
    congr 1
    ext p
    simp only [Set.mem_image, Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
    have hval (i : Fin 2) :
        φ (coordinateAtOne 2
          (coefficientForms (GenericField 3 d) 3 d (genericCoefficients 3 d) i).val) =
        coordinateAtOne 2 (planePairBaseFixed d a e i).val := by
      change MvPolynomial.map (planePairBaseEquiv d a e).toRingHom (coordinateAtOne 2 _) = _
      rw [← coordinateAtOne_map, planePairBaseFixed_map_generic]
    constructor
    · intro hp
      rcases hp with hp | hp
      · exact ⟨_, ⟨_, ⟨0, rfl⟩, rfl⟩, (hval 0).trans hp.symm⟩
      · exact ⟨_, ⟨_, ⟨1, rfl⟩, rfl⟩, (hval 1).trans hp.symm⟩
    · rintro ⟨_, ⟨_, ⟨i, rfl⟩, rfl⟩, rfl⟩
      fin_cases i
      · exact Or.inl (hval 0)
      · exact Or.inr (hval 1)
  let E := (awayEquivAffineSection _ (planeCISection_mem f g)).trans
    (coordinateAtOneReductionEquiv 2 I).toRingEquiv
  let B := Ideal.quotientEquiv (genericDehomogeneousIdeal d) J φ hmap
  exact (E.trans B.symm).toMulEquiv.isField (genericDehomogeneousQuotient_isField d hd)

end FrobergFourMixed.PlaneInductionTuple

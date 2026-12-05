module

public import FrobergFour.Mixed.GenericPlaneInterpolation
public import Mathlib.Logic.Equiv.Set
import Mathlib.Algebra.CharP.Algebra

/-! The generic affine point field with additional independent coefficients.
The embedded coefficients split into their constant and nonconstant terms,
leaving the complementary coefficients in the ground coefficient ring. -/

@[expose] public section

namespace FrobergFourMixed

open MvPolynomial
open FrobergFour.Mixed FrobergFour.Mixed.GenericIncidence

noncomputable section

variable {n : ℕ} {σ : Type*} {d : Fin n → ℕ}

abbrev ExtraChartCoefficients (emb : CoefficientIndex (n + 1) d ↪ σ) :=
  (Set.range emb)ᶜ

abbrev ExtraChartBase (emb : CoefficientIndex (n + 1) d ↪ σ) :=
  MvPolynomial (ExtraChartCoefficients emb) ℚ

abbrev ExtendedChartRing (emb : CoefficientIndex (n + 1) d ↪ σ) :=
  Coefficients (Fin n) (MvPolynomial (ChartNonconstantIndex d) (ExtraChartBase emb))

/-- The independent coefficients are partitioned into constants on the chart,
nonconstant coefficients, and the additional indices. -/
def embeddedChartIndexEquiv (emb : CoefficientIndex (n + 1) d ↪ σ) :
    σ ≃ Fin n ⊕ (ChartNonconstantIndex d ⊕ ExtraChartCoefficients emb) := by
  classical
  exact (((Equiv.sumCongr (Equiv.ofInjective emb emb.injective) (Equiv.refl _)).trans
      (Equiv.Set.sumCompl (Set.range emb))).symm.trans
      (Equiv.sumCongr (chartCoefficientIndexEquiv d) (Equiv.refl _))).trans
      (Equiv.sumAssoc _ _ _)

theorem embeddedChartIndexEquiv_apply (emb : CoefficientIndex (n + 1) d ↪ σ)
    (j : CoefficientIndex (n + 1) d) :
    embeddedChartIndexEquiv emb (emb j) =
      Sum.elim Sum.inl (fun e => Sum.inr (Sum.inl e)) (chartCoefficientIndexEquiv d j) := by
  classical
  let e := (Equiv.sumCongr (Equiv.ofInjective emb emb.injective) (Equiv.refl _)).trans
    (Equiv.Set.sumCompl (Set.range emb))
  have he : e.symm (emb j) = Sum.inl j := e.symm_apply_eq.mpr rfl
  change (Equiv.sumAssoc _ _ _) ((Equiv.sumCongr (chartCoefficientIndexEquiv d) (Equiv.refl _))
    (e.symm (emb j))) = _
  rw [he]
  change (Equiv.sumAssoc _ _ _) (Sum.inl (chartCoefficientIndexEquiv d j)) = _
  cases chartCoefficientIndexEquiv d j <;> rfl

/-- The equivalent nested polynomial rings split off all extra coefficients. -/
def extendedChartRingEquiv (emb : CoefficientIndex (n + 1) d ↪ σ) :
    MvPolynomial σ ℚ ≃+* ExtendedChartRing emb :=
  (MvPolynomial.renameEquiv ℚ (embeddedChartIndexEquiv emb)).toRingEquiv.trans
    ((MvPolynomial.sumRingEquiv ℚ (Fin n) _).trans
      (MvPolynomial.mapEquiv (Fin n)
        (MvPolynomial.sumRingEquiv ℚ (ChartNonconstantIndex d) (ExtraChartCoefficients emb))))

def extendedChartFieldEquiv (emb : CoefficientIndex (n + 1) d ↪ σ) :
    FractionRing (MvPolynomial σ ℚ) ≃+* FractionRing (ExtendedChartRing emb) :=
  IsFractionRing.ringEquivOfRingEquiv (extendedChartRingEquiv emb)

abbrev embeddedChartCoefficients (emb : CoefficientIndex (n + 1) d ↪ σ) :
    CoefficientIndex (n + 1) d → FractionRing (MvPolynomial σ ℚ) :=
  fun i => algebraMap (MvPolynomial σ ℚ) _ (X (emb i))

private theorem extendedChartRingEquiv_X (emb : CoefficientIndex (n + 1) d ↪ σ)
    (j : Fin n ⊕ ChartNonconstantIndex d) :
    extendedChartRingEquiv emb (X (emb ((chartCoefficientIndexEquiv d).symm j))) =
      Sum.elim X (fun e => C (X e)) j := by
  change MvPolynomial.map (MvPolynomial.sumRingEquiv ℚ (ChartNonconstantIndex d)
    (ExtraChartCoefficients emb)).toRingHom
    (MvPolynomial.sumRingEquiv ℚ (Fin n) _ (MvPolynomial.rename (embeddedChartIndexEquiv emb)
      (X (emb ((chartCoefficientIndexEquiv d).symm j))))) = _
  rw [MvPolynomial.rename_X, embeddedChartIndexEquiv_apply, Equiv.apply_symm_apply]
  cases j <;> simp [MvPolynomial.sumRingEquiv_X_inl, MvPolynomial.sumRingEquiv_X_inr]

theorem extendedChartFieldEquiv_coefficients (emb : CoefficientIndex (n + 1) d ↪ σ)
    (j : Fin n ⊕ ChartNonconstantIndex d) :
    extendedChartFieldEquiv emb (embeddedChartCoefficients emb ((chartCoefficientIndexEquiv d).symm j)) =
      algebraMap (ExtendedChartRing emb) (FractionRing (ExtendedChartRing emb))
        (Sum.elim X (fun e => C (X e)) j) := by
  rw [extendedChartFieldEquiv, embeddedChartCoefficients,
    IsFractionRing.ringEquivOfRingEquiv_algebraMap, extendedChartRingEquiv_X]

abbrev extendedChartPolynomialParts (emb : CoefficientIndex (n + 1) d ↪ σ) :=
  genericPolynomialParts (ExtraChartBase emb) (fun i : Fin n => affineSupport n (d i))

theorem embeddedChartEquation_dehomogenized (emb : CoefficientIndex (n + 1) d ↪ σ) (i : Fin n) :
    MvPolynomial.map (extendedChartFieldEquiv emb).toRingHom
      (coordinateAtOne n (coefficientForms _ (n + 1) d (embeddedChartCoefficients emb) i).val) =
      MvPolynomial.map (algebraMap (ExtendedChartRing emb) (FractionRing (ExtendedChartRing emb)))
        (equation (extendedChartPolynomialParts emb) i) := by
  classical
  let B := ExtendedChartRing emb
  let F := FractionRing B
  let φ := extendedChartFieldEquiv emb
  let a := algebraMap B F
  let e := monomialAtOneEquiv n (d i)
  let f : Unit ⊕ ↥(affineSupport n (d i)) → MvPolynomial (Fin n) F :=
    Sum.elim (fun _ => C (a (X i))) (fun s => monomial s.1 (a (C (X ⟨i, s⟩))))
  simp only [coefficientForms_val_sum, map_sum, coordinateAtOne_monomial, map_monomial]
  refine (Fintype.sum_equiv e _ f (fun s => ?_)).trans ?_
  · obtain ⟨j, rfl⟩ := e.symm.surjective s
    rw [Equiv.apply_symm_apply]
    change monomial (monomialAtOneTail n (d i) (e.symm j))
      (φ (embeddedChartCoefficients emb ⟨i, e.symm j⟩)) = f j
    rcases j with u | s
    · cases u
      rw [tail_monomialAtOneEquiv_symm_inl, ← chartCoefficientIndexEquiv_symm_inl,
        extendedChartFieldEquiv_coefficients]
      simp [f, a]
      rfl
    · rw [tail_monomialAtOneEquiv_symm_inr, ← chartCoefficientIndexEquiv_symm_inr d ⟨i, s⟩,
        extendedChartFieldEquiv_coefficients]
      rfl
  · simp only [Fintype.sum_sum_type, f, Sum.elim_inl, Sum.elim_inr, Finset.sum_const,
      Finset.card_univ, Fintype.card_unit, one_nsmul, equation, map_add, map_C,
      genericPolynomialParts, map_sum, map_monomial, a]
    rfl

abbrev embeddedPointIdeal (emb : CoefficientIndex (n + 1) d ↪ σ) :
    Ideal (Poly (FractionRing (MvPolynomial σ ℚ)) (n + 1)) :=
  degreeIdeal _ (n + 1) d (coefficientForms _ (n + 1) d (embeddedChartCoefficients emb))

abbrev embeddedDehomogeneousIdeal (emb : CoefficientIndex (n + 1) d ↪ σ) :
    Ideal (Poly (FractionRing (MvPolynomial σ ℚ)) n) :=
  (embeddedPointIdeal emb).map (coordinateAtOne n).toRingHom

theorem map_embeddedDehomogeneousIdeal (emb : CoefficientIndex (n + 1) d ↪ σ) :
    (embeddedDehomogeneousIdeal emb).map
      (MvPolynomial.mapEquiv (Fin n) (extendedChartFieldEquiv emb)).toRingHom =
      genericIdeal (extendedChartPolynomialParts emb) := by
  simp only [embeddedDehomogeneousIdeal, embeddedPointIdeal, degreeIdeal,
    Ideal.map_span, ← Set.range_comp, genericIdeal_eq_span]
  apply congrArg Ideal.span
  apply congrArg Set.range
  funext i
  exact embeddedChartEquation_dehomogenized emb i

def embeddedDehomogeneousQuotientEquiv (emb : CoefficientIndex (n + 1) d ↪ σ) :
    (Poly (FractionRing (MvPolynomial σ ℚ)) n ⧸ embeddedDehomogeneousIdeal emb) ≃+*
      GenericFibre (extendedChartPolynomialParts emb) :=
  Ideal.quotientEquiv _ _ (MvPolynomial.mapEquiv (Fin n) (extendedChartFieldEquiv emb))
    (map_embeddedDehomogeneousIdeal emb).symm

/-- The affine point algebra remains a field when the coefficients are an
independent subfamily of a larger rational coefficient field. -/
theorem embeddedDehomogeneousQuotient_isField (emb : CoefficientIndex (n + 1) d ↪ σ)
    (hd : ∀ i, 0 < d i) :
    IsField (Poly (FractionRing (MvPolynomial σ ℚ)) n ⧸ embeddedDehomogeneousIdeal emb) := by
  apply (embeddedDehomogeneousQuotientEquiv emb).toMulEquiv.isField
  apply genericFibre_isField_of_support _ _ d hd
  intro i
  rw [mem_affineSupport, Finsupp.degree_single]
  refine ⟨?_, le_rfl⟩
  intro h0
  have h := congrArg (fun x : Fin n →₀ ℕ => x i) h0
  simpa using (Nat.ne_of_gt (hd i)) (by simpa using h)

/-- In particular the chart of a generic plane pair is a field over any
rational coefficient field carrying its independent coefficients. -/
theorem embeddedPlaneCI_chart_isField {d : Fin 2 → ℕ} (emb : CoefficientIndex 3 d ↪ σ)
    (hd : ∀ i, 0 < d i) :
    let f := coefficientForms _ 3 d (embeddedChartCoefficients emb)
    IsField (PlaneCIChart (f 0) (f 1)) := by
  let F := FractionRing (MvPolynomial σ ℚ)
  let f := coefficientForms F 3 d (embeddedChartCoefficients emb)
  have hI : planeCIIdeal (f 0) (f 1) = embeddedPointIdeal emb := by
    unfold planeCIIdeal embeddedPointIdeal degreeIdeal
    congr 1
    ext x
    simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff, Fin.exists_fin_two]
    exact or_congr eq_comm eq_comm
  apply planeCIChart_isField_of_affine
  rw [hI]
  exact embeddedDehomogeneousQuotient_isField emb hd

/-- A nonzero coefficient polynomial remains nonzero on any embedded
independent subfamily. -/
theorem eval₂_embedded_coefficients_ne_zero {ι : Type*} (emb : ι ↪ σ)
    (φ : ℚ →+* FractionRing (MvPolynomial σ ℚ))
    {p : MvPolynomial ι ℚ} (hp : p ≠ 0) :
    eval₂ φ (fun i => algebraMap (MvPolynomial σ ℚ) _ (X (emb i))) p ≠ 0 := by
  let R := MvPolynomial σ ℚ
  let F := FractionRing R
  let a : σ → F := fun i => algebraMap R F (X i)
  change eval₂ φ (a ∘ emb) p ≠ 0
  rw [← MvPolynomial.eval₂_rename]
  have heq : eval₂Hom φ a = algebraMap R F := by
    apply MvPolynomial.ringHom_ext
    · intro c
      rw [eval₂Hom_C]
      exact RingHom.congr_fun (Subsingleton.elim φ ((algebraMap R F).comp C)) c
    · intro i
      exact eval₂_X _ _ _
  change eval₂Hom φ a (rename emb p) ≠ 0
  rw [heq]
  exact (map_ne_zero_iff _ (IsFractionRing.injective R F)).mpr
    (fun h => hp ((rename_eq_zero_iff_of_injective p emb.injective).mp h))

/-- The Artinian coordinate reduction remains a coprime pair after embedding
the coefficients in a larger rational coefficient field. -/
theorem embeddedPlaneCI_binaryRestrictions {d : Fin 2 → ℕ} (emb : CoefficientIndex 3 d ↪ σ)
    (hd : ∀ i, 0 < d i) :
    let f := coefficientForms _ 3 d (embeddedChartCoefficients emb)
    coordinateSection 2 (f 0).val ≠ 0 ∧ coordinateSection 2 (f 1).val ≠ 0 ∧
      IsRelPrime (coordinateSection 2 (f 0).val) (coordinateSection 2 (f 1).val) := by
  let F := FractionRing (MvPolynomial σ ℚ)
  let _ : CharZero F := charZero_of_injective_algebraMap (algebraMap ℚ F).injective
  let f := coefficientForms F 3 d (embeddedChartCoefficients emb)
  let g := fun i => coordinateSectionForms 2 (d i) (f i)
  let T := (∑ i, (d i - 1)) + 1
  have hg : g = coefficientForms F 2 d
      (embeddedChartCoefficients emb ∘ coordinateCoefficientIndex 2 d) := by
    funext i
    exact coordinateSectionForms_coefficientForms (n := 2) (embeddedChartCoefficients emb) i
  obtain ⟨p, hp, hOpen⟩ := genericHilbertFunction_principal_open (n := 2) d T
  have hnonzero := eval₂_embedded_coefficients_ne_zero
    ((coordinateCoefficientIndex 2 d).trans emb) (algebraMap ℚ F) hp
  have hdim : hilbertFunction F 2 (degreeIdeal F 2 d g) T = genericHilbertFunction 2 d T := by
    rw [hg]
    exact hOpen F _ hnonzero
  have hres := genericHilbertFunction_eq_coefficient_of_le (by decide : 0 < 2) le_rfl d T
  rw [predictionCoefficient_zero_above_degree le_rfl d (t := T) (by simp [T])] at hres
  have hz : hilbertFunction F 2 (degreeIdeal F 2 d g) T = 0 := hdim.trans (by exact_mod_cast hres)
  have hI : degreeIdeal F 2 d g = Ideal.span {(g 0).val, (g 1).val} := by
    unfold degreeIdeal
    congr 1
    ext x
    simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff, Fin.exists_fin_two]
    exact or_congr eq_comm eq_comm
  rw [hI] at hz
  exact binaryCI_coprime_of_hilbert_zero (g 0) (g 1) (hd 0) (hd 1) hz

end

end FrobergFourMixed

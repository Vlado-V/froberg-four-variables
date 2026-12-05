module

public import FrobergFour.Mixed.PlaneCoefficientOpen
public import FrobergFour.Mixed.TernaryExponentIndex
public import FrobergFour.Mixed.CurveTranscendentalExtension
public import Mathlib.RingTheory.MvPolynomial.Localization

/-! Splitting the universal rational coefficient field at the variables
of a fixed coordinate restriction. -/

@[expose] public section

noncomputable section

open MvPolynomial

namespace FrobergFour.Mixed

attribute [local instance] MvPolynomial.algebraMvPolynomial

private theorem divide_fractions {L : Type*} [Field L] (x y p q : L) :
    (x / y) / (p / q) = (x * q) / (y * p) := by
  simp only [div_eq_mul_inv, mul_inv_rev, inv_inv, mul_assoc, mul_comm, mul_left_comm]

section FractionFields

variable (K : Type*) [Field K] (ι κ : Type*)

local notation "B" => MvPolynomial κ K
local notation "R" => MvPolynomial ι B
local notation "S" => MvPolynomial ι (FractionRing B)
local notation "E" => FractionRing S

def liftedPolynomialMap : R →+* E := (algebraMap S E).comp (algebraMap R S)

theorem nested_isFractionRing :
    let _ : Algebra R E := (liftedPolynomialMap K ι κ).toAlgebra
    IsFractionRing R E := by
  let _ : Algebra R E := (liftedPolynomialMap K ι κ).toAlgebra
  have hinj : Function.Injective (algebraMap R E) :=
    (IsFractionRing.injective S E).comp (MvPolynomial.map_injective _
      (IsFractionRing.injective B (FractionRing B)))
  have expressFrac (z : E) : ∃ p q : R, z = algebraMap R E p / algebraMap R E q := by
    obtain ⟨x, y, hy, rfl⟩ := IsFractionRing.div_surjective S z
    have express (s : S) : ∃ p q : R, q ≠ 0 ∧
        algebraMap S E s = algebraMap R E p / algebraMap R E q := by
      let T := (nonZeroDivisors B).map (C : B →+* R)
      obtain ⟨⟨p, q⟩, hpq⟩ := IsLocalization.surj T s
      have hq₀ : (q : R) ≠ 0 := by
        rcases q.property with ⟨b, hb, hbc⟩
        rw [← hbc]
        simpa only [map_zero] using (C_injective ι B).ne (mem_nonZeroDivisors_iff_ne_zero.mp hb)
      refine ⟨p, q, hq₀, ?_⟩
      apply (eq_div_iff_mul_eq ((map_ne_zero_iff _ hinj).mpr hq₀)).mpr
      change algebraMap S E s * algebraMap S E (algebraMap R S q) =
        algebraMap S E (algebraMap R S p)
      rw [← map_mul, hpq]
    obtain ⟨p, q, hq, hx⟩ := express x
    obtain ⟨p', q', hq', hy'⟩ := express y
    refine ⟨p * q', q * p', ?_⟩
    rw [hx, hy', map_mul, map_mul, divide_fractions]
  refine ⟨?_, ?_, ?_⟩
  · intro y
    exact (map_ne_zero_iff _ hinj).mpr (mem_nonZeroDivisors_iff_ne_zero.mp y.property) |>.isUnit
  · intro z
    obtain ⟨p, q, heq⟩ := expressFrac z
    obtain rfl | hq := eq_or_ne q 0
    · have hz : z = 0 := by simpa using heq
      exact ⟨(0, 1), by simp [hz]⟩
    · exact ⟨(p, ⟨q, mem_nonZeroDivisors_iff_ne_zero.mpr hq⟩),
        (eq_div_iff_mul_eq ((map_ne_zero_iff _ hinj).mpr hq)).mp heq⟩
  · intro x y hxy
    exact ⟨1, by simpa using hinj hxy⟩

/-- Separate parameter variables from a fixed block, taking the fraction
field of the fixed block first. -/
def fractionRingSplit :
    FractionRing (MvPolynomial (ι ⊕ κ) K) ≃+* E :=
  let _ : Algebra R E := (liftedPolynomialMap K ι κ).toAlgebra
  let _ : IsFractionRing R E := nested_isFractionRing K ι κ
  (IsFractionRing.ringEquivOfRingEquiv (MvPolynomial.sumRingEquiv K ι κ)).trans
    (IsLocalization.algEquiv (nonZeroDivisors R) (FractionRing R) E).toRingEquiv

theorem fractionRingSplit_algebraMap (p : MvPolynomial (ι ⊕ κ) K) :
    fractionRingSplit K ι κ (algebraMap _ _ p) =
      algebraMap S E (map (algebraMap B (FractionRing B)) (MvPolynomial.sumRingEquiv K ι κ p)) := by
  let _ : Algebra R E := (liftedPolynomialMap K ι κ).toAlgebra
  let _ : IsFractionRing R E := nested_isFractionRing K ι κ
  change (IsLocalization.algEquiv (nonZeroDivisors R) (FractionRing R) E)
    ((IsFractionRing.ringEquivOfRingEquiv (MvPolynomial.sumRingEquiv K ι κ) :
      FractionRing (MvPolynomial (ι ⊕ κ) K) ≃+* FractionRing R) (algebraMap _ _ p)) = _
  rw [IsFractionRing.ringEquivOfRingEquiv_algebraMap, AlgEquiv.commutes]
  rfl

@[simp]
theorem fractionRingSplit_inl (i : ι) :
    fractionRingSplit K ι κ (algebraMap (MvPolynomial (ι ⊕ κ) K) _ (X (Sum.inl i))) = algebraMap S E (X i) := by
  rw [fractionRingSplit_algebraMap, MvPolynomial.sumRingEquiv_X_inl, map_X]

@[simp]
theorem fractionRingSplit_inr (j : κ) :
    fractionRingSplit K ι κ (algebraMap (MvPolynomial (ι ⊕ κ) K) _ (X (Sum.inr j))) =
      algebraMap S E (C (algebraMap B (FractionRing B) (X j))) := by
  rw [fractionRingSplit_algebraMap, MvPolynomial.sumRingEquiv_X_inr, map_C]

end FractionFields


section CoefficientEmbedding

variable {κ ω : Type*} (K : Type*) [Field K] (e : κ ↪ ω)

abbrev CoefficientComplement := {i : ω // i ∉ Set.range e}

/-- Enumerate independently the fixed equation coefficients and all other
variables of the ambient tuple. -/
def coefficientEmbeddingSplit : CoefficientComplement e ⊕ κ ≃ ω := by
  classical
  exact ((Equiv.sumCongr (Equiv.refl _) (Equiv.ofInjective e e.injective)).trans
    (Equiv.sumComm _ _)).trans (Equiv.Set.sumCompl (Set.range e))

@[simp]
theorem coefficientEmbeddingSplit_inl (i : CoefficientComplement e) :
    coefficientEmbeddingSplit e (.inl i) = i.val := rfl

@[simp]
theorem coefficientEmbeddingSplit_inr (j : κ) :
    coefficientEmbeddingSplit e (.inr j) = e j := rfl

/-- View the full universal field as a rational extension of the field cut
out by any chosen independent block of coefficient variables. -/
def fractionRingSplitEmbedding :
    FractionRing (MvPolynomial ω K) ≃+*
      FractionRing (MvPolynomial (CoefficientComplement e) (FractionRing (MvPolynomial κ K))) :=
  (IsFractionRing.ringEquivOfRingEquiv
    (MvPolynomial.renameEquiv K (coefficientEmbeddingSplit e).symm).toRingEquiv).trans
    (fractionRingSplit K (CoefficientComplement e) κ)

theorem fractionRingSplitEmbedding_fixed (j : κ) :
    fractionRingSplitEmbedding K e (algebraMap (MvPolynomial ω K) _ (X (e j))) =
      algebraMap (MvPolynomial (CoefficientComplement e) (FractionRing (MvPolynomial κ K))) _
        (C (algebraMap (MvPolynomial κ K) _ (X j))) := by
  unfold fractionRingSplitEmbedding
  rw [RingEquiv.trans_apply, IsFractionRing.ringEquivOfRingEquiv_algebraMap]
  change fractionRingSplit K _ κ (algebraMap _ _ (rename (coefficientEmbeddingSplit e).symm (X (e j)))) = _
  simp only [MvPolynomial.rename_X, ← coefficientEmbeddingSplit_inr e j,
    Equiv.symm_apply_apply, fractionRingSplit_inr]

theorem fractionRingSplitEmbedding_free (i : CoefficientComplement e) :
    fractionRingSplitEmbedding K e (algebraMap (MvPolynomial ω K) _ (X i.val)) =
      algebraMap (MvPolynomial (CoefficientComplement e) (FractionRing (MvPolynomial κ K))) _ (X i) := by
  unfold fractionRingSplitEmbedding
  rw [RingEquiv.trans_apply, IsFractionRing.ringEquivOfRingEquiv_algebraMap]
  change fractionRingSplit K _ κ (algebraMap _ _ (rename (coefficientEmbeddingSplit e).symm (X i.val))) = _
  simp only [MvPolynomial.rename_X, ← coefficientEmbeddingSplit_inl e i,
    Equiv.symm_apply_apply, fractionRingSplit_inl]

end CoefficientEmbedding


section TransferAlgebra

variable {B F E : Type*} [CommRing B] [CommRing F] [CommRing E] [Algebra B E]
  (e : F ≃+* E)

@[instance_reducible]
def algebraOfCoeffEquiv : Algebra B F :=
  (e.symm.toRingHom.comp (algebraMap B E)).toAlgebra

theorem coeffEquiv_comp_algebraMap_eq :
    let _ := algebraOfCoeffEquiv (B := B) e
    e.toRingHom.comp (algebraMap B F) = algebraMap B E := by
  let _ := algebraOfCoeffEquiv (B := B) e
  ext b
  change e (e.symm (algebraMap B E b)) = algebraMap B E b
  exact e.apply_symm_apply _

theorem algebraicIndependent_transferCoefficient {ι : Type*} (x : ι → F)
    (hx : AlgebraicIndependent B (e ∘ x)) :
    let _ := algebraOfCoeffEquiv (B := B) e
    AlgebraicIndependent B x := by
  let _ := algebraOfCoeffEquiv (B := B) e
  let E' : F ≃ₐ[B] E := { e with
    commutes' := fun b => RingHom.congr_fun (coeffEquiv_comp_algebraMap_eq (B := B) e) b }
  exact (E'.toAlgHom.algebraicIndependent_iff E'.injective).mp hx

end TransferAlgebra

section FixedPlaneEquation

open FrobergFourMixed

variable {r : ℕ} (D : Fin r → ℕ) (i : Fin r) (hi : 0 < D i)

/-- The coefficient block of the coordinate section of the chosen equation. -/
def fixedPlaneCoefficientEmbedding :
    TernaryCoefficientIndex (D i) ↪ CoefficientIndex 4 D :=
  (ternaryCoefficientEquivSym (D i) hi).toEmbedding.trans
    ((coordinateMonomialIndex 3 (D i)).trans
      ⟨fun m => ⟨i, m⟩, fun _ _ h => eq_of_heq (Sigma.mk.inj_iff.mp h).2⟩)

abbrev FixedPlaneParameters := CoefficientComplement (fixedPlaneCoefficientEmbedding D i hi)

def fixedPlaneCoefficientEquiv :
    GenericField 4 D ≃+*
      GenericCurveParameterField ℚ (σ := TernaryRemainderIndex (D i)) (FixedPlaneParameters D i hi) :=
  fractionRingSplitEmbedding ℚ (fixedPlaneCoefficientEmbedding D i hi)

/-- In the split field the actual fixed equation restricts to the generic
curve equation over its own independent coefficient field. -/
theorem fixedPlaneCoefficientEquiv_equation :
    let F := GenericField 4 D
    let fixed := coefficientForms F 4 D (genericCoefficients 4 D) i
    MvPolynomial.map (fixedPlaneCoefficientEquiv D i hi).toRingHom
      (coordinateSectionForms 3 (D i) fixed).val =
      (parameterExtendedCurveForm ℚ (D i) id (FixedPlaneParameters D i hi)).val := by
  classical
  dsimp only
  rw [coordinateSectionForms_coefficientForms, coefficientForms_val_sum]
  simp only [map_sum, map_monomial, Function.comp_apply]
  change (∑ m : Sym (Fin 3) (D i), monomial (monomialExponent 3 (D i) m)
    (fixedPlaneCoefficientEquiv D i hi
      (genericCoefficients 4 D (coordinateCoefficientIndex 3 D ⟨i, m⟩)))) =
      (parameterExtendedCurveForm ℚ (D i) id (FixedPlaneParameters D i hi)).val
  rw [← (Fintype.sum_equiv (ternaryCoefficientEquivSym (D i) hi)
    (fun b => monomial (monomialExponent 3 (D i) (ternaryCoefficientEquivSym (D i) hi b))
      (fixedPlaneCoefficientEquiv D i hi (genericCoefficients 4 D
        (coordinateCoefficientIndex 3 D ⟨i, ternaryCoefficientEquivSym (D i) hi b⟩))))
    _ (fun _ => rfl))]
  simp only [parameterExtendedCurveForm, homogeneousCoefficientMap_val, genericCurveForm,
    genericCurveEquation, genericCurvePolynomial_eq_sum, map_sum, map_mul, map_C, map_X,
    map_prod, map_pow, Option.map_id_fun]
  apply Finset.sum_congr rfl
  intro b _
  have hcoeff := fractionRingSplitEmbedding_fixed ℚ (fixedPlaneCoefficientEmbedding D i hi) b
  change fixedPlaneCoefficientEquiv D i hi (genericCoefficients 4 D
    (coordinateCoefficientIndex 3 D ⟨i, ternaryCoefficientEquivSym (D i) hi b⟩)) = _ at hcoeff
  rw [hcoeff, monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  congr 1
  apply Finset.prod_congr rfl
  intro j _
  congr 1
  rw [← ternaryCoefficientEquivSym_exponents hi b]
  rfl


/-- Any subtuple of restricted forms omitting the fixed equation still has
independent monomial coefficients over the fixed curve field. -/
theorem fixedPlaneCoefficientEquiv_planeSublist_independent {q : ℕ}
    (d : Fin q → ℕ) (j : Fin q ↪ Fin r) (hj : ∀ k, D (j k) = d k)
    (hdisj : ∀ k, j k ≠ i) :
    AlgebraicIndependent (GenericCurveField ℚ (TernaryRemainderIndex (D i)))
      (fixedPlaneCoefficientEquiv D i hi ∘ genericCoefficients 4 D ∘
        planeSublistCoefficientIndex 3 D d j hj) := by
  let H := GenericCurveField ℚ (TernaryRemainderIndex (D i))
  let τ := FixedPlaneParameters D i hi
  let R := MvPolynomial τ H
  let E := FractionRing R
  let idx := planeSublistCoefficientIndex 3 D d j hj
  let embed : CoefficientIndex 3 d ↪ τ :=
    ⟨fun u => ⟨idx u, by
      rintro ⟨b, hb⟩
      have hfst : i = j u.1 := congrArg Sigma.fst hb
      exact hdisj u.1 hfst.symm⟩,
      fun u v huv => idx.injective (congrArg Subtype.val huv)⟩
  have hX : AlgebraicIndependent H (algebraMap R E ∘ X) :=
    (MvPolynomial.algebraicIndependent_X τ H).map'
      (f := IsScalarTower.toAlgHom H R E) (IsFractionRing.injective R E)
  have hfun : fixedPlaneCoefficientEquiv D i hi ∘ genericCoefficients 4 D ∘ idx =
      (algebraMap R E ∘ X) ∘ embed := by
    funext u
    exact fractionRingSplitEmbedding_free ℚ (fixedPlaneCoefficientEmbedding D i hi) (embed u)
  change AlgebraicIndependent H (fixedPlaneCoefficientEquiv D i hi ∘ genericCoefficients 4 D ∘ idx)
  rw [hfun]
  exact hX.comp embed embed.injective

abbrev FixedPlaneField := GenericCurveField ℚ (TernaryRemainderIndex (D i))

abbrev FixedPlaneParameterRing := MvPolynomial (FixedPlaneParameters D i hi) (FixedPlaneField D i)

/-- Regard the existing universal coefficient field as an extension of the
fixed curve field, without changing the field of the deformation. -/
@[instance_reducible]
def fixedPlaneAlgebra : Algebra (FixedPlaneField D i) (GenericField 4 D) :=
  algebraOfCoeffEquiv (fixedPlaneCoefficientEquiv D i hi)

/-- The same field is a fraction ring of the polynomial ring of the free
parameters over the fixed curve field. -/
@[instance_reducible]
def fixedPlaneParameterAlgebra : Algebra (FixedPlaneParameterRing D i hi) (GenericField 4 D) :=
  ((fixedPlaneCoefficientEquiv D i hi).symm.toRingHom.comp (algebraMap _ _)).toAlgebra

theorem fixedPlaneParameter_isFractionRing :
    let _ := fixedPlaneParameterAlgebra D i hi
    IsFractionRing (FixedPlaneParameterRing D i hi) (GenericField 4 D) := by
  let _ := fixedPlaneParameterAlgebra D i hi
  let e : FractionRing (FixedPlaneParameterRing D i hi) ≃ₐ[FixedPlaneParameterRing D i hi]
      GenericField 4 D := { (fixedPlaneCoefficientEquiv D i hi).symm with commutes' := fun _ => rfl }
  exact IsLocalization.isLocalization_of_algEquiv _ e

theorem fixedPlaneParameter_isScalarTower :
    let _ := fixedPlaneAlgebra D i hi
    let _ := fixedPlaneParameterAlgebra D i hi
    IsScalarTower (FixedPlaneField D i) (FixedPlaneParameterRing D i hi) (GenericField 4 D) := by
  let _ := fixedPlaneAlgebra D i hi
  let _ := fixedPlaneParameterAlgebra D i hi
  apply IsScalarTower.of_algebraMap_eq'
  ext h
  change (fixedPlaneCoefficientEquiv D i hi).symm (algebraMap (FixedPlaneField D i)
    (FractionRing (FixedPlaneParameterRing D i hi)) h) = (fixedPlaneCoefficientEquiv D i hi).symm
      (algebraMap (FixedPlaneParameterRing D i hi) _ (algebraMap (FixedPlaneField D i) _ h))
  rw [IsScalarTower.algebraMap_apply (FixedPlaneField D i) (FixedPlaneParameterRing D i hi)]

/-- The actual restricted equation is the scalar extension of the base curve
equation in the original coefficient field of the universal lowered tuple. -/
theorem coordinateSection_eq_fixedPlaneBaseChange :
    let _ := fixedPlaneAlgebra D i hi
    coordinateSectionForms 3 (D i) (coefficientForms (GenericField 4 D) 4 D
      (genericCoefficients 4 D) i) =
      homogeneousCoefficientMap (GenericField 4 D) 3 (D i) (genericCurveForm ℚ (D i) id) := by
  let _ := fixedPlaneAlgebra D i hi
  apply Subtype.ext
  apply MvPolynomial.map_injective (fixedPlaneCoefficientEquiv D i hi).toRingHom
    (fixedPlaneCoefficientEquiv D i hi).injective
  rw [fixedPlaneCoefficientEquiv_equation]
  simp only [parameterExtendedCurveForm, homogeneousCoefficientMap_val, MvPolynomial.map_map]
  have he : (fixedPlaneCoefficientEquiv D i hi).toRingHom.comp
      (algebraMap (FixedPlaneField D i) (GenericField 4 D)) =
        algebraMap (FixedPlaneField D i) (FractionRing (FixedPlaneParameterRing D i hi)) :=
    coeffEquiv_comp_algebraMap_eq (fixedPlaneCoefficientEquiv D i hi)
  rw [he]

theorem fixedPlane_planeSublist_independent {q : ℕ}
    (d : Fin q → ℕ) (j : Fin q ↪ Fin r) (hj : ∀ k, D (j k) = d k)
    (hdisj : ∀ k, j k ≠ i) :
    let _ := fixedPlaneAlgebra D i hi
    AlgebraicIndependent (FixedPlaneField D i)
      (genericCoefficients 4 D ∘ planeSublistCoefficientIndex 3 D d j hj) := by
  exact algebraicIndependent_transferCoefficient (fixedPlaneCoefficientEquiv D i hi)
    (genericCoefficients 4 D ∘ planeSublistCoefficientIndex 3 D d j hj)
    (fixedPlaneCoefficientEquiv_planeSublist_independent D i hi d j hj hdisj)

end FixedPlaneEquation

end FrobergFour.Mixed

module

public import FrobergFour.Mixed.GenericLefschetz
public import FrobergFour.Mixed.Reflection

/-! The fixed sum of the variables has the Lefschetz ranks on a principal
open of mixed-degree complete intersections. -/

@[expose] public section

noncomputable section

namespace FrobergFourMixed

open MvPolynomial Module

universe u

variable {n r k : ℕ} {d : Fin r → ℕ}

/-- Assign the retained and appended coordinates of a mixed coefficient tuple. -/
def extendCoefficients {R : Type*} (a : CoefficientIndex n d → R) (b : Sym (Fin n) k → R)
    (im : CoefficientIndex n (appendDegrees d k)) : R :=
  (Fin.lastCases (motive := fun i => Sym (Fin n) (appendDegrees d k i) → R)
    (fun m => b (castMonomial (appendDegrees_last d k) m))
    (fun i m => a ⟨i, castMonomial (appendDegrees_castSucc d k i) m⟩) im.1) im.2

@[simp]
theorem extendCoefficients_prefix {R : Type*} (a : CoefficientIndex n d → R)
    (b : Sym (Fin n) k → R) (im : CoefficientIndex n d) :
    extendCoefficients a b (appendCoefficientIndex n d k im) = a im := by
  obtain ⟨i,m⟩ := im
  change extendCoefficients a b
    ⟨i.castSucc, castMonomial (appendDegrees_castSucc d k i).symm m⟩ = _
  simp [extendCoefficients, castMonomial, Equiv.cast_apply]

theorem extendCoefficients_comp {R S : Type*} (φ : R → S)
    (a : CoefficientIndex n d → R) (b : Sym (Fin n) k → R) :
    φ ∘ extendCoefficients a b = extendCoefficients (φ ∘ a) (φ ∘ b) := by
  funext im
  obtain ⟨i,m⟩ := im
  induction i using Fin.lastCases with
  | last => simp [extendCoefficients]
  | cast i => simp [extendCoefficients]

theorem coefficientForms_extendCoefficients {K : Type*} [Field K]
    (a : CoefficientIndex n d → K) (b : Sym (Fin n) k → K) :
    coefficientForms K n (appendDegrees d k) (extendCoefficients a b) =
      appendForms (coefficientForms K n d a) ((formsBasis K n k).equivFun.symm b) := by
  funext i
  induction i using Fin.lastCases with
  | last =>
    apply Subtype.ext
    rw [appendForms_val_last]
    unfold coefficientForms
    simp only [extendCoefficients, Fin.lastCases_last]
    generalize appendDegrees_last d k = he
    have H (s t : ℕ) (h : s = t) (b : Sym (Fin n) t → K) :
        ((formsBasis K n s).equivFun.symm (b ∘ castMonomial h)).val =
          ((formsBasis K n t).equivFun.symm b).val := by subst t; rfl
    exact H _ _ _ b
  | cast i =>
    apply Subtype.ext
    rw [appendForms_val_castSucc, ← coefficientForms_append_val_castSucc]
    have he : extendCoefficients a b ∘ appendCoefficientIndex n d k = a := by
      funext im
      exact extendCoefficients_prefix a b im
    rw [he]

/-- Substitute constants for the final form in a universal coefficient matrix. -/
def fixAppendedForm (b : Sym (Fin n) k → ℚ) :
    MvPolynomial (CoefficientIndex n (appendDegrees d k)) ℚ →+*
      MvPolynomial (CoefficientIndex n d) ℚ :=
  eval₂Hom C (extendCoefficients X (C ∘ b))

theorem eval₂_fixAppendedForm {K : Type*} [Field K]
    (φ : ℚ →+* K) (a : CoefficientIndex n d → K) (b : Sym (Fin n) k → ℚ)
    (P : MvPolynomial (CoefficientIndex n (appendDegrees d k)) ℚ) :
    eval₂ φ a (fixAppendedForm (d := d) b P) = eval₂ φ (extendCoefficients a (φ ∘ b)) P := by
  let ψ := eval₂Hom φ a
  change ψ (eval₂Hom C (extendCoefficients X (C ∘ b)) P) = _
  rw [map_eval₂Hom]
  have hC : ψ.comp C = φ := by ext q; exact eval₂_C _ _ _
  have hX : ψ ∘ X = a := by funext i; exact eval₂_X _ _ _
  have hCb : ψ ∘ (C ∘ b) = φ ∘ b := by funext i; exact eval₂_C _ _ _
  change eval₂ (ψ.comp C) (ψ ∘ extendCoefficients X (C ∘ b)) P = _
  rw [extendCoefficients_comp, hC, hX, hCb]

private theorem fixedAppend_matrix_eval {L m q : Type*} [Field L]
    (φ : ℚ →+* L) (a : CoefficientIndex n d → L) (b : Sym (Fin n) k → ℚ)
    (U : Matrix m q (MvPolynomial (CoefficientIndex n (appendDegrees d k)) ℚ)) :
    (U.map (fixAppendedForm b)).map (eval₂ φ a) =
      U.map (eval₂ φ (extendCoefficients a (φ ∘ b))) := by
  ext i j
  exact eval₂_fixAppendedForm φ a b (U i j)

/-- A fixed appended form has maximal multiplication rank over the prefix
coefficient field, and a principal open specializes to at least the
rank of a chosen witness prefix. -/
theorem fixedAppend_hilbert_principal_open
    (b : Sym (Fin n) k → ℚ) (a₀ : CoefficientIndex n d → ℚ) (t : ℕ) :
    ∃ D : MvPolynomial (CoefficientIndex n d) ℚ, D ≠ 0 ∧
      ∀ (K : Type u) [Field K] [CharZero K] (a : CoefficientIndex n d → K),
        eval₂ (algebraMap ℚ K) a D ≠ 0 →
        hilbertFunction K n (degreeIdeal K n (appendDegrees d k)
          (coefficientForms K n (appendDegrees d k)
            (extendCoefficients a ((algebraMap ℚ K) ∘ b)))) t ≤
        hilbertFunction ℚ n (degreeIdeal ℚ n (appendDegrees d k)
          (coefficientForms ℚ n (appendDegrees d k) (extendCoefficients a₀ b))) t := by
  classical
  let U := universalMultiplicationMatrix ℚ n (appendDegrees d k) t
  let M := U.map (fixAppendedForm (d := d) b)
  obtain ⟨D, hD, hOpen⟩ := matrix_rank_principal_open (F := GenericField n d) M
  have hw := specialization_rank_le_fraction_rank (F := GenericField n d) M (RingHom.id ℚ) a₀
  simp only [M, fixedAppend_matrix_eval] at hw
  change (U.map (eval₂ (RingHom.id ℚ) (extendCoefficients a₀ b))).rank ≤ _ at hw
  refine ⟨D, hD, ?_⟩
  intro K _ _ a ha
  have hRank := hOpen (algebraMap ℚ K) a ha
  simp only [M, fixedAppend_matrix_eval] at hRank
  have hK := hilbertFunction_add_universalRank (algebraMap ℚ K) t
    (extendCoefficients a ((algebraMap ℚ K) ∘ b))
  have hQ := hilbertFunction_add_universalRank (RingHom.id ℚ) t (extendCoefficients a₀ b)
  change _ + (U.map (eval₂ (algebraMap ℚ K) (extendCoefficients a ((algebraMap ℚ K) ∘ b)))).rank = _ at hK
  change _ + (U.map (eval₂ (RingHom.id ℚ) (extendCoefficients a₀ b))).rank = _ at hQ
  omega

theorem rank_adjoin_eq_quotientMultiplication {K : Type*} [Field K]
    (f : (i : Fin r) → Forms K n (d i)) (g : Forms K n k) (s : ℕ) :
    finrank K ((formToRingQuotient K n (degreeIdeal K n d f) (s + k)).comp
      (multiplyForm (t := s + k) g)).range =
    finrank K (multiplyQuotientPiece (degreeIdeal K n d f) g s).range := by
  let I := degreeIdeal K n d f
  have heq : Multipliers K n k (s+k) = Forms K n s := by simp [Multipliers]
  let e := LinearEquiv.ofEq _ _ heq
  let F := (formToRingQuotient K n I (s+k)).comp (multiplyForm (t := s+k) g)
  let G := (QuotientPiece I (s+k)).subtype.comp (multiplyQuotientPiece I g s)
  have hmap : F = (G.comp (toQuotientPiece I s)).comp e.toLinearMap := by
    apply LinearMap.ext
    intro a
    change Ideal.Quotient.mk I (g.val * a.val) =
      Ideal.Quotient.mk I g.val * Ideal.Quotient.mk I (e a).val
    rw [← map_mul]
    rfl
  change finrank K F.range = _
  rw [hmap, LinearMap.range_comp_of_range_eq_top _ (LinearEquiv.range e)]
  rw [toQuotientPiece, LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_rangeRestrict _)]
  dsimp only [G]
  rw [LinearMap.range_comp, Submodule.finrank_map_subtype_eq]

private theorem formsBasis_fixedPower {K : Type*} [Field K] (φ : ℚ →+* K) :
    (formsBasis K n k).equivFun.symm
      (φ ∘ (formsBasis ℚ n k).equivFun (MonomialCI.linearSumPowerForm ℚ k)) =
      MonomialCI.linearSumPowerForm K k := by
  apply (formsBasis K n k).equivFun.injective
  rw [LinearEquiv.apply_symm_apply]
  funext i
  simp only [Function.comp_apply, formsBasis_equivFun_coeff]
  change φ ((MonomialCI.linearSum ℚ n ^ k).coeff (monomialExponent n k i)) =
    (MonomialCI.linearSum K n ^ k).coeff (monomialExponent n k i)
  rw [← MvPolynomial.coeff_map, map_pow]
  simp only [MonomialCI.linearSum, map_sum, MvPolynomial.map_X]

/-- For any pair of degrees, the fixed sum of the variables realizes the
strong Lefschetz rank on a rational principal open of the complete intersections. -/
theorem exists_fixedLefschetzRankOpen (hn : 0 < n) (d : Fin n → ℕ)
    (hd : ∀ i, 0 < d i) (s k : ℕ) :
    ∃ D : MvPolynomial (CoefficientIndex n d) ℚ, D ≠ 0 ∧
      ∀ (K : Type u) [Field K] [CharZero K] (a : CoefficientIndex n d → K),
        eval₂ (algebraMap ℚ K) a D ≠ 0 →
        let I := degreeIdeal K n d (coefficientForms K n d a)
        finrank K (multiplyQuotientPiece I (MonomialCI.linearSumPowerForm K k) s).range =
          min (hilbertFunction K n I s) (hilbertFunction K n I (s+k)) := by
  let q := MonomialCI.coordinatePowerTuple ℚ (Function.Embedding.refl _) d
  let a₀ : CoefficientIndex n d → ℚ := fun im =>
    (formsBasis ℚ n (d im.1)).equivFun (q im.1) im.2
  have hq : coefficientForms ℚ n d a₀ = q := by
    funext i
    exact (formsBasis ℚ n (d i)).equivFun.symm_apply_apply (q i)
  let b := (formsBasis ℚ n k).equivFun (MonomialCI.linearSumPowerForm ℚ k)
  obtain ⟨D₁, hD₁, hFix⟩ := fixedAppend_hilbert_principal_open.{u} b a₀ (s+k)
  obtain ⟨D₂, hD₂, hCI⟩ := rationalGenericHilbertAll_completeIntersection.{u} hn d
  refine ⟨D₁ * D₂, mul_ne_zero hD₁ hD₂, ?_⟩
  intro K _ _ a ha
  rw [eval₂_mul, mul_ne_zero_iff] at ha
  let f := coefficientForms K n d a
  let g : Forms K n k := MonomialCI.linearSumPowerForm K k
  let I := degreeIdeal K n d f
  let L := multiplyQuotientPiece I g s
  have h₁ := hFix K a ha.1
  rw [coefficientForms_extendCoefficients, coefficientForms_extendCoefficients,
    degreeIdeal_appendForms, degreeIdeal_appendForms, hq, formsBasis_fixedPower,
    MonomialCI.degreeIdeal_coordinatePowerTuple_refl] at h₁
  have hb : (formsBasis ℚ n k).equivFun.symm b =
      MonomialCI.linearSumPowerForm ℚ k :=
    (formsBasis ℚ n k).equivFun.symm_apply_apply _
  rw [hb] at h₁
  change hilbertFunction K n (Ideal.span {g.val} ⊔ I) (s+k) ≤
    hilbertFunction ℚ n (Ideal.span {MonomialCI.linearSum ℚ n ^ k} ⊔ MonomialCI.ideal ℚ d) (s+k) at h₁
  rw [MonomialCI.hilbertFunction_adjoin_linearSumPower ℚ d hd,
    ite_eq_left (by omega : k ≤ s+k), Nat.add_sub_cancel] at h₁
  have hCI' (t : ℕ) : hilbertFunction K n I t =
      hilbertFunction ℚ n (MonomialCI.ideal ℚ d) t :=
    ((hCI K).2 a ha.2 t).trans (MonomialCI.hilbertFunction_eq_predictedHilbertFunction ℚ hn d t).symm
  have hdrop := hilbertFunction_adjoin_add_rank f g (s+k)
  rw [rank_adjoin_eq_quotientMultiplication f g s] at hdrop
  change hilbertFunction K n (Ideal.span {g.val} ⊔ I) (s+k) + finrank K L.range =
    hilbertFunction K n I (s+k) at hdrop
  change finrank K L.range = min (hilbertFunction K n I s) (hilbertFunction K n I (s+k))
  apply le_antisymm
  · exact le_min L.finrank_range_le (Submodule.finrank_le L.range)
  · rw [← hCI' s, ← hCI' (s+k)] at h₁
    omega

/-- One rational open makes the fixed linear form strong Lefschetz in
all degrees. Only powers mapping into the finite socle range need a minor. -/
theorem exists_fixedStrongLefschetzOpen (hn : 0 < n) (d : Fin n → ℕ)
    (hd : ∀ i, 0 < d i) :
    ∃ D : MvPolynomial (CoefficientIndex n d) ℚ, D ≠ 0 ∧
      ∀ (K : Type u) [Field K] [CharZero K] (a : CoefficientIndex n d → K),
        eval₂ (algebraMap ℚ K) a D ≠ 0 →
        let I := degreeIdeal K n d (coefficientForms K n d a)
        ∀ s k : ℕ,
          finrank K (multiplyQuotientPiece I (MonomialCI.linearSumPowerForm K k) s).range =
            min (hilbertFunction K n I s) (hilbertFunction K n I (s+k)) := by
  classical
  let σ := MonomialCI.topDegree d
  let B := Fin (σ+1) × Fin (σ+1)
  choose D hD hRank using fun b : B =>
    exists_fixedLefschetzRankOpen.{u} hn d hd b.1.val b.2.val
  obtain ⟨E, hE, hHilb⟩ := rationalGenericHilbertAll_completeIntersection.{u} hn d
  let P := ∏ b : B, D b
  have hP : P ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun b _ => hD b)
  refine ⟨E * P, mul_ne_zero hE hP, ?_⟩
  intro K _ _ a ha
  rw [eval₂_mul, mul_ne_zero_iff] at ha
  intro I s k
  by_cases h : s + k ≤ σ
  · let b : B := (⟨s, by omega⟩, ⟨k, by omega⟩)
    have hp := ha.2
    change eval₂ (algebraMap ℚ K) a (∏ b : B, D b) ≠ 0 at hp
    rw [eval₂_prod] at hp
    have hb := Finset.prod_ne_zero_iff.mp hp b (Finset.mem_univ b)
    exact hRank b K a hb
  · have hpred : predictedHilbertFunction n d (s+k) = 0 := by
      apply positiveTruncation_zero_of_nonpositive (s := s+k) le_rfl
      have hb : (∑ i, (d i - 1)) + (n - n) < s+k := by
        simpa [σ, MonomialCI.topDegree] using (lt_of_not_ge h : σ < s+k)
      rw [predictionCoefficient_zero_above_degree le_rfl d hb]
    have hz : hilbertFunction K n I (s+k) = 0 := ((hHilb K).2 a ha.1 _).trans hpred
    rw [hz, Nat.min_zero]
    apply Nat.eq_zero_of_le_zero
    exact (Submodule.finrank_le _).trans_eq hz

end FrobergFourMixed

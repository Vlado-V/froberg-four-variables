module

public import FrobergFour.Mixed.GenericCoordinateSection
public import FrobergFour.Mixed.GenericLefschetzPower
public import FrobergFour.Mixed.LinearSections

/-! Regular ambient tuples in every dimension, obtained from simultaneous
Hilbert functions of their ordered prefixes. -/

@[expose] public section

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace FrobergFourMixed

open MvPolynomial Module

universe u

variable {K : Type*} [Field K] {n r : ℕ} {d : Fin r → ℕ}

/-- Adjoining the coordinate equation and restricting the tuple have the
same Hilbert function, in every degree. -/
theorem hilbertFunction_adjoin_coordinate (f : (i : Fin r) → Forms K (n+1) (d i)) (t : ℕ) :
    hilbertFunction K (n+1) (Ideal.span {X 0} ⊔ degreeIdeal K (n+1) d f) t =
      hilbertFunction K n (degreeIdeal K n d (fun i => coordinateSectionForms n (d i) (f i))) t := by
  let J := degreeIdeal K n d (fun i => coordinateSectionForms n (d i) (f i))
  let I := Ideal.span {X 0} ⊔ degreeIdeal K (n+1) d f
  let Q := formToRingQuotient K n J t
  let F := Q.comp (coordinateSectionForms n t)
  let G := formToRingQuotient K (n+1) I t
  have hker : F.ker = G.ker := by
    ext p
    rw [LinearMap.mem_ker, LinearMap.mem_ker]
    change Ideal.Quotient.mk J (coordinateSection n p.val) = 0 ↔
      Ideal.Quotient.mk I p.val = 0
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.Quotient.eq_zero_iff_mem]
    change p.val ∈ J.comap (coordinateSection n).toRingHom ↔ p.val ∈ I
    rw [coordinateSection_preimage_degreeIdeal]
  have hRange : F.range = Q.range := by
    dsimp only [F]
    rw [LinearMap.range_comp_of_range_eq_top _
      (LinearMap.range_eq_top.mpr (coordinateSectionForms_surjective n t))]
  have hF := F.finrank_range_add_finrank_ker
  have hG := G.finrank_range_add_finrank_ker
  rw [hRange, hker] at hF
  change finrank K G.range = finrank K Q.range
  omega

theorem predictionSeries_mul_one_sub_X (n : ℕ) (d : Fin r → ℕ) :
    predictionSeries (n+1) d * (1 - PowerSeries.X) = predictionSeries n d := by
  have h : (PowerSeries.invOneSubPow ℤ (n+1)).val * (1 - PowerSeries.X) =
      (PowerSeries.invOneSubPow ℤ n).val := by
    rw [mul_comm]
    simpa only [pow_one] using
      PowerSeries.one_sub_pow_mul_invOneSubPow_val_add_eq_invOneSubPow_val ℤ (d := n) 1
  simp only [predictionSeries, mul_assoc, h]

theorem predictionCoefficient_succ_variables (n : ℕ) (d : Fin r → ℕ) (t : ℕ) :
    predictionCoefficient (n+1) d t = predictionCoefficient n d t +
      if 1 ≤ t then predictionCoefficient (n+1) d (t-1) else 0 := by
  have h := congrArg (PowerSeries.coeff t) (predictionSeries_mul_one_sub_X n d)
  rw [mul_sub, mul_one, map_sub, ← pow_one PowerSeries.X, PowerSeries.coeff_mul_X_pow'] at h
  change predictionCoefficient (n+1) d t -
    (if 1 ≤ t then predictionCoefficient (n+1) d (t-1) else 0) = predictionCoefficient n d t at h
  omega

/-- A rational principal open with the signed Hilbert coefficients. -/
def RationalSignedHilbertOpen (n : ℕ) (d : Fin r → ℕ) : Prop :=
  ∃ D : MvPolynomial (CoefficientIndex n d) ℚ, D ≠ 0 ∧
    ∀ (L : Type u) [Field L] [CharZero L] (a : CoefficientIndex n d → L),
      eval₂ (algebraMap ℚ L) a D ≠ 0 →
      ∀ t : ℕ, (hilbertFunction L n (degreeIdeal L n d (coefficientForms L n d a)) t : ℤ) =
        predictionCoefficient n d t

private theorem rationalSignedHilbertOpen_equal (hr : 0 < r) (d : Fin r → ℕ) :
    RationalSignedHilbertOpen.{u} r d := by
  obtain ⟨D,hD,hG⟩ := rationalGenericHilbertAll_completeIntersection.{u} hr d
  refine ⟨D, hD, ?_⟩
  intro L _ _ a ha t
  rw [(hG L).2 a ha t, ← MonomialCI.hilbertFunction_eq_predictedHilbertFunction L hr d t]
  exact MonomialCI.hilbertFunction_eq_predictionCoefficient L hr d t

/-- A single open carries the complete-intersection Hilbert series even
when the quotient has positive dimension. Restriction to a fixed
coordinate hyperplane provides dimension upper bounds in all degrees. -/
theorem rationalSignedHilbertOpen_le (hr : 0 < r) (h : r ≤ n) (d : Fin r → ℕ) :
    RationalSignedHilbertOpen.{u} n d := by
  induction n, h using Nat.le_induction with
  | base => exact rationalSignedHilbertOpen_equal hr d
  | succ n hle ih =>
    obtain ⟨D,hD,hG⟩ := ih
    let e := coordinateCoefficientIndex n d
    let E := rename e D
    have hE : E ≠ 0 := (rename_eq_zero_iff_of_injective D e.injective).not.mpr hD
    refine ⟨E, hE, ?_⟩
    intro L _ _ a ha
    have ha' : eval₂ (algebraMap ℚ L) (a ∘ e) D ≠ 0 := by
      change eval₂ (algebraMap ℚ L) a (rename e D) ≠ 0 at ha
      rwa [eval₂_rename] at ha
    let f := coefficientForms L (n+1) d a
    let I := degreeIdeal L (n+1) d f
    let Z : Forms L (n+1) 1 := ⟨X 0, isHomogeneous_X L 0⟩
    have hres : (fun i => coordinateSectionForms n (d i) (f i)) =
        coefficientForms L n d (a ∘ e) := by
      funext i
      exact coordinateSectionForms_coefficientForms a i
    have hA (t : ℕ) : (hilbertFunction L (n+1) (Ideal.span {Z.val} ⊔ I) t : ℤ) =
        predictionCoefficient n d t := by
      change (hilbertFunction L (n+1) (Ideal.span {X 0} ⊔ degreeIdeal L (n+1) d f) t : ℤ) = _
      rw [hilbertFunction_adjoin_coordinate, hres]
      exact hG L (a ∘ e) ha' t
    have hLower (t : ℕ) :
        predictionCoefficient (n+1) d t ≤ (hilbertFunction L (n+1) I t : ℤ) := by
      rw [← genericHilbertFunction_eq_coefficient_of_le (by omega) (by omega : r ≤ n+1) d t]
      exact_mod_cast genericHilbertFunction_le_tuple f t
    intro t
    change (hilbertFunction L (n+1) I t : ℤ) = predictionCoefficient (n+1) d t
    induction t with
    | zero =>
      have hb := hilbertFunction_adjoin_ge_sub f Z 0
      change hilbertFunction L (n+1) I 0 -
        (if 1 ≤ 0 then hilbertFunction L (n+1) I (0-1) else 0) ≤
          hilbertFunction L (n+1) (Ideal.span {Z.val} ⊔ I) 0 at hb
      rw [ite_eq_right (by omega : ¬1 ≤ 0), Nat.sub_zero] at hb
      have hl := hLower 0
      have hp := predictionCoefficient_succ_variables n d 0
      rw [ite_eq_right (by omega : ¬1 ≤ 0), add_zero] at hp
      have ha0 := hA 0
      omega
    | succ t ih =>
      have hb := hilbertFunction_adjoin_ge_sub f Z (t+1)
      change hilbertFunction L (n+1) I (t+1) -
        (if 1 ≤ t+1 then hilbertFunction L (n+1) I (t+1-1) else 0) ≤
          hilbertFunction L (n+1) (Ideal.span {Z.val} ⊔ I) (t+1) at hb
      rw [ite_eq_left (by omega : 1 ≤ t+1), Nat.add_sub_cancel] at hb
      have hl := hLower (t+1)
      have hp := predictionCoefficient_succ_variables n d (t+1)
      rw [ite_eq_left (by omega : 1 ≤ t+1), Nat.add_sub_cancel] at hp
      have ha1 := hA (t+1)
      omega

/-- If the signed Hilbert equality persists after one form is adjoined,
the new form acts injectively on the old quotient. -/
theorem colon_of_signed_adjoin (hn : 0 < n)
    (f : (i : Fin r) → Forms K n (d i)) {k : ℕ} (g : Forms K n k)
    (hf : prefixColonRegular f)
    (h : ∀ v : ℕ, (hilbertFunction K n (degreeIdeal K n (appendDegrees d k) (appendForms f g)) v : ℤ) =
      predictionCoefficient n (appendDegrees d k) v) :
    ∀ p : Poly K n, g.val * p ∈ degreeIdeal K n d f → p ∈ degreeIdeal K n d f := by
  let I := degreeIdeal K n d f
  have hinj (t : ℕ) : Function.Injective (multiplyQuotientPiece I g t) := by
    let M := multiplyQuotientPiece I g t
    have hr := hilbertFunction_adjoin_add_rank f g (t+k)
    rw [rank_adjoin_eq_quotientMultiplication f g t] at hr
    change hilbertFunction K n (Ideal.span {g.val} ⊔ I) (t+k) + finrank K M.range =
      hilbertFunction K n I (t+k) at hr
    have hs := h (t+k)
    rw [degreeIdeal_appendForms, predictionCoefficient_append, ite_eq_left (by omega : k ≤ t+k),
      Nat.add_sub_cancel, ← hilbertFunction_eq_signed_of_prefixColon hn f hf (t+k),
      ← hilbertFunction_eq_signed_of_prefixColon hn f hf t] at hs
    change (hilbertFunction K n (Ideal.span {g.val} ⊔ I) (t+k) : ℤ) =
      (hilbertFunction K n I (t+k) : ℤ) - hilbertFunction K n I t at hs
    have heq : finrank K M.range = finrank K (QuotientPiece I t) := by
      change finrank K M.range = hilbertFunction K n I t
      omega
    have hnull := LinearMap.finrank_range_add_finrank_ker (K := K)
      (V := QuotientPiece I t) (V₂ := QuotientPiece I (t+k)) M
    apply LinearMap.ker_eq_bot.mp
    apply Submodule.finrank_eq_zero.mp
    change finrank K M.ker = 0
    omega
  intro p hp
  have hpc (t : ℕ) : homogeneousComponent t p ∈ I := by
    have hg := homogeneousComponent_mem_degreeIdeal f (k+t) hp
    rw [homogeneousComponent_mul_project] at hg
    change g.val * (if k ≤ k+t then homogeneousComponent (k+t-k) p else 0) ∈ I at hg
    rw [ite_eq_left (by omega : k ≤ k+t), Nat.add_sub_cancel_left] at hg
    let p_t : Forms K n t := ⟨homogeneousComponent t p, homogeneousComponent_mem t p⟩
    have hz : multiplyQuotientPiece I g t (toQuotientPiece I t p_t) = 0 := by
      apply Subtype.ext
      change Ideal.Quotient.mk I g.val * Ideal.Quotient.mk I p_t.val = 0
      rw [← map_mul]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr hg
    have hz' : toQuotientPiece I t p_t = 0 := (hinj t) (hz.trans (map_zero _).symm)
    exact Ideal.Quotient.eq_zero_iff_mem.mp (congrArg Subtype.val hz')
  rw [← sum_homogeneousComponent (φ := p)]
  exact Ideal.sum_mem I (fun v _ => hpc v)

private theorem prefixGeneratedIdeal_append_le
    (f : (i : Fin r) → Forms K n (d i)) {k : ℕ} (g : Forms K n k) (s : ℕ) (hs : s ≤ r) :
    prefixGeneratedIdeal (appendForms f g) s = prefixGeneratedIdeal f s := by
  unfold prefixGeneratedIdeal
  congr 1
  ext p
  constructor
  · rintro ⟨i, hi, he⟩
    let j : Fin r := ⟨i.val, lt_of_lt_of_le hi hs⟩
    have hji : j.castSucc = i := Fin.ext rfl
    exact ⟨j, hi, he.trans (hji ▸ appendForms_val_castSucc f g j)⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨i.castSucc, hi, (appendForms_val_castSucc f g i).symm⟩

private theorem prefixColonRegular_append_of_colon
    (f : (i : Fin r) → Forms K n (d i)) {k : ℕ} (g : Forms K n k)
    (hf : prefixColonRegular f)
    (hg : ∀ p : Poly K n, g.val * p ∈ degreeIdeal K n d f → p ∈ degreeIdeal K n d f) :
    prefixColonRegular (appendForms f g) := by
  intro i p
  induction i using Fin.lastCases with
  | last =>
    rw [Fin.val_last, prefixGeneratedIdeal_appendForms_last, appendForms_val_last]
    exact hg p
  | cast i =>
    rw [Fin.val_castSucc, prefixGeneratedIdeal_append_le f g _ (Nat.le_of_lt i.isLt),
      appendForms_val_castSucc]
    exact hf i p

/-- Every positive-dimensional ambient polynomial ring has a rational
regularity open for each ordered tuple of length at most its dimension. -/
theorem rationalPrefixRegularOpen_le (hn : 0 < n) (hr : r ≤ n) (d : Fin r → ℕ) :
    RationalPrefixRegularOpen.{u} n d := by
  induction r with
  | zero => exact ⟨1, one_ne_zero, fun L _ _ a h i => i.elim0⟩
  | succ r ih =>
    let e : Fin r → ℕ := fun i => d i.castSucc
    let k := d (Fin.last r)
    have he : appendDegrees e k = d := by
      funext i
      induction i using Fin.lastCases with
      | last => simp [k]
      | cast j => simp [e]
    rw [← he]
    obtain ⟨U, hU, hreg⟩ := ih (by omega) e
    obtain ⟨V, hV, hsign⟩ := rationalSignedHilbertOpen_le.{u} (by omega)
      (by omega : r+1 ≤ n) (appendDegrees e k)
    let j := appendCoefficientIndex n e k
    let D := rename j U * V
    have hD : D ≠ 0 := mul_ne_zero ((rename_eq_zero_iff_of_injective U j.injective).not.mpr hU) hV
    refine ⟨D, hD, ?_⟩
    intro L _ _ a ha
    change eval₂ (algebraMap ℚ L) a (rename j U * V) ≠ 0 at ha
    rw [eval₂_mul, mul_ne_zero_iff, eval₂_rename] at ha
    let f := coefficientForms L n e (a ∘ j)
    let g := lastCoefficientForm e k a
    have hf : prefixColonRegular f := hreg L (a ∘ j) ha.1
    have happ : appendForms f g = coefficientForms L n (appendDegrees e k) a :=
      coefficientForms_append e k a
    have hs (t : ℕ) :
        (hilbertFunction L n (degreeIdeal L n (appendDegrees e k) (appendForms f g)) t : ℤ) =
          predictionCoefficient n (appendDegrees e k) t := by
      rw [happ]
      exact hsign L a ha.2 t
    rw [← happ]
    exact prefixColonRegular_append_of_colon f g hf (colon_of_signed_adjoin hn f g hf hs)

theorem degreeIdeal_ne_top_of_positive (f : (i : Fin r) → Forms K n (d i))
    (hd : ∀ i, 0 < d i) : degreeIdeal K n d f ≠ ⊤ := by
  have hle : degreeIdeal K n d f ≤ RingHom.ker (constantCoeff : Poly K n →+* K) := by
    unfold degreeIdeal
    apply Ideal.span_le.mpr
    rintro _ ⟨i,rfl⟩
    change (f i).val ∈ RingHom.ker (constantCoeff : Poly K n →+* K)
    rw [RingHom.mem_ker]
    change (f i).val.coeff 0 = 0
    by_contra hz
    have he := (f i).property.degree_eq_sum_deg_support (mem_support_iff.mpr hz)
    simp at he
    exact (Nat.ne_of_gt (hd i)) he
  intro hI
  have hone : (1 : Poly K n) ∈ degreeIdeal K n d f := hI ▸ Submodule.mem_top
  have hz : (constantCoeff : Poly K n →+* K) 1 = 0 := hle hone
  exact one_ne_zero (by simpa only [map_one] using hz)

/-- Positive homogeneous degrees ensure the properness needed to turn
prefix cancellation into a regular sequence. -/
theorem prefixColonRegular.isRegular_of_positive
    {f : (i : Fin r) → Forms K n (d i)} (hf : prefixColonRegular f)
    (hd : ∀ i, 0 < d i) :
    RingTheory.Sequence.IsRegular (Poly K n) (List.ofFn (fun i => (f i).val)) := by
  refine ⟨hf.weaklyRegular, ?_⟩
  have hI : Ideal.ofList (List.ofFn (fun i => (f i).val)) = degreeIdeal K n d f := by
    unfold Ideal.ofList degreeIdeal
    congr 1
    ext p
    simp [List.mem_ofFn, eq_comm]
  rw [hI]
  change (⊤ : Ideal (Poly K n)) ≠ degreeIdeal K n d f * ⊤
  rw [Ideal.mul_top]
  exact (degreeIdeal_ne_top_of_positive f hd).symm

/-- Corollary 1.2 on one nonempty rational open of pairs. The ambient
tuple is a regular sequence and the section is a four-dimensional
linear embedding over every characteristic-zero field. -/
theorem corollary_1_2 (hMain : MainStatement.{u}) (hr : 4 ≤ r)
    (d : Fin r → ℕ) (hd : ∀ i, 0 < d i) :
    ∃ A : LinearSectionRing r 4 d, A ≠ 0 ∧
      ∀ (L : Type u) [Field L] [CharZero L],
        (∃ (a : CoefficientIndex r d → L) (j : Matrix (Fin r) (Fin 4) L),
          eval₂ (algebraMap ℚ L) (sectionParameters a j) A ≠ 0) ∧
        ∀ (a : CoefficientIndex r d → L) (j : Matrix (Fin r) (Fin 4) L),
          eval₂ (algebraMap ℚ L) (sectionParameters a j) A ≠ 0 →
          RingTheory.Sequence.IsRegular (Poly L r)
            (List.ofFn (fun i => (coefficientForms L r d a i).val)) ∧
          Function.Injective j.mulVec ∧
          ∀ t : ℕ,
            hilbertFunction L 4 (degreeIdeal L 4 d
              (fun i => restrictForms j (d i) (coefficientForms L r d a i))) t =
                predictedHilbertFunction 4 d t := by
  obtain ⟨W, hW, hReg⟩ := rationalPrefixRegularOpen_le.{u} (by omega : 0 < r) le_rfl d
  obtain ⟨A, hA, hOpen⟩ := corollary_1_2_of_main hMain hr d hd W hW
  refine ⟨A, hA, ?_⟩
  intro L _ _
  refine ⟨(hOpen L).1, ?_⟩
  intro a j hj
  obtain ⟨ha, hinj, hHilb⟩ := (hOpen L).2 a j hj
  exact ⟨(hReg L a ha).isRegular_of_positive hd, hinj, hHilb⟩

/-- The full Hilbert-series formula for at most as many forms as variables. -/
theorem rationalGenericHilbertAll_le_variables (hn : 0 < n) (hr : r ≤ n)
    (d : Fin r → ℕ) : RationalGenericHilbertAll.{u} n d := by
  obtain ⟨D, hD, hreg⟩ := rationalPrefixRegularOpen_le.{u} hn hr d
  refine ⟨D, hD, fun L _ _ => ⟨exists_eval₂_rat_ne_zero hD, ?_⟩⟩
  intro a ha t
  exact hilbertFunction_eq_predicted_of_prefixColon hn _ (hreg L a ha) t

/-- All base cases with at most five generators in four variables. -/
theorem rationalGenericHilbertAll_le_five (hr : r ≤ 5) (d : Fin r → ℕ)
    (hd : ∀ i, 0 < d i) : RationalGenericHilbertAll.{u} 4 d := by
  by_cases h : r ≤ 4
  · exact rationalGenericHilbertAll_le_variables (by decide) h d
  · have he : r = 5 := by omega
    subst r
    exact rationalGenericHilbertAll_lefschetz (by decide) d hd

end FrobergFourMixed

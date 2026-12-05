module

public import FrobergFour.Mixed.GenericCompleteIntersection
public import FrobergFour.Mixed.GenericKoszulRegular
public import FrobergFour.Mixed.GenericTwoDegreeReduction
public import FrobergFour.Mixed.NoPairRatio
public import FrobergFour.Mixed.PruningGeneric
public import FrobergFour.Mixed.TernaryTheorem

/-! Corollary 2.2 of the four-variable Fröberg theorem. -/

@[expose] public section

noncomputable section

namespace FrobergFourMixed

open MvPolynomial Module
open scoped BigOperators

universe u

private theorem signed_hilbert_sublist_open {r m : ℕ} (d : Fin r → ℕ) (hr : r < 4)
    (hd : ∀ i, 0 < d i) (ι : Fin m ↪ Fin r) :
    ∃ D : MvPolynomial (CoefficientIndex 4 d) ℚ, D ≠ 0 ∧
      ∀ (K : Type u) [Field K] [CharZero K] (a : CoefficientIndex 4 d → K),
        eval₂ (algebraMap ℚ K) a D ≠ 0 →
        ∀ v, (hilbertFunction K 4
            (degreeIdeal K 4 (d ∘ ι) (fun i => coefficientForms K 4 d a (ι i))) v : ℤ) =
          predictionCoefficient 4 (d ∘ ι) v := by
  have hm : m ≤ r := by simpa using Fintype.card_le_of_embedding ι
  obtain ⟨D, hD, hOpen⟩ := rationalGenericHilbertAll_le_variables.{u} (by decide : 0 < 4)
    (by omega : m ≤ 4) (d ∘ ι)
  let e := coefficientIndexEmbedding 4 d (d ∘ ι) ι (fun _ => rfl)
  refine ⟨rename e D, (rename_eq_zero_iff_of_injective D e.injective).not.mpr hD, ?_⟩
  intro K _ _ a ha v
  have hEval : eval₂ (algebraMap ℚ K) (a ∘ e) D ≠ 0 := by rwa [eval₂_rename] at ha
  have hForms : coefficientForms K 4 (d ∘ ι) (a ∘ e) =
      fun i => coefficientForms K 4 d a (ι i) := coefficientForms_restrict d (d ∘ ι) ι _ a
  have h := (hOpen K).2 (a ∘ e) hEval v
  rw [hForms] at h
  rw [h, prediction_eq_toNat_of_priorPositive
    (fun w _ => predictionCoefficient_pos_of_lt (by omega : m < 4) (d ∘ ι) (fun i => hd (ι i)) w),
    Int.toNat_of_nonneg
      (predictionCoefficient_pos_of_lt (by omega : m < 4) (d ∘ ι) (fun i => hd (ι i)) v).le]

/-- When there are fewer than four equations, one rational open gives
vanishing of first Koszul homology in all degrees. -/
theorem firstKoszulHomology_rationalOpen_lt_four {r : ℕ} (d : Fin r → ℕ) (hr : r < 4)
    (hd : ∀ i, 0 < d i) :
    ∃ D : MvPolynomial (CoefficientIndex 4 d) ℚ, D ≠ 0 ∧
      ∀ (K : Type u) [Field K] [CharZero K] (a : CoefficientIndex 4 d → K),
        eval₂ (algebraMap ℚ K) a D ≠ 0 →
        ∀ v, finrank K ((koszulComplex (coefficientForms K 4 d a) v).homology 1) = 0 := by
  classical
  let S := Σ m : Fin (r + 1), Fin m.val ↪ Fin r
  choose D hD hOpen using (fun s : S => signed_hilbert_sublist_open.{u} d hr hd s.2)
  let P := ∏ s : S, D s
  refine ⟨P, Finset.prod_ne_zero_iff.mpr (fun s _ => hD s), ?_⟩
  intro K _ _ a ha
  let ev := eval₂Hom (algebraMap ℚ K) a
  change ev P ≠ 0 at ha
  rw [show P = ∏ s : S, D s from rfl, map_prod] at ha
  let f := coefficientForms K 4 d a
  have hSigned (m : ℕ) (ι : Fin m ↪ Fin r) (v : ℕ) :
      (hilbertFunction K 4 (degreeIdeal K 4 (d ∘ ι) (fun i => f (ι i))) v : ℤ) =
        predictionCoefficient 4 (d ∘ ι) v := by
    have hm : m ≤ r := by simpa using Fintype.card_le_of_embedding ι
    let s : S := ⟨⟨m, Nat.lt_succ_of_le hm⟩, ι⟩
    exact hOpen s K a ((Finset.prod_ne_zero_iff.mp ha) s (Finset.mem_univ s)) v
  have hPositive (m : ℕ) (ι : Fin m ↪ Fin r) (v : ℕ) :
      0 < hilbertFunction K 4 (degreeIdeal K 4 (d ∘ ι) (fun i => f (ι i))) v := by
    have hm : m ≤ r := by simpa using Fintype.card_le_of_embedding ι
    have hs := hSigned m ι v
    have hp := predictionCoefficient_pos_of_lt (by omega : m < 4) (d ∘ ι) (fun i => hd (ι i)) v
    omega
  intro v
  exact (koszulHomology_vanishing_of_prefix_hilbert (by decide : 0 < 4) f v
    (fun m ι w _ _ => hSigned m ι w) (fun m ι j _ w _ _ => hPositive m ι (w - d j))).2
      v le_rfl (hPositive r (Function.Embedding.refl _) v)

private theorem genericFour_euler_through_cutoff {r : ℕ} (d : Fin r → ℕ) (hd : ∀ i, 0 < d i)
    (hr : 4 ≤ r) (v : ℕ) (hv : v ≤ firstNonpositive hr d) :
    (genericHilbertFunction 4 d v : ℤ) =
      predictionCoefficient 4 d v + (genericFirstKoszulHomology 4 d v : ℤ) :=
  genericHilbertFunction_euler_through_firstNonpositive (by decide : 0 < 3) d hd hr
    (fun _ a ha w => FrobergFour.Mixed.Ternary.genericHilbertFunction_ternary a ha w) v hv

/-- The two assertions of Corollary 2.2 at the universal coefficient point. -/
theorem genericFirstKoszulHomology_corollary {r : ℕ} (d : Fin r → ℕ) (hd : ∀ i, 0 < d i)
    (hPostulation : ∀ v, genericHilbertFunction 4 d v = predictedHilbertFunction 4 d v) :
    (∀ v, genericHilbertFunction 4 d v ≠ 0 → genericFirstKoszulHomology 4 d v = 0) ∧
      ∀ hr : 4 ≤ r,
        (genericFirstKoszulHomology 4 d (firstNonpositive hr d) : ℤ) =
          -predictionCoefficient 4 d (firstNonpositive hr d) := by
  refine ⟨?_, ?_⟩
  · intro v hv
    by_cases hr : 4 ≤ r
    · have hlt : v < firstNonpositive hr d := by
        by_contra! h
        rw [hPostulation v, predictedHilbertFunction,
          positiveTruncation_zero_of_nonpositive h (firstNonpositive_spec hr d)] at hv
        exact hv rfl
      have hh := genericFour_euler_through_cutoff d hd hr v hlt.le
      rw [hPostulation v, prediction_eq_toNat_of_priorPositive
        (fun w hw => predictionCoefficient_pos_of_lt_firstNonpositive hr d (hw.trans hlt)),
        Int.toNat_of_nonneg (predictionCoefficient_pos_of_lt_firstNonpositive hr d hlt).le] at hh
      omega
    · exact genericFirstKoszulHomology_eq_zero_of_lt d (by omega) hd v
  · intro hr
    let T := firstNonpositive hr d
    have hh := genericFour_euler_through_cutoff d hd hr T le_rfl
    rw [hPostulation T, predictedHilbertFunction,
      positiveTruncation_zero_of_nonpositive le_rfl (firstNonpositive_spec hr d), Nat.cast_zero] at hh
    change (genericFirstKoszulHomology 4 d T : ℤ) = -predictionCoefficient 4 d T
    omega

/-- Corollary 2.2 on a single nonempty rational open over all characteristic-zero fields. -/
theorem corollary_2_2_of_postulation {r : ℕ} (d : Fin r → ℕ) (hd : ∀ i, 0 < d i)
    (hPostulation : ∀ v, genericHilbertFunction 4 d v = predictedHilbertFunction 4 d v)
    (hHilbertOpen : RationalGenericHilbertAll.{u} 4 d) :
    ∃ D : MvPolynomial (CoefficientIndex 4 d) ℚ, D ≠ 0 ∧
      ∀ (K : Type u) [Field K] [CharZero K],
        (∃ a : CoefficientIndex 4 d → K, eval₂ (algebraMap ℚ K) a D ≠ 0) ∧
        ∀ (a : CoefficientIndex 4 d → K), eval₂ (algebraMap ℚ K) a D ≠ 0 →
          let f := coefficientForms K 4 d a
          (∀ v, hilbertFunction K 4 (degreeIdeal K 4 d f) v ≠ 0 →
            finrank K ((koszulComplex f v).homology 1) = 0) ∧
          ∀ hr : 4 ≤ r, let T := firstNonpositive hr d
            (finrank K ((koszulComplex f T).homology 1) : ℤ) = -predictionCoefficient 4 d T := by
  classical
  by_cases hr : 4 ≤ r
  · let T := firstNonpositive hr d
    obtain ⟨H, hH, hOpen⟩ := hHilbertOpen
    choose Q hQ hHom using (fun v : Fin (T + 1) => genericKoszulHomology_principal_open.{u} 4 d 1 v.val)
    let D := H * ∏ v : Fin (T + 1), Q v
    have hD : D ≠ 0 := mul_ne_zero hH (Finset.prod_ne_zero_iff.mpr (fun v _ => hQ v))
    refine ⟨D, hD, fun K _ _ => ⟨exists_eval₂_rat_ne_zero hD, ?_⟩⟩
    intro a ha
    let ev := eval₂Hom (algebraMap ℚ K) a
    have ha' : ev H ≠ 0 ∧ ∀ v, ev (Q v) ≠ 0 := by
      change ev (H * ∏ v : Fin (T + 1), Q v) ≠ 0 at ha
      rw [map_mul, map_prod, mul_ne_zero_iff, Finset.prod_ne_zero_iff] at ha
      exact ⟨ha.1, fun v => ha.2 _ (Finset.mem_univ v)⟩
    let f := coefficientForms K 4 d a
    have hHilbert (v : ℕ) :
        hilbertFunction K 4 (degreeIdeal K 4 d f) v = genericHilbertFunction 4 d v :=
      ((hOpen K).2 a ha'.1 v).trans (hPostulation v).symm
    have hKoszul (v : ℕ) (hv : v ≤ T) :
        finrank K ((koszulComplex f v).homology 1) = genericFirstKoszulHomology 4 d v :=
      hHom ⟨v, Nat.lt_succ_of_le hv⟩ K a (ha'.2 _)
    obtain ⟨hVanishing, hFirst⟩ := genericFirstKoszulHomology_corollary d hd hPostulation
    constructor
    · intro v hv
      rw [hHilbert] at hv
      have hlt : v < T := by
        by_contra! h
        rw [hPostulation v, predictedHilbertFunction,
          positiveTruncation_zero_of_nonpositive h (firstNonpositive_spec hr d)] at hv
        exact hv rfl
      rw [hKoszul v hlt.le, hVanishing v hv]
    · intro _
      change (finrank K ((koszulComplex f T).homology 1) : ℤ) = -predictionCoefficient 4 d T
      rw [hKoszul T le_rfl]
      exact hFirst hr
  · obtain ⟨D, hD, hOpen⟩ := firstKoszulHomology_rationalOpen_lt_four.{u} d (by omega) hd
    refine ⟨D, hD, fun K _ _ => ⟨exists_eval₂_rat_ne_zero hD, ?_⟩⟩
    intro a ha
    exact ⟨fun v _ => hOpen K a ha v, fun hr' => (hr hr').elim⟩

end FrobergFourMixed

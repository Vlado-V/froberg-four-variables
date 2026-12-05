module

public import FrobergFour.Mixed.DegreeOrder
public import FrobergFour.Mixed.GenericCompleteIntersection
public import FrobergFour.Mixed.GenericLefschetz
public import FrobergFour.Mixed.TernaryAppendProfile
public import FrobergFour.Mixed.TernaryGenericTail
public import FrobergFour.Mixed.TernaryPrediction
public import FrobergFour.Mixed.TernaryPrincipal
public import Mathlib.Algebra.CharP.Algebra

/-! Anick's ternary Hilbert-function formula via greedy initial profiles. -/

@[expose] public section

noncomputable section

namespace FrobergFour.Mixed.Ternary

open FrobergFourMixed MvPolynomial

variable {K : Type*} [Field K] [CharZero K]

universe u

private def SortedTernaryClaim {r : ℕ} (d : Fin (r + 1) → ℕ) : Prop :=
  Monotone d → (∀ i, 0 < d i) → ∀ (b : CoefficientIndex 3 d → K),
    AlgebraicIndependent ℚ b →
    let I := degreeIdeal K 3 d (coefficientForms K 3 d b)
    (∃ c, SliceFamily I (d 0) c) ∧
      (∀ t, hilbertFunction K 3 I t = predictedHilbertFunction 3 d t)

private theorem sortedTernaryClaim (r : ℕ) (d : Fin (r + 1) → ℕ) : SortedTernaryClaim (K := K) d := by
  let : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  induction r with
  | zero =>
    intro _ _ b hb
    refine ⟨⟨fun k j => min (d 0) (sliceWidth k j), ?_⟩, genericPrincipal_hilbertFunction_eq_predicted hb⟩
    refine ⟨genericPrincipal_sliceRepresents hb, fun k => sliceProfile_initial k (d 0), ?_⟩
    intro k j _
    have h : sliceWidth (k + 1) (j + 1) = sliceWidth k j := by unfold sliceWidth; omega
    rw [h]
  | succ r ih =>
    have hstep (e : Fin (r + 1) → ℕ) (a : ℕ) : SortedTernaryClaim (K := K) (appendDegrees e a) := by
      intro hmono hpos b hb
      have hmono₀ : Monotone e := by
        intro i j h
        simpa using hmono (show i.castSucc ≤ j.castSucc from h)
      have hpos₀ : ∀ i, 0 < e i := fun i => by simpa using hpos i.castSucc
      have ha : 0 < a := by simpa using hpos (Fin.last (r + 1))
      have hm : e 0 ≤ a := by
        have h := hmono (show (0 : Fin (r + 1)).castSucc ≤ Fin.last (r + 1) from Fin.le_last _)
        rw [appendDegrees_castSucc, appendDegrees_last] at h
        exact h
      let b₀ := b ∘ appendCoefficientIndex 3 e a
      have hb₀ : AlgebraicIndependent ℚ b₀ := hb.comp _ (appendCoefficientIndex 3 e a).injective
      obtain ⟨⟨c, hc⟩, hrec₀⟩ := ih e hmono₀ hpos₀ b₀ hb₀
      let f := coefficientForms K 3 e b₀
      let g := lastCoefficientForm e a b
      have hIdeal : degreeIdeal K 3 (appendDegrees e a) (coefficientForms K 3 (appendDegrees e a) b) =
          degreeIdeal K 3 e f ⊔ Ideal.span {g.val} := by
        have heq : appendForms f g = coefficientForms K 3 (appendDegrees e a) b :=
          coefficientForms_append e a b
        rw [← heq, degreeIdeal_appendForms, sup_comm]
      have hmax (f' : (i : Fin (r + 1)) → Forms K 3 (e i)) (g' : Forms K 3 a)
          (t : ℕ) (s : Finset (MonomialCell t)) :
          Module.finrank K ((idealCoefficientSpace (degreeIdeal K 3 e f' ⊔ Ideal.span {g'.val}) t).map
            (coordinateProjection s)) ≤
          Module.finrank K ((idealCoefficientSpace (degreeIdeal K 3 e f ⊔ Ideal.span {g.val}) t).map
            (coordinateProjection s)) := by
        have hv := projected_rank_le_of_algIndependent hb (appendForms f' g') t s
        rw [degreeIdeal_appendForms, hIdeal, sup_comm (Ideal.span {g'.val})] at hv
        exact hv
      obtain ⟨hprofile, hrec⟩ := append_sliceFamily_and_recurrence f g ha hm hc hmax
      dsimp only
      rw [hIdeal]
      refine ⟨⟨adjoinedProfile (degreeIdeal K 3 e f ⊔ Ideal.span {g.val}) a c, ?_⟩, ?_⟩
      · have h : appendDegrees e a 0 = e 0 := appendDegrees_castSucc e a 0
        rw [h]
        exact hprofile
      · apply prediction_append_of_maximalRank ha
        · intro t
          rw [hrec t, hrec₀ t]
          by_cases ht : a ≤ t
          · have hPrev : hilbertFunction K 3 (degreeIdeal K 3 e f) (t - a) =
                predictedHilbertFunction 3 e (t - a) := hrec₀ (t - a)
            simp only [ite_eq_left ht, hPrev]
          · simp only [ite_eq_right ht]
        · intro s t hst hs
          exact hilbertFunction_zero_of_le _ hst hs
    let e : Fin (r + 1) → ℕ := fun i => d i.castSucc
    let a : ℕ := d (Fin.last (r + 1))
    have hEq : appendDegrees e a = d := by
      funext i
      induction i using Fin.lastCases with
      | last => exact appendDegrees_last e a
      | cast i => exact appendDegrees_castSucc e a i
    rw [← hEq]
    exact hstep e a

/-- Every algebraically independent tuple in three variables has the
Fröberg Hilbert function in all degrees. -/
theorem hilbertFunction_ternary_of_algIndependent {r : ℕ} (d : Fin r → ℕ)
    (hd : ∀ i, 0 < d i) {b : CoefficientIndex 3 d → K} (hb : AlgebraicIndependent ℚ b)
    (t : ℕ) : hilbertFunction K 3 (degreeIdeal K 3 d (coefficientForms K 3 d b)) t =
      predictedHilbertFunction 3 d t := by
  cases r with
  | zero =>
    let e : Fin 0 ↪ Fin 3 := ⟨Fin.elim0, fun i => Fin.elim0 i⟩
    have h : coefficientForms K 3 d b = MonomialCI.coordinatePowerTuple K e d := by
      funext i
      exact Fin.elim0 i
    rw [h]
    exact MonomialCI.coordinatePower_hilbertFunction K (by decide) e d t
  | succ r =>
    classical
    let e := Tuple.sort d
    let E := coefficientIndexReindex 3 d e
    have hb' : AlgebraicIndependent ℚ (b ∘ E) := hb.comp E E.injective
    have hs := (sortedTernaryClaim (K := K) r (d ∘ e) (Tuple.monotone_sort d)
      (fun i => hd (e i)) (b ∘ E) hb').2 t
    have hcomp : (b ∘ E) ∘ E.symm = b := by funext i; simp
    have hforms : coefficientForms K 3 (d ∘ e) (b ∘ E) =
        fun i => coefficientForms K 3 d b (e i) := by
      funext i
      rw [coefficientForms_reindex d e, show coefficientIndexReindex 3 d e = E from rfl, hcomp]
    rw [hforms, degreeIdeal_reindex] at hs
    rw [show predictedHilbertFunction 3 (d ∘ e) t = predictedHilbertFunction 3 d t by
      unfold predictedHilbertFunction predictionCoefficient
      rw [predictionSeries_reindex]] at hs
    exact hs

theorem genericHilbertFunction_ternary {r : ℕ} (d : Fin r → ℕ) (hd : ∀ i, 0 < d i) (t : ℕ) :
    genericHilbertFunction 3 d t = predictedHilbertFunction 3 d t := by
  let R := MvPolynomial (CoefficientIndex 3 d) ℚ
  let F := GenericField 3 d
  let : CharZero F := charZero_of_injective_algebraMap (algebraMap ℚ F).injective
  have hAI : AlgebraicIndependent ℚ (genericCoefficients 3 d) := by
    apply algebraicIndependent_iff_injective_aeval.mpr
    have hQ : algebraMap ℚ F = (algebraMap R F).comp MvPolynomial.C := Subsingleton.elim _ _
    have hE : eval₂Hom (algebraMap ℚ F) (genericCoefficients 3 d) = algebraMap R F := by
      apply MvPolynomial.ringHom_ext
      · intro q
        rw [MvPolynomial.eval₂Hom_C, hQ]
        rfl
      · intro j
        exact MvPolynomial.eval₂_X _ _ _
    change Function.Injective (eval₂Hom (algebraMap ℚ F) (genericCoefficients 3 d))
    rw [hE]
    exact IsFractionRing.injective R F
  exact hilbertFunction_ternary_of_algIndependent d hd hAI t

theorem rationalGenericHilbertAll_ternary_of_three_le {r : ℕ} (hr : 3 ≤ r)
    (d : Fin r → ℕ) (hd : ∀ i, 0 < d i) : RationalGenericHilbertAll.{u} 3 d :=
  rationalGenericHilbertAll_of_genericFibre hr d fun t _ => genericHilbertFunction_ternary d hd t

/-- The ternary theorem on one rational principal open, simultaneously in
every degree and over every characteristic-zero field. -/
theorem rationalGenericHilbertAll_ternary {r : ℕ} (d : Fin r → ℕ) (hd : ∀ i, 0 < d i) :
    RationalGenericHilbertAll.{u} 3 d := by
  by_cases hr : 3 ≤ r
  · exact rationalGenericHilbertAll_ternary_of_three_le hr d hd
  · exact rationalGenericHilbertAll_le_variables (by decide) (by omega) d

end FrobergFour.Mixed.Ternary

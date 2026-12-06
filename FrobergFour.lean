module

public import FrobergFour.Mixed.CurveCanonicalStrata
public import FrobergFour.Mixed.FirstHomologyCorollary
public import FrobergFour.Mixed.FullPlaneCutoff
public import FrobergFour.Mixed.GenericCompleteIntersection
public import FrobergFour.Mixed.OrdinaryPlaneCutoff
public import FrobergFour.Mixed.RankThreeMiddleDegree
import Mathlib.Algebra.CharP.Algebra

/-! Fröberg’s conjecture in four variables and its consequences for linear
sections and first Koszul homology. -/

@[expose] public section

namespace FrobergFour

open FrobergFourMixed MvPolynomial Module

universe u

/-- Theorem 1.1. Each finite list of positive degrees has a nonempty rational
principal open on which the four-variable Fröberg formula holds in every degree. -/
theorem main_result : MainStatement.{u} :=
  mainStatement_of_rankThreeShifts_and_plane_bounds
    (fun D ctx hcase _ hh hlo hhi hshifts hnz =>
      Mixed.RankThree.middleDegree_homology_zero D ctx hcase hh hlo hhi hshifts hnz)
    (fun _ h hfull => h.fullPlaneDefectBound hfull)
    (fun _ h hmid hstable => h.ordinaryPlaneDefectBound hmid hstable)
    (fun _ h hcurve => h.curvePlaneDefectBound hcurve)

private theorem genericHilbertFunction_eq_prediction {r : ℕ}
    (d : Fin r → ℕ) (hd : ∀ i, 0 < d i) (v : ℕ) :
    genericHilbertFunction 4 d v = predictedHilbertFunction 4 d v := by
  obtain ⟨P, hP, hOpen⟩ := main_result.{0} r d hd
  let R := MvPolynomial (CoefficientIndex 4 d) ℚ
  let K := GenericField 4 d
  have hRat : algebraMap ℚ K = (algebraMap R K).comp C := Subsingleton.elim _ _
  have hEvalHom : eval₂Hom (algebraMap ℚ K) (genericCoefficients 4 d) = algebraMap R K := by
    apply MvPolynomial.ringHom_ext
    · intro q
      rw [eval₂Hom_C, hRat]
      rfl
    · intro i
      exact eval₂_X _ _ _
  have hEval : eval₂ (algebraMap ℚ K) (genericCoefficients 4 d) P ≠ 0 := by
    intro hzero
    apply hP
    apply IsFractionRing.injective R K
    rw [map_zero, ← hEvalHom]
    exact hzero
  exact (hOpen K).2 (genericCoefficients 4 d) hEval v

/-- Corollary 1.2. On a nonempty rational open of pairs, the ambient equations
form a regular sequence and their restriction to a four-dimensional linear
subspace has the predicted Hilbert function. -/
theorem corollary_1_2 {r : ℕ} (hr : 4 ≤ r)
    (d : Fin r → ℕ) (hd : ∀ i, 0 < d i) :
    ∃ A : LinearSectionRing r 4 d, A ≠ 0 ∧
      ∀ (K : Type u) [Field K] [CharZero K],
        (∃ (a : CoefficientIndex r d → K) (j : Matrix (Fin r) (Fin 4) K),
          eval₂ (algebraMap ℚ K) (sectionParameters a j) A ≠ 0) ∧
        ∀ (a : CoefficientIndex r d → K) (j : Matrix (Fin r) (Fin 4) K),
          eval₂ (algebraMap ℚ K) (sectionParameters a j) A ≠ 0 →
          RingTheory.Sequence.IsRegular (Poly K r)
            (List.ofFn (fun i => (coefficientForms K r d a i).val)) ∧
          Function.Injective j.mulVec ∧
          ∀ t : ℕ,
            hilbertFunction K 4 (degreeIdeal K 4 d
              (fun i => restrictForms j (d i) (coefficientForms K r d a i))) t =
                predictedHilbertFunction 4 d t :=
  FrobergFourMixed.corollary_1_2 main_result hr d hd

/-- Corollary 7.3. On a nonempty rational open, the first Koszul homology
vanishes in every degree where the quotient is nonzero. For at least four
equations its dimension at the first nonpositive signed coefficient `T`
is the negative of that coefficient. -/
theorem corollary_7_3 {r : ℕ} (d : Fin r → ℕ) (hd : ∀ i, 0 < d i) :
    ∃ D : MvPolynomial (CoefficientIndex 4 d) ℚ, D ≠ 0 ∧
      ∀ (K : Type u) [Field K] [CharZero K],
        (∃ a : CoefficientIndex 4 d → K, eval₂ (algebraMap ℚ K) a D ≠ 0) ∧
        ∀ (a : CoefficientIndex 4 d → K), eval₂ (algebraMap ℚ K) a D ≠ 0 →
          let f := coefficientForms K 4 d a
          (∀ v, hilbertFunction K 4 (degreeIdeal K 4 d f) v ≠ 0 →
            finrank K ((koszulComplex f v).homology 1) = 0) ∧
          ∀ hr : 4 ≤ r, let T := firstNonpositive hr d
            (finrank K ((koszulComplex f T).homology 1) : ℤ) = -predictionCoefficient 4 d T :=
  corollary_2_2_of_postulation d hd (genericHilbertFunction_eq_prediction d hd) (main_result r d hd)

/-- The first Koszul homology corollary under its original declaration name. -/
alias corollary_2_2 := corollary_7_3

end FrobergFour

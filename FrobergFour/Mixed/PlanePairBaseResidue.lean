module

public import FrobergFour.Mixed.PlaneChartEvaluationRange
public import FrobergFour.Mixed.PlanePairBaseData
public import FrobergFour.Mixed.SectionNumerics
import Lean.Elab.Tactic.Omega

@[expose] public section

noncomputable section

namespace FrobergFourMixed.PlaneInductionTuple

open FrobergFour.Mixed

attribute [local instance] homogeneousAwayAlgebra

variable {m k : ℕ} (d : Fin 2 → ℕ) (a : Fin m → ℕ) (e : Fin k → ℕ)

abbrev planePairBasePiece (v : ℤ) :
    Submodule (PlanePairBase d a e) (PlanePairBaseChart d a e) :=
  planeCIPiece (planePairBaseFixed d a e 0) (planePairBaseFixed d a e 1) v

theorem planePairBasePiece_mono : Monotone (planePairBasePiece d a e) :=
  dehomogeneousPiece_mono _ (planeCISection_mem _ _)

theorem planePairBasePiece_eq_bot_of_neg {v : ℤ} (hv : v < 0) :
    planePairBasePiece d a e v = ⊥ := by
  simp [planePairBasePiece, planeCIPiece, dehomogeneousPiece, not_le_of_gt hv]

theorem planePairBaseChart_finite (hd : ∀ i, 0 < d i) :
    Module.Finite (PlanePairBase d a e) (PlanePairBaseChart d a e) := by
  obtain ⟨_, hg, hrel⟩ := planePairBase_binaryRestrictions d a e hd
  let f := planePairBaseFixed d a e 0
  let g := planePairBaseFixed d a e 1
  let v := ciSectionSocle (d 0) (d 1)
  exact Module.Finite.of_surjective (dehomogenize (planeCIGrade f g) (planeCISection_mem f g) v)
    (planeCIChart_evaluation_surjective f g (hd 0) (hd 1) hg hrel v le_rfl)

set_option maxHeartbeats 800000 in
/-- The residue pairing over the coefficient field of the fixed pair. -/
theorem planePairBaseChart_residue (hd : ∀ i, 0 < d i) :
    let s := ciSectionSocle (d 0) (d 1)
    ∃ η : Module.Dual (PlanePairBase d a e) (PlanePairBaseChart d a e),
      η ≠ 0 ∧ η.ker = planePairBasePiece d a e ((s : ℤ) - 1) ∧
      Function.Bijective (residuePairing η) ∧
      ∀ v : ℤ, (planePairBasePiece d a e v).dualAnnihilator.comap (residuePairing η) =
        planePairBasePiece d a e ((s : ℤ) - 1 - v) := by
  obtain ⟨_, hg, hrel⟩ := planePairBase_binaryRestrictions d a e hd
  dsimp only [ciSectionSocle, planePairBasePiece]
  exact planeCIChart_residue (planePairBaseFixed d a e 0) (planePairBaseFixed d a e 1)
    (hd 0) (hd 1) hg hrel

/-- Express the complementary filtration index in the contraction variables. -/
theorem planePairBasePiece_orthogonal_at_target {t v : ℕ}
    (ht : ciSectionSocle (d 0) (d 1) ≤ t)
    {η : Module.Dual (PlanePairBase d a e) (PlanePairBaseChart d a e)}
    (hη : ∀ w : ℤ, (planePairBasePiece d a e w).dualAnnihilator.comap (residuePairing η) =
      planePairBasePiece d a e ((ciSectionSocle (d 0) (d 1) : ℤ) - 1 - w))
    (hv : v ≤ t) :
    (planePairBasePiece d a e ((t-v : ℕ) : ℤ)).dualAnnihilator.comap (residuePairing η) =
      planePairBasePiece d a e ((v : ℤ) - ((t+1-ciSectionSocle (d 0) (d 1) : ℕ) : ℤ)) := by
  rw [hη, Nat.cast_sub hv, Nat.cast_sub (ht.trans (Nat.le_succ t)), Nat.cast_succ]
  congr 1
  omega

end FrobergFourMixed.PlaneInductionTuple

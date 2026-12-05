module

public import FrobergFour.Mixed.PlaneSplitRank
public import FrobergFour.Mixed.PlanePairVolume

/-! The ordinary plane branch at the retained cutoff from the section
argument. The retained list is kept fixed when the complementary tail is
lowered for degree induction. -/

@[expose] public section

noncomputable section

namespace FrobergFourMixed

open FrobergFour.Mixed

/-- At the cutoff from the plane descent, the first two moving forms
belong to the retained list. -/
theorem planePair_retained_count_of_defect {s m t : ℕ}
    (d : Fin 2 → ℕ) (e : Fin (s+2) → ℕ) (hm : m < s+2)
    (hd : ∀ i, 2 ≤ d i) (hdorder : d 0 ≤ d 1) (hde : d 1 ≤ e 0)
    (he : Monotone e) (ht : ciSectionSocle (d 0) (d 1) ≤ t)
    (hact : ∀ i, e i < t) (hmiddle : 2*t+4 ≤ d 0+d 1+e 0+e 1)
    (hdefect : NegativePlaneDefect d e hm t) :
    2 ≤ m := by
  let w (i : Fin (s+2)) := shiftedSequence (predictionCoefficient 3 d) (e i) t
  have hdpos (i : Fin 2) : 0 < d i := (by decide : 0 < 2).trans_le (hd i)
  have hw : 0 ≤ w 1 := by
    simp only [w, shiftedSequence, (hact _).le, ite_true]
    exact (predictionCoefficient_pos_of_lt (by decide : 2 < 3) d hdpos _).le
  have hfit := planePair_first_two_prediction_lt d e hdpos t (fun i => (hact i).le) ht hmiddle
  apply retained_at_least_two_of_pair_fits w hm hw hfit
  have hcross := hdefect.2.1
  have hpairs := planePair_ordinary_tail_degree_sum d e hdorder hde he hmiddle
  have hpair (i j : Fin m) (hij : i < j) :
      t < planeRetainedDegrees e hm.le i + planeRetainedDegrees e hm.le j := by
    change t < e (i.castLE hm.le) + e (j.castLE hm.le)
    have h := hpairs (i.castLE hm.le) (j.castLE hm.le) hij
    omega
  rw [predictionCoefficient_append_eq_sub_of_no_pairs 3 d _ hpair] at hcross
  exact hcross

/-- All lowered cofactors lie in the contraction range established using
the first two retained forms. -/
theorem planePair_ordinary_contraction_range {s m t : ℕ}
    (d : Fin 2 → ℕ) (e : Fin (s+2) → ℕ) (hm : m < s+2) (hretain : 2 ≤ m)
    (hdorder : d 0 ≤ d 1) (hde : d 1 ≤ e 0) (he : Monotone e)
    (ht : ciSectionSocle (d 0) (d 1) ≤ t) (hact : ∀ i, e i < t)
    (hmiddle : 2*t+4 ≤ d 0+d 1+e 0+e 1) :
    let q := t-e ⟨m, hm⟩
    let y₀ := t-e 0
    let y₁ := t-e 1
    0 < t+1-ciSectionSocle (d 0) (d 1) ∧ 2*q ≤ t ∧
      q ≤ y₀ ∧ q ≤ t-y₀ ∧ q ≤ y₁ ∧ q ≤ t-y₁ ∧
      ∀ j : Fin (s+2-m), t-planeTailDegrees e hm.le j ≤ q := by
  have h01 : (0 : Fin (s+2)) < 1 := by
    change 0 % (s+2) < 1 % (s+2)
    rw [Nat.zero_mod, Nat.mod_eq_of_lt (by omega : 1 < s+2)]
    decide
  have hpairs := planePair_ordinary_tail_degree_sum d e hdorder hde he hmiddle
  have ⟨h₀, h₁, h₀', h₁'⟩ := planePair_ordinary_tail_cofactor_bound e he (hpairs 0 1 h01)
    ⟨m, hm⟩ hretain
  dsimp only
  have h₀deg := hact 0
  have h₁deg := hact 1
  refine ⟨by omega, by omega, h₀, by omega, h₁, by omega, ?_⟩
  exact planeTail_cofactor_le_at_split hm he t

/-- The ordinary section volume inequality supplies the preceding signed
bound for the same cutoff used in the retained plane deformation. -/
theorem planePair_ordinary_upper_of_rank {s m t : ℕ}
    (d : Fin 2 → ℕ) (e : Fin (s+2) → ℕ) (hm : m < s+2) (htwo : 2 ≤ t)
    (hd : ∀ i, 2 ≤ d i) (hdorder : d 0 ≤ d 1) (hde : d 1 ≤ e 0)
    (he : Monotone e) (ht : ciSectionSocle (d 0) (d 1) ≤ t)
    (hact : ∀ i, e i < t) (hmiddle : 2*t+4 ≤ d 0+d 1+e 0+e 1)
    (hprior : ∀ w < t, 0 < predictionCoefficient 4 (Fin.append d e) w)
    (hind : SmallerDegreeFormula (Fin.append d e)) (hdefect : NegativePlaneDefect d e hm t)
    (hrank : PlaneRankAt d e hm.le htwo hact) :
    genericHilbertFunction 4 (Fin.append d e) t ≤ predictedHilbertFunction 4 (Fin.append d e) t := by
  have he' (i : Fin (s+2)) : 2 ≤ e i :=
    (hd 1).trans (hde.trans (he (Fin.zero_le i)))
  have hretain := planePair_retained_count_of_defect d e hm hd hdorder hde he ht hact hmiddle hdefect
  have hprev := (planePair_ordinary_lowered_bounds d e hd hdorder hde he t ht hact hmiddle
    hm hretain hdefect.2.1).2 hdefect.2.2.2
  exact planeDefect_upper_of_split_rank d e (by decide) hm htwo
    (fun i => (by decide : 0 < 2).trans_le (hd i)) he' hact
    (planePair_ordinary_tail_degree_sum d e hdorder hde he hmiddle)
    hprior hind hdefect hprev.le hrank

end FrobergFourMixed

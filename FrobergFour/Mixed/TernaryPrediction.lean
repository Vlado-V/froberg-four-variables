module

public import FrobergFour.Mixed.AppendForm
public import FrobergFour.Mixed.GenericHilbert

/-! Turning maximal-rank adjoining into the positive-truncated prediction. -/

@[expose] public section

namespace FrobergFourMixed

/-- If the new Hilbert function obeys the maximal-rank difference and a zero
persists, the result is exactly the positive truncation of the multiplied
signed series. -/
theorem prediction_append_of_maximalRank {n r a : ℕ} {d : Fin r → ℕ} (ha : 0 < a)
    (H : ℕ → ℕ)
    (hrec : ∀ t, H t = predictedHilbertFunction n d t -
      if a ≤ t then predictedHilbertFunction n d (t - a) else 0)
    (hzero : ∀ s t, s ≤ t → H s = 0 → H t = 0) :
    ∀ t, H t = predictedHilbertFunction n (appendDegrees d a) t := by
  classical
  intro t
  let G := predictionCoefficient n d
  let F := predictionCoefficient n (appendDegrees d a)
  have hF (v : ℕ) : F v = G v - if a ≤ v then G (v - a) else 0 :=
    predictionCoefficient_append n d a v
  change H t = positiveTruncation F t
  by_cases hbad : ∃ u ≤ t, G u ≤ 0
  · have he : ∃ u, G u ≤ 0 := by obtain ⟨u, _, hu⟩ := hbad; exact ⟨u, hu⟩
    let e := Nat.find he
    have heG : G e ≤ 0 := Nat.find_spec he
    have het : e ≤ t := by
      obtain ⟨u, hut, hu⟩ := hbad
      exact (Nat.find_min' he hu).trans hut
    have heF : F e ≤ 0 := by
      rw [hF]
      by_cases hae : a ≤ e
      · rw [ite_eq_left hae]
        have hg : 0 < G (e - a) := by
          by_contra! h
          have hle := Nat.find_min' he h
          change e ≤ e - a at hle
          omega
        omega
      · rw [ite_eq_right hae, sub_zero]
        exact heG
    have hH : H t = 0 := by
      rw [hrec]
      have hp : predictedHilbertFunction n d t = 0 :=
        positiveTruncation_zero_of_nonpositive het heG
      rw [hp, Nat.zero_sub]
    rw [hH, positiveTruncation_zero_of_nonpositive het heF]
  · push Not at hbad
    have hOld (v : ℕ) (hv : v ≤ t) : predictedHilbertFunction n d v = (G v).toNat := by
      apply ite_eq_left (α := ℕ)
      intro u hu
      exact hbad u ((Nat.lt_succ_iff.mp (Finset.mem_range.mp hu)).trans hv)
    have hNew (v : ℕ) (hv : v ≤ t) : H v = (F v).toNat := by
      rw [hrec, hF, hOld v hv]
      by_cases hav : a ≤ v
      · rw [ite_eq_left hav, ite_eq_left hav, hOld (v - a) (by omega)]
        have hG := hbad v hv
        have hG' := hbad (v - a) (by omega)
        omega
      · rw [ite_eq_right hav, ite_eq_right hav, Nat.sub_zero, sub_zero]
    by_cases hstop : ∃ v ≤ t, F v ≤ 0
    · obtain ⟨v, hvt, hv⟩ := hstop
      have hz : H v = 0 := (hNew v hvt).trans (Int.toNat_eq_zero.mpr hv)
      rw [hzero v t hvt hz, positiveTruncation_zero_of_nonpositive hvt hv]
    · push Not at hstop
      rw [hNew t le_rfl]
      symm
      apply ite_eq_left (α := ℕ)
      intro u hu
      exact hstop u (Nat.lt_succ_iff.mp (Finset.mem_range.mp hu))

end FrobergFourMixed

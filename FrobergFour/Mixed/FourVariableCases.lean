module

public import FrobergFour.Mixed.FourVariableReduction
public import FrobergFour.Mixed.TernaryTheorem

/-! Unconditional four-variable cases using the verified ternary theorem. -/

@[expose] public section

noncomputable section

namespace FrobergFourMixed

open FrobergFour.Mixed.Ternary

universe u

/-- One linear equation gives the four-variable prediction, with any number
of additional generators, any positive degrees, and one open for all grades. -/
theorem rationalGenericHilbertAll_with_linear {r : ℕ} (d : Fin r → ℕ)
    (hd : ∀ i, 0 < d i) (hlin : ∃ i, d i = 1) : RationalGenericHilbertAll.{u} 4 d := by
  classical
  by_cases hsmall : r ≤ 4
  · exact rationalGenericHilbertAll_le_four_by_regularity hsmall d hd
  obtain ⟨i, hi⟩ := hlin
  cases r with
  | zero => exact Fin.elim0 i
  | succ s =>
    let σ := Equiv.swap (0 : Fin (s+1)) i
    let e := d ∘ σ
    have he : e 0 = 1 := by simp [e, σ, hi]
    have hcons : Fin.cons 1 (Fin.tail e) = e := by simpa only [he] using Fin.cons_self_tail e
    have hupper (v : ℕ) : genericHilbertFunction 4 e v ≤ predictedHilbertFunction 4 e v := by
      rw [← hcons]
      exact genericHilbertFunction_cons_one_le_prediction (Fin.tail e) v
        (genericHilbertFunction_ternary _ (fun j => hd (σ j.succ)) v)
    have hr : 4 ≤ s+1 := by omega
    have hAll := rationalGenericHilbertAll_of_two_signed_bounds.{u}
      (n := 3) (by decide : 0 < 3) e (fun j => hd (σ j)) hr
      (fun _ => genericHilbertFunction_ternary)
      (by
        have h := hupper (firstNonpositive hr e - 1)
        rw [prediction_eq_toNat_of_priorPositive] at h
        · exact h
        · intro w hw
          apply predictionCoefficient_pos_of_lt_firstNonpositive hr e
          omega)
      (by
        have h := hupper (firstNonpositive hr e)
        rw [prediction_eq_toNat_of_priorPositive] at h
        · exact h
        · exact fun w hw => predictionCoefficient_pos_of_lt_firstNonpositive hr e hw)
    have h := rationalGenericHilbertAll_reindex e σ.symm hAll
    have hback : e ∘ σ.symm = d := by funext j; simp [e]
    rwa [hback] at h

end FrobergFourMixed

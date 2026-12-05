module

public import FrobergFour.Mixed.Statement
public import Mathlib.Algebra.BigOperators.Fin

/-! Appending a homogeneous equation multiplies the signed prediction by
`1 - X ^ k` and adjoins the new polynomial to the ideal of the earlier equations. -/

@[expose] public section

noncomputable section

open scoped BigOperators

namespace FrobergFourMixed

variable {n r : ℕ}

/-- The degree vector obtained by appending one degree. -/
def appendDegrees (d : Fin r → ℕ) (k : ℕ) : Fin (r + 1) → ℕ :=
  Fin.lastCases k d

@[simp]
theorem appendDegrees_last (d : Fin r → ℕ) (k : ℕ) :
    appendDegrees d k (Fin.last r) = k := by
  simp [appendDegrees]

@[simp]
theorem appendDegrees_castSucc (d : Fin r → ℕ) (k : ℕ) (i : Fin r) :
    appendDegrees d k i.castSucc = d i := by
  simp [appendDegrees]

theorem predictionSeries_append (n : ℕ) (d : Fin r → ℕ) (k : ℕ) :
    predictionSeries n (appendDegrees d k) =
      predictionSeries n d * (1 - PowerSeries.X ^ k) := by
  unfold predictionSeries
  rw [Fin.prod_univ_castSucc, appendDegrees_last]
  simp only [appendDegrees_castSucc]
  ac_rfl

theorem predictionCoefficient_append (n : ℕ) (d : Fin r → ℕ) (k t : ℕ) :
    predictionCoefficient n (appendDegrees d k) t = predictionCoefficient n d t -
      if k ≤ t then predictionCoefficient n d (t - k) else 0 := by
  unfold predictionCoefficient
  rw [predictionSeries_append, mul_sub, mul_one, map_sub, PowerSeries.coeff_mul_X_pow']

variable {K : Type*} [Field K] {d : Fin r → ℕ} {k : ℕ}

/-- The actual tuple with one new form at its end. -/
def appendForms (f : (i : Fin r) → Forms K n (d i)) (g : Forms K n k)
    (i : Fin (r + 1)) : Forms K n (appendDegrees d k i) :=
  ⟨Fin.lastCases g.val (fun j => (f j).val) i, by
    induction i using Fin.lastCases with
    | last => simp
    | cast i => simp⟩

@[simp]
theorem appendForms_val_last (f : (i : Fin r) → Forms K n (d i)) (g : Forms K n k) :
    (appendForms f g (Fin.last r)).val = g.val := by
  simp [appendForms]

@[simp]
theorem appendForms_val_castSucc (f : (i : Fin r) → Forms K n (d i)) (g : Forms K n k) (i : Fin r) :
    (appendForms f g i.castSucc).val = (f i).val := by
  simp [appendForms]

theorem degreeIdeal_appendForms (f : (i : Fin r) → Forms K n (d i)) (g : Forms K n k) :
    degreeIdeal K n (appendDegrees d k) (appendForms f g) =
      Ideal.span {g.val} ⊔ degreeIdeal K n d f := by
  unfold degreeIdeal
  rw [← Ideal.span_union]
  congr 1
  ext p
  constructor
  · rintro ⟨i, rfl⟩
    induction i using Fin.lastCases with
    | last => exact Or.inl (by simp)
    | cast i => exact Or.inr ⟨i, by simp⟩
  · intro h
    rcases h with h | ⟨i, rfl⟩
    · have hp : p = g.val := h
      subst p
      exact ⟨Fin.last r, appendForms_val_last f g⟩
    · exact ⟨i.castSucc, appendForms_val_castSucc f g i⟩

end FrobergFourMixed

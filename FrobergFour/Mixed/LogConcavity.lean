module

public import FrobergFour.Mixed.PredictionCutoff
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! The order-two Toeplitz minor inequalities behind the monotone ratios of
complete-intersection Hilbert functions. -/

@[expose] public section

noncomputable section

open scoped BigOperators

namespace FrobergFourMixed

/-- A matrix indexed in increasing order has nonnegative (2\times2) minors. -/
def NonnegativeTwoMinors {α β : Type*} [LT α] [LT β] (A : Matrix α β ℤ) : Prop :=
  ∀ i₁ i₂, i₁ < i₂ → ∀ j₁ j₂, j₁ < j₂ →
    A i₁ j₂ * A i₂ j₁ ≤ A i₁ j₁ * A i₂ j₂

theorem nonnegativeTwoMinors_mul {α β γ : Type*} [LT α] [LinearOrder β] [LT γ] [Fintype β]
    {A : Matrix α β ℤ} {B : Matrix β γ ℤ}
    (hA : NonnegativeTwoMinors A) (hB : NonnegativeTwoMinors B) :
    NonnegativeTwoMinors (A * B) := by
  classical
  intro i₁ i₂ hi j₁ j₂ hj
  let a := fun k : β => A i₁ k
  let b := fun k : β => A i₂ k
  let c := fun k : β => B k j₁
  let d := fun k : β => B k j₂
  let detA := fun k l => a k * b l - a l * b k
  let detB := fun k l => c k * d l - c l * d k
  have hnonneg : 0 ≤ ∑ k, ∑ l, detA k l * detB k l := by
    apply Finset.sum_nonneg
    intro k _
    apply Finset.sum_nonneg
    intro l _
    rcases lt_trichotomy k l with hkl | rfl | hlk
    · exact mul_nonneg (sub_nonneg.mpr (hA _ _ hi _ _ hkl))
        (sub_nonneg.mpr (by simpa only [c, d, mul_comm] using hB _ _ hkl _ _ hj))
    · simp [detA, detB]
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hA _ _ hi _ _ hlk))
        (sub_nonpos.mpr (by simpa only [c, d, mul_comm] using hB _ _ hlk _ _ hj))
  rw [Matrix.mul_apply, Matrix.mul_apply, Matrix.mul_apply, Matrix.mul_apply]
  change (∑ k, a k * d k) * (∑ k, b k * c k) ≤ (∑ k, a k * c k) * (∑ k, b k * d k)
  have hsum :
      (∑ k, ∑ l, detA k l * detB k l) =
        2 * ((∑ k, a k * c k) * (∑ k, b k * d k) -
          (∑ k, a k * d k) * (∑ k, b k * c k)) := by
    calc
      _ = ∑ k, ∑ l, ((a k * c k) * (b l * d l) - (a k * d k) * (b l * c l) -
          (b k * c k) * (a l * d l) + (b k * d k) * (a l * c l)) := by
        apply Finset.sum_congr rfl
        intro k _
        apply Finset.sum_congr rfl
        intro l _
        dsimp only [detA, detB]
        ring
      _ = _ := by
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul_sum]
        ring
  rw [hsum] at hnonneg
  linarith only [hnonneg]

/-- Finite lower-triangular Toeplitz matrix of power series coefficients. -/
def seriesMatrix (N : ℕ) (p : PowerSeries ℤ) : Matrix (Fin N) (Fin N) ℤ :=
  fun i j => if j ≤ i then PowerSeries.coeff (i.val - j.val) p else 0

theorem seriesMatrix_entry (N : ℕ) (p : PowerSeries ℤ) {i j : Fin N} (h : j ≤ i) :
    seriesMatrix N p i j = PowerSeries.coeff (i.val - j.val) p :=
  ite_eq_left h

theorem seriesMatrix_entry_zero (N : ℕ) (p : PowerSeries ℤ) {i j : Fin N} (h : i < j) :
    seriesMatrix N p i j = 0 :=
  ite_eq_right (not_le_of_gt h)

theorem seriesMatrix_mul (N : ℕ) (p q : PowerSeries ℤ) :
    seriesMatrix N (p * q) = seriesMatrix N p * seriesMatrix N q := by
  classical
  ext i j
  by_cases hji : j ≤ i
  · symm
    rw [seriesMatrix_entry _ _ hji, PowerSeries.coeff_mul, Matrix.mul_apply]
    rw [← Finset.sum_filter_add_sum_filter_not (p := fun k : Fin N => j ≤ k ∧ k ≤ i)]
    rw [show (∑ k ∈ Finset.univ.filter (fun k : Fin N => ¬ (j ≤ k ∧ k ≤ i)),
        seriesMatrix N p i k * seriesMatrix N q k j) = 0 by
      apply Finset.sum_eq_zero
      intro k hk
      have h := (Finset.mem_filter.mp hk).2
      by_cases hik : k ≤ i
      · have hjk : k < j := lt_of_not_ge (fun hjk => h ⟨hjk, hik⟩)
        rw [seriesMatrix_entry_zero _ _ hjk, mul_zero]
      · rw [seriesMatrix_entry_zero _ _ (lt_of_not_ge hik), zero_mul], add_zero]
    apply Finset.sum_bij (fun k _ => (i.val - k.val, k.val - j.val))
    · intro k hk
      have hh := (Finset.mem_filter.mp hk).2
      apply Finset.mem_antidiagonal.mpr
      change j.val ≤ k.val ∧ k.val ≤ i.val at hh
      omega
    · intro k hk l hl h
      have hk' : j.val ≤ k.val := (Finset.mem_filter.mp hk).2.1
      have hl' : j.val ≤ l.val := (Finset.mem_filter.mp hl).2.1
      have hs := congrArg Prod.snd h
      change k.val - j.val = l.val - j.val at hs
      exact Fin.ext (by omega)
    · intro a ha
      have hs := Finset.mem_antidiagonal.mp ha
      have hj : j.val ≤ i.val := hji
      let k : Fin N := ⟨j.val + a.2, by have := i.isLt; omega⟩
      refine ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · change j.val ≤ j.val + a.2 ∧ j.val + a.2 ≤ i.val
        omega
      · apply Prod.ext <;> dsimp [k] <;> omega
    · intro k hk
      have hh := (Finset.mem_filter.mp hk).2
      rw [seriesMatrix_entry _ _ hh.2, seriesMatrix_entry _ _ hh.1]
  · rw [seriesMatrix_entry_zero _ _ (lt_of_not_ge hji), Matrix.mul_apply]
    symm
    apply Finset.sum_eq_zero
    intro k _
    by_cases hik : k ≤ i
    · have hjk : k < j := lt_of_not_ge (fun hjk => hji (hjk.trans hik))
      rw [seriesMatrix_entry_zero _ _ hjk, mul_zero]
    · rw [seriesMatrix_entry_zero _ _ (lt_of_not_ge hik), zero_mul]

theorem geometricPolynomial_coefficient (d t : ℕ) :
    PowerSeries.coeff t (geometricPolynomial d : PowerSeries ℤ) =
      if t < d then 1 else 0 := by
  classical
  rw [Polynomial.coeff_coe]
  simp only [geometricPolynomial, Polynomial.finsetSum_coeff, Polynomial.coeff_X_pow]
  simp [Finset.mem_range]

theorem seriesMatrix_geometric (N d : ℕ) :
    seriesMatrix N (geometricPolynomial d : PowerSeries ℤ) =
      fun i j => if j ≤ i ∧ i.val < j.val + d then 1 else 0 := by
  ext i j
  by_cases h : j ≤ i
  · rw [seriesMatrix_entry _ _ h, geometricPolynomial_coefficient]
    have h' : j.val ≤ i.val := h
    simp only [h, true_and]
    simp only [show (i.val - j.val < d) ↔ i.val < j.val + d by omega]
  · rw [seriesMatrix_entry_zero _ _ (lt_of_not_ge h)]
    simp [h]

theorem nonnegativeTwoMinors_geometric (N d : ℕ) :
    NonnegativeTwoMinors (seriesMatrix N (geometricPolynomial d : PowerSeries ℤ)) := by
  rw [seriesMatrix_geometric]
  intro i₁ i₂ hi j₁ j₂ hj
  by_cases h₁₂ : j₂ ≤ i₁ ∧ i₁.val < j₂.val + d
  · by_cases h₂₁ : j₁ ≤ i₂ ∧ i₂.val < j₁.val + d
    · have hi' : i₁.val < i₂.val := hi
      have hj' : j₁.val < j₂.val := hj
      have h₁₁ : j₁ ≤ i₁ ∧ i₁.val < j₁.val + d :=
        ⟨hj.le.trans h₁₂.1, by omega⟩
      have h₂₂ : j₂ ≤ i₂ ∧ i₂.val < j₂.val + d :=
        ⟨h₁₂.1.trans hi.le, by omega⟩
      simp [h₁₁, h₁₂, h₂₁, h₂₂]
    · simp [h₂₁]
      split_ifs <;> decide
  · simp [h₁₂]
    split_ifs <;> decide

/-- Nonnegative Toeplitz minors compare any shifted coefficient ratios
without dividing by a possibly vanishing coefficient. -/
theorem shifted_coefficient_cross_mul {N : ℕ} {p : PowerSeries ℤ}
    (hminor : NonnegativeTwoMinors (seriesMatrix N p)) {u v e : ℕ}
    (huv : u ≤ v) (hv : v < N) (he : e ≤ u) :
    PowerSeries.coeff (u - e) p * PowerSeries.coeff v p ≤
      PowerSeries.coeff u p * PowerSeries.coeff (v - e) p := by
  rcases huv.eq_or_lt with rfl | huv
  · exact le_of_eq (mul_comm _ _)
  rcases e.eq_zero_or_pos with rfl | he'
  · rfl
  let u' : Fin N := ⟨u, huv.trans hv⟩
  let v' : Fin N := ⟨v, hv⟩
  let e' : Fin N := ⟨e, he.trans_lt (huv.trans hv)⟩
  let z : Fin N := ⟨0, Nat.zero_le u |>.trans_lt (huv.trans hv)⟩
  have h := hminor u' v' huv z e' he'
  rw [seriesMatrix_entry _ _ (show e' ≤ u' from he),
    seriesMatrix_entry _ _ (show z ≤ v' from Nat.zero_le v),
    seriesMatrix_entry _ _ (show z ≤ u' from Nat.zero_le u),
    seriesMatrix_entry _ _ (show e' ≤ v' from he.trans huv.le)] at h
  exact h


/-- Separate the complete-intersection factors from the free variables. -/
theorem predictionSeries_eq_geometric_product {n r : ℕ} (hr : r ≤ n) (d : Fin r → ℕ) :
    predictionSeries n d =
      (∏ i, (geometricPolynomial (d i) : PowerSeries ℤ)) *
        (PowerSeries.invOneSubPow ℤ (n - r)).val := by
  have hgeom (i : Fin r) : (1 : PowerSeries ℤ) - PowerSeries.X ^ d i =
      (geometricPolynomial (d i) : PowerSeries ℤ) * (1 - PowerSeries.X) := by
    change _ = Polynomial.coeToPowerSeries.ringHom _ * _
    simp only [geometricPolynomial, map_sum, map_pow,
      Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_X]
    exact (geom_sum_mul_neg PowerSeries.X (d i)).symm
  have hcancel := PowerSeries.one_sub_pow_mul_invOneSubPow_val_add_eq_invOneSubPow_val ℤ (n - r) r
  rw [Nat.sub_add_cancel hr] at hcancel
  simp only [predictionSeries, hgeom, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, mul_assoc, hcancel]

private theorem nonnegativeTwoMinors_one (N : ℕ) :
    NonnegativeTwoMinors (seriesMatrix N 1) := by
  have h : geometricPolynomial 1 = 1 := by simp [geometricPolynomial]
  simpa [h] using nonnegativeTwoMinors_geometric N 1

private theorem nonnegativeTwoMinors_invOneSubPow (N k : ℕ) :
    NonnegativeTwoMinors (seriesMatrix N (PowerSeries.invOneSubPow ℤ k).val) := by
  have h₁ : seriesMatrix N (PowerSeries.invOneSubPow ℤ 1).val =
      seriesMatrix N (geometricPolynomial N : PowerSeries ℤ) := by
    ext i j
    by_cases h : j ≤ i
    · rw [seriesMatrix_entry _ _ h, seriesMatrix_entry _ _ h, geometricPolynomial_coefficient,
        PowerSeries.invOneSubPow_val_succ_eq_mk_add_choose ℤ 0, PowerSeries.coeff_mk]
      have hl : i.val - j.val < N := (Nat.sub_le _ _).trans_lt i.isLt
      simp [hl]
    · rw [seriesMatrix_entry_zero _ _ (lt_of_not_ge h),
        seriesMatrix_entry_zero _ _ (lt_of_not_ge h)]
  induction k with
  | zero => simpa [PowerSeries.invOneSubPow_zero] using nonnegativeTwoMinors_one N
  | succ k ih =>
    rw [PowerSeries.invOneSubPow_add, Units.val_mul, seriesMatrix_mul, h₁]
    exact nonnegativeTwoMinors_mul ih (nonnegativeTwoMinors_geometric N N)

/-- All ordered two-by-two minors of the coefficient Toeplitz matrix of a
complete-intersection Hilbert series are nonnegative. -/
theorem nonnegativeTwoMinors_predictionSeries {n r : ℕ} (hr : r ≤ n)
    (d : Fin r → ℕ) (N : ℕ) : NonnegativeTwoMinors (seriesMatrix N (predictionSeries n d)) := by
  classical
  rw [predictionSeries_eq_geometric_product hr, seriesMatrix_mul]
  apply nonnegativeTwoMinors_mul
  · generalize (Finset.univ : Finset (Fin r)) = s
    induction s using Finset.induction_on with
    | empty => simpa using nonnegativeTwoMinors_one N
    | @insert i s hi ih =>
      rw [Finset.prod_insert hi, seriesMatrix_mul]
      exact nonnegativeTwoMinors_mul (nonnegativeTwoMinors_geometric N (d i)) ih
  · exact nonnegativeTwoMinors_invOneSubPow _ _

theorem predictionCoefficient_shifted_cross_mul {n r : ℕ} (hr : r ≤ n) (d : Fin r → ℕ)
    {u v e : ℕ} (huv : u ≤ v) (he : e ≤ u) :
    predictionCoefficient n d (u - e) * predictionCoefficient n d v ≤
      predictionCoefficient n d u * predictionCoefficient n d (v - e) :=
  shifted_coefficient_cross_mul (nonnegativeTwoMinors_predictionSeries hr d (v + 1))
    huv (Nat.lt_succ_self _) he

end FrobergFourMixed

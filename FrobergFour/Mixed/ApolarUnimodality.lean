module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Int.Basic
public import Mathlib.Tactic.Ring

/-! First-half monotonicity for the Hilbert function given by a codimension-three
Gorenstein Pfaffian presentation. The matching assumption is supplied by a
nonzero term of the Pfaffian obtained by omitting a generator of least degree. -/

@[expose] public section

open scoped BigOperators

namespace FrobergFour.Mixed

/-- The contribution of one doubled Pfaffian weight to twice the difference
between generator and relation terms. -/
def pfaffianContribution (v w : ℤ) : ℤ :=
  max (w - v) 0 - max (-w - v) 0

private theorem pfaffianContribution_pair_le {v w w' : ℤ} (hv : 0 ≤ v) (h : 0 ≤ w + w') :
    pfaffianContribution v w + pfaffianContribution v w' ≤ w + w' := by
  unfold pfaffianContribution
  omega

private theorem pfaffianContribution_nonpos_of_le {v w : ℤ} (h : w ≤ v) :
    pfaffianContribution v w ≤ 0 := by
  unfold pfaffianContribution
  omega

/-- The matching on the remaining weights controls the sum of the generator
contributions, with the maximal unpaired weight providing the endpoint term. -/
theorem pfaffianContribution_sum_le {ι : Type*} [Fintype ι]
    (θ v w₀ : ℤ) (w₁ w₂ : ι → ℤ) (hv : 0 ≤ v) (hz : v ≤ θ)
    (hbalance : w₀ + ∑ i, (w₁ i + w₂ i) = θ)
    (hmax₁ : ∀ i, w₁ i ≤ w₀) (hmax₂ : ∀ i, w₂ i ≤ w₀)
    (hpair : ∀ i, 0 ≤ w₁ i + w₂ i) :
    pfaffianContribution v w₀ +
        ∑ i, (pfaffianContribution v (w₁ i) + pfaffianContribution v (w₂ i)) ≤ θ - v := by
  by_cases hpivot : v ≤ w₀
  · have hw₀ : pfaffianContribution v w₀ = w₀ - v := by
      unfold pfaffianContribution
      omega
    have hsum : ∑ i, (pfaffianContribution v (w₁ i) + pfaffianContribution v (w₂ i)) ≤
        ∑ i, (w₁ i + w₂ i) :=
      Finset.sum_le_sum fun i _ => pfaffianContribution_pair_le hv (hpair i)
    rw [hw₀]
    omega
  · have hw₀ := pfaffianContribution_nonpos_of_le (le_of_not_ge hpivot)
    have hsum : ∑ i, (pfaffianContribution v (w₁ i) + pfaffianContribution v (w₂ i)) ≤ 0 := by
      apply Finset.sum_nonpos
      intro i _
      exact add_nonpos (pfaffianContribution_nonpos_of_le ((hmax₁ i).trans (le_of_not_ge hpivot)))
        (pfaffianContribution_nonpos_of_le ((hmax₂ i).trans (le_of_not_ge hpivot)))
    omega

/-- The difference between the degree-`t` and degree-`t-1` contributions of
a generator and its dual relation. -/
def pfaffianShiftDifference (θ t d : ℤ) : ℤ :=
  max (t + 1 - d) 0 - max (t + 1 - (θ - d)) 0

private theorem twice_pfaffianShiftDifference (θ t d : ℤ) :
    2 * pfaffianShiftDifference θ t d = pfaffianContribution (θ - 2 * (t + 1)) (θ - 2 * d) := by
  unfold pfaffianShiftDifference pfaffianContribution
  omega

/-- The arithmetic of the first difference in the Pfaffian Hilbert formula.
The relation degrees are `θ - d`. The shifts `d₁ i` and `d₂ i` are paired by
the alternating presentation, and `d₀` is the least generator degree. -/
theorem pfaffian_firstDifference_nonnegative {ι : Type*} [Fintype ι]
    (θ t d₀ : ℤ) (d₁ d₂ : ι → ℤ) (ht : -1 ≤ t) (hθ : 2 * (t + 1) ≤ θ)
    (hbalance : d₀ + ∑ i, (d₁ i + d₂ i) = (Fintype.card ι : ℤ) * θ)
    (hmin₁ : ∀ i, d₀ ≤ d₁ i) (hmin₂ : ∀ i, d₀ ≤ d₂ i)
    (hpair : ∀ i, d₁ i + d₂ i ≤ θ) :
    0 ≤ t + 1 - pfaffianShiftDifference θ t d₀ -
      ∑ i, (pfaffianShiftDifference θ t (d₁ i) + pfaffianShiftDifference θ t (d₂ i)) := by
  let v := θ - 2 * (t + 1)
  let w₀ := θ - 2 * d₀
  let w₁ := fun i => θ - 2 * d₁ i
  let w₂ := fun i => θ - 2 * d₂ i
  have hw : w₀ + ∑ i, (w₁ i + w₂ i) = θ := by
    change θ - 2 * d₀ + ∑ i, ((θ - 2 * d₁ i) + (θ - 2 * d₂ i)) = θ
    have hsum : ∑ i, ((θ - 2 * d₁ i) + (θ - 2 * d₂ i)) =
        ∑ i, (2 * θ - 2 * (d₁ i + d₂ i)) := by
      apply Finset.sum_congr rfl
      intro i _
      ring
    rw [hsum, Finset.sum_sub_distrib,
      ← Finset.mul_sum Finset.univ (fun i => d₁ i + d₂ i) (2 : ℤ), Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul]
    rw [show (Fintype.card ι : ℤ) * (2 * θ) = 2 * ((Fintype.card ι : ℤ) * θ) by ring]
    omega
  have hc := pfaffianContribution_sum_le θ v w₀ w₁ w₂ (by dsimp [v]; omega)
    (by dsimp [v]; omega) hw
    (fun i => by dsimp [w₀, w₁]; have := hmin₁ i; omega)
    (fun i => by dsimp [w₀, w₂]; have := hmin₂ i; omega)
    (fun i => by dsimp [w₁, w₂]; have := hpair i; omega)
  dsimp only [v, w₀, w₁, w₂] at hc
  simp only [← twice_pfaffianShiftDifference, ← mul_add, ← Finset.mul_sum] at hc
  omega

/-- Twice the Hilbert function of a polynomial ring in three variables, with
the usual convention of zero in negative degrees. -/
def twiceTernaryHilbert (t : ℤ) : ℤ := max (t + 1) 0 * max (t + 2) 0

theorem twiceTernaryHilbert_firstDifference (t : ℤ) :
    twiceTernaryHilbert t - twiceTernaryHilbert (t - 1) = 2 * max (t + 1) 0 := by
  unfold twiceTernaryHilbert
  rw [show t - 1 + 1 = t by omega, show t - 1 + 2 = t + 1 by omega]
  by_cases ht : 0 ≤ t
  · rw [max_eq_left ht, max_eq_left (by omega : 0 ≤ t + 1),
      max_eq_left (by omega : 0 ≤ t + 2)]
    ring
  · simp [max_eq_right (by omega : t ≤ 0), max_eq_right (by omega : t + 1 ≤ 0)]

private theorem twiceTernaryHilbert_shift_firstDifference (t d : ℤ) :
    twiceTernaryHilbert (t - d) - twiceTernaryHilbert (t - 1 - d) =
      2 * max (t + 1 - d) 0 := by
  simpa only [show t - d - 1 = t - 1 - d by omega, show t - d + 1 = t + 1 - d by omega] using
    twiceTernaryHilbert_firstDifference (t - d)

/-- Twice the generator contribution minus the corresponding relation contribution. -/
def twicePfaffianShift (θ t d : ℤ) : ℤ :=
  twiceTernaryHilbert (t - d) - twiceTernaryHilbert (t - (θ - d))

private theorem twicePfaffianShift_firstDifference (θ t d : ℤ) :
    twicePfaffianShift θ t d - twicePfaffianShift θ (t - 1) d =
      2 * pfaffianShiftDifference θ t d := by
  unfold twicePfaffianShift pfaffianShiftDifference
  have ha := twiceTernaryHilbert_shift_firstDifference t d
  have hb := twiceTernaryHilbert_shift_firstDifference t (θ - d)
  omega

/-- Twice the Hilbert function from the self-dual length-three Pfaffian resolution. -/
def twicePfaffianHilbert {ι : Type*} [Fintype ι]
    (θ t d₀ : ℤ) (d₁ d₂ : ι → ℤ) : ℤ :=
  twiceTernaryHilbert t - twicePfaffianShift θ t d₀ -
    ∑ i, (twicePfaffianShift θ t (d₁ i) + twicePfaffianShift θ t (d₂ i)) -
    twiceTernaryHilbert (t - θ)

/-- First-half monotonicity once the Pfaffian resolution and its matching are given. -/
theorem twicePfaffianHilbert_first_half_mono {ι : Type*} [Fintype ι]
    (θ t d₀ : ℤ) (d₁ d₂ : ι → ℤ) (ht : -1 ≤ t) (hθ : 2 * (t + 1) ≤ θ)
    (hbalance : d₀ + ∑ i, (d₁ i + d₂ i) = (Fintype.card ι : ℤ) * θ)
    (hmin₁ : ∀ i, d₀ ≤ d₁ i) (hmin₂ : ∀ i, d₀ ≤ d₂ i)
    (hpair : ∀ i, d₁ i + d₂ i ≤ θ) :
    twicePfaffianHilbert θ (t - 1) d₀ d₁ d₂ ≤ twicePfaffianHilbert θ t d₀ d₁ d₂ := by
  have ha := twiceTernaryHilbert_firstDifference t
  rw [max_eq_left (by omega : 0 ≤ t + 1)] at ha
  have hθlast := twiceTernaryHilbert_shift_firstDifference t θ
  simp only [max_eq_right (by omega : t + 1 - θ ≤ 0), mul_zero] at hθlast
  have h₀ := twicePfaffianShift_firstDifference θ t d₀
  have hsum :
      (∑ i, (twicePfaffianShift θ t (d₁ i) + twicePfaffianShift θ t (d₂ i))) -
        (∑ i, (twicePfaffianShift θ (t - 1) (d₁ i) + twicePfaffianShift θ (t - 1) (d₂ i))) =
      2 * ∑ i, (pfaffianShiftDifference θ t (d₁ i) + pfaffianShiftDifference θ t (d₂ i)) := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    have h₁ := twicePfaffianShift_firstDifference θ t (d₁ i)
    have h₂ := twicePfaffianShift_firstDifference θ t (d₂ i)
    omega
  have hm := pfaffian_firstDifference_nonnegative θ t d₀ d₁ d₂ ht hθ hbalance hmin₁ hmin₂ hpair
  unfold twicePfaffianHilbert
  omega

end FrobergFour.Mixed

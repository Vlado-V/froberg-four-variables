module

public import FrobergFour.Mixed.RankThreeShifts
import Mathlib.Data.Fintype.BigOperators

/-! Finite-indexed shifts for the rectangular presentation and its dual. -/

@[expose] public section

open scoped BigOperators

namespace FrobergFourMixed.RankThree

/-- Package the natural-index budgets of Lemma 4.2 for the matrix indexed by
`Fin b` and `Fin (b + 3)`. The last condition is the low-degree bound on the
coefficients of evaluated rows used to identify Koszul boundaries. -/
theorem Shifts.finite_presentation {d : ℕ → ℕ} {h t : ℕ}
    (layout : Shifts d h t) (ht : 3 ≤ t) (hmin : ∀ i < h, 2 ≤ d i)
    (hlo : ∀ i < h, d i ≤ (t + 1)/2)
    (hord : ∀ ⦃i j⦄, i ≤ j → j < h → d i ≤ d j) :
    let p := (t + 1)/2
    let n := p + 1
    let c := n - lowWeight d h n
    let b := h + c - 3
    let e : Fin (b + 3) → ℕ := fun i => augmentedDegree d h p i.val
    b + 3 = h + c ∧
    (∀ i, 2 ≤ e i ∧ e i ≤ p) ∧ Monotone e ∧
    ∃ s : Fin b → ℕ,
      (∀ j, e ⟨j.val + 3, by omega⟩ ≤ s j ∧ s j ≤ n) ∧
      (∑ i, e i) = (∑ j, s j) + 2*n ∧
      (∀ i j, t - s j < 2*n - s i) ∧
      (0 < c → ∀ j, s j = n) ∧
      (∀ i j, s i ≤ s j + 1) := by
  let p := (t + 1)/2
  let n := p + 1
  let c := n - lowWeight d h n
  let b := h + c - 3
  let e : Fin (b + 3) → ℕ := fun i => augmentedDegree d h p i.val
  have hcols : 3 ≤ h + c := layout.enough_columns
  have hn : b + 3 = h + c := by dsimp [b]; omega
  obtain ⟨a, ha, hbalance, hspread, huniform, hspreadOne⟩ := layout.exists_shifts
  change (∀ j < b, augmentedDegree d h p (j+3) ≤ a j ∧ a j ≤ n) at ha
  change (∑ i ∈ Finset.range (h+c), augmentedDegree d h p i) =
    (∑ j ∈ Finset.range b, a j) + 2*n at hbalance
  change (∀ i < b, ∀ j < b, a i + t + 1 ≤ a j + 2*n) at hspread
  change (0 < c → ∀ j, a j = n) at huniform
  change (∀ i < b, ∀ j < b, a i ≤ a j + 1) at hspreadOne
  refine ⟨hn, ?_, ?_, fun j => a j.val, fun j => ha j.val j.isLt, ?_, ?_,
    fun hc j => huniform hc j.val, fun i j => hspreadOne i.val i.isLt j.val j.isLt⟩
  · intro i
    change 2 ≤ augmentedDegree d h p i.val ∧ augmentedDegree d h p i.val ≤ p
    by_cases hi : i.val < h
    · simpa [augmentedDegree, hi] using And.intro (hmin i.val hi) (hlo i.val hi)
    · simpa [augmentedDegree, hi] using (show 2 ≤ p from by dsimp [p]; omega)
  · intro i j hij
    have hij' : i.val ≤ j.val := hij
    change augmentedDegree d h p i.val ≤ augmentedDegree d h p j.val
    by_cases hj : j.val < h
    · simpa [augmentedDegree, lt_of_le_of_lt hij' hj, hj] using hord hij' hj
    · by_cases hi : i.val < h
      · simpa [augmentedDegree, hi, hj] using hlo i.val hi
      · simp [augmentedDegree, hi, hj]
  · change (∑ i : Fin (b + 3), augmentedDegree d h p i.val) =
      (∑ j : Fin b, a j.val) + 2*n
    rwa [Fin.sum_univ_eq_sum_range, Fin.sum_univ_eq_sum_range, hn]
  · intro i j
    have hab := hspread i.val i.isLt j.val j.isLt
    have hn' := (ha i.val i.isLt).2
    change t - a j.val < 2*n - a i.val
    dsimp [n, p] at *
    omega

end FrobergFourMixed.RankThree

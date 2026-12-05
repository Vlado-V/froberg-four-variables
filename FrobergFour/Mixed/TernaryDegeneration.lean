module

public import FrobergFour.Mixed.TernaryMatching
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Data.Matrix.ColumnRowPartitioned

/-! A diagonal degeneration separates the old leading columns from the new matching. -/

@[expose] public section

noncomputable section

open Matrix

namespace FrobergFour.Mixed.Ternary

variable {ι K : Type*} [LinearOrder ι] [Field K]

/-- Weights that realize the degree reverse lexicographic order on the
degree-`k` slice. The corresponding substitution weights on the variables
are `0`, `k + 1`, and `k + 2`. -/
def ternaryCellWeight (k : ℕ) (p : MonomialCell k) : ℕ :=
  (k + 1) * (k - p.column) + p.third

theorem ternaryCellWeight_strictMono (k : ℕ) : StrictMono (ternaryCellWeight k) := by
  intro p q hpq
  rcases MonomialCell.lt_iff.mp hpq with hcol | ⟨heq, hv⟩
  · have hp := p.valid
    have hq := q.valid
    calc
      ternaryCellWeight k p < (k + 1) * (k - p.column) + (k + 1) :=
        Nat.add_lt_add_left (by omega) _
      _ = (k + 1) * ((k - p.column) + 1) := by rw [Nat.mul_succ]
      _ ≤ (k + 1) * (k - q.column) := Nat.mul_le_mul_left _ (by omega)
      _ ≤ ternaryCellWeight k q := Nat.le_add_right _ _
  · unfold ternaryCellWeight
    rw [heq]
    exact Nat.add_lt_add_left hv _

theorem ternaryCellWeight_exponents (k : ℕ) (p : MonomialCell k) :
    ternaryCellWeight k p = (k + 1) * p.exponent 1 + (k + 2) * p.exponent 2 := by
  have h := p.valid
  simp only [ternaryCellWeight, MonomialCell.exponent_second, MonomialCell.exponent_third]
  have heq : k - p.column = (k - p.column - p.third) + p.third := by omega
  conv_lhs => rw [heq, Nat.mul_add]
  rw [show (k + 2) * p.third = (k + 1) * p.third + p.third by
    rw [show k + 2 = (k + 1) + 1 by omega, Nat.add_mul, one_mul], Nat.add_assoc]

/-- Multiply a coefficient vector by the diagonal weight action and clear
the largest occurring inverse power. -/
def degenerateVector (w : ι → ℕ) (j : ι) (p : ι → K) (l : ι) : Polynomial K :=
  Polynomial.C (p l) * Polynomial.X ^ (w j - w l)

theorem degenerateVector_eval_zero (w : ι → ℕ) (hw : StrictMono w) (j : ι) (p : ι → K)
    (hpivot : p j = 1) (hupper : ∀ l > j, p l = 0) (l : ι) :
    (degenerateVector w j p l).eval 0 = if l = j then 1 else 0 := by
  rcases lt_trichotomy l j with hlt | rfl | hlt
  · have h : w j - w l ≠ 0 := by have := hw hlt; omega
    simp [degenerateVector, h, hlt.ne]
  · simp [degenerateVector, hpivot]
  · simp [degenerateVector, hupper l hlt, hlt.ne']

theorem degenerateVector_eval_ne_zero (w : ι → ℕ) (hw : Monotone w) (j : ι)
    (p : ι → K) (hupper : ∀ l > j, p l = 0) {t : K} (ht : t ≠ 0) (l : ι) :
    (degenerateVector w j p l).eval t = t ^ w j * (t⁻¹) ^ w l * p l := by
  by_cases h : j < l
  · simp [degenerateVector, hupper l h]
  have hle := hw (le_of_not_gt h)
  have heq : t ^ (w j - w l) * t ^ w l = t ^ w j := by
    rw [← pow_add, Nat.sub_add_cancel hle]
  rw [degenerateVector, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X_pow,
    inv_pow, ← heq]
  rw [mul_assoc (t ^ (w j - w l)), mul_inv_cancel₀ (pow_ne_zero _ ht), mul_one, mul_comm]

/-- A nonsingular minor of the coefficient matrix on standard coordinates
survives adjoining the entire set of old leading columns. The old columns
at nonzero parameter belong to one simultaneous diagonal transform of the
original subspace. -/
theorem exists_degenerateBlock_det_ne_zero [Infinite K]
    {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (w : ι → ℕ) (hw : StrictMono w) (p : α → ι) (q : β → ι)
    (hp : Function.Injective p) (hdisj : ∀ i j, q j ≠ p i)
    (f : α → ι → K) (hf : ∀ i, f i (p i) = 1)
    (hupper : ∀ i l, p i < l → f i l = 0)
    (g : β → ι → K) (hg : Matrix.det (fun j i => g i (q j) : Matrix β β K) ≠ 0) :
    ∃ t : K, t ≠ 0 ∧
      Matrix.det (fromBlocks
        (fun j i => t ^ w (p i) * (t⁻¹) ^ w (p j) * f i (p j))
        (fun j i => g i (p j))
        (fun j i => t ^ w (p i) * (t⁻¹) ^ w (q j) * f i (q j))
        (fun j i => g i (q j)) : Matrix (α ⊕ β) (α ⊕ β) K) ≠ 0 := by
  let B : Matrix α β K := fun j i => g i (p j)
  let D : Matrix β β K := fun j i => g i (q j)
  let P : Matrix (α ⊕ β) (α ⊕ β) (Polynomial K) :=
    fromBlocks (fun j i => degenerateVector w (p i) (f i) (p j))
      (fun j i => Polynomial.C (g i (p j)))
      (fun j i => degenerateVector w (p i) (f i) (q j))
      (fun j i => Polynomial.C (g i (q j)))
  have hzero : P.map (Polynomial.evalRingHom 0) = fromBlocks (1 : Matrix α α K) B 0 D := by
    ext j i
    cases j with
    | inl j =>
      cases i with
      | inl i =>
        change (degenerateVector w (p i) (f i) (p j)).eval 0 = (1 : Matrix α α K) j i
        simp [degenerateVector_eval_zero w hw _ _ (hf i) (hupper i), hp.eq_iff, Matrix.one_apply]
      | inr i => change (Polynomial.C (g i (p j))).eval 0 = g i (p j); simp
    | inr j =>
      cases i with
      | inl i =>
        change (degenerateVector w (p i) (f i) (q j)).eval 0 = 0
        simp [degenerateVector_eval_zero w hw _ _ (hf i) (hupper i), hdisj i j]
      | inr i => change (Polynomial.C (g i (q j))).eval 0 = g i (q j); simp
  have hdet : P.det ≠ 0 := by
    intro h
    have hz : Polynomial.evalRingHom (0 : K) P.det ≠ 0 := by
      rw [RingHom.map_det, RingHom.mapMatrix_apply, hzero, Matrix.det_fromBlocks_zero₂₁,
        Matrix.det_one, one_mul]
      exact hg
    exact hz (by rw [h, map_zero])
  obtain ⟨t, ht⟩ := (Polynomial.eventually_eval_ne_zero_cofinite
    (mul_ne_zero Polynomial.X_ne_zero hdet)).exists
  rw [Polynomial.eval_mul, Polynomial.eval_X, mul_ne_zero_iff] at ht
  refine ⟨t, ht.1, ?_⟩
  have heval : P.map (Polynomial.evalRingHom t) = fromBlocks
      (fun j i => t ^ w (p i) * (t⁻¹) ^ w (p j) * f i (p j))
      (fun j i => g i (p j))
      (fun j i => t ^ w (p i) * (t⁻¹) ^ w (q j) * f i (q j))
      (fun j i => g i (q j)) := by
    ext j i
    cases j with
    | inl j =>
      cases i with
      | inl i => exact degenerateVector_eval_ne_zero w hw.monotone _ _ (hupper i) ht.1 _
      | inr i => change (Polynomial.C (g i (p j))).eval t = g i (p j); simp
    | inr j =>
      cases i with
      | inl i => exact degenerateVector_eval_ne_zero w hw.monotone _ _ (hupper i) ht.1 _
      | inr i => change (Polynomial.C (g i (q j))).eval t = g i (q j); simp
  rw [← heval, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
  exact ht.2

end FrobergFour.Mixed.Ternary

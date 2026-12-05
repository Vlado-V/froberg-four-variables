module

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.Fin.Rev
public import Mathlib.Data.Matrix.Mul
public import FrobergFour.Pfaffian
import Mathlib.Tactic

/-! The action on binary forms that produces the alternating plane witness
for the odd Pfaffian construction. -/

@[expose] public section

noncomputable section

namespace FrobergFourMixed.PfaffianBinary

open Finset Polynomial

variable {R : Type*} [CommRing R]

/-- The binary quadratic, in its affine coordinate. -/
def quadratic (a b c : R) : Polynomial R :=
  C a + C b * X + C c * X ^ 2

/-- The infinitesimal action on degree-n binary forms, in their affine coordinate. -/
def binaryAction (n : ℕ) (a b c : R) (p : Polynomial R) : Polynomial R :=
  C b * (C (n : R) * p - C 2 * (X * derivative p)) -
    C (2 * a) * derivative p + C (2 * c) * (X * (C (n : R) * p - X * derivative p))

theorem binaryAction_quadratic_pow (d : ℕ) (a b c : R) :
    binaryAction (2 * d) a b c (quadratic a b c ^ d) = 0 := by
  have hd : derivative (quadratic a b c) = C b + C (2 * c) * X := by
    simp only [quadratic, derivative_add, derivative_C, derivative_C_mul, derivative_X,
      derivative_X_pow, zero_add, mul_one, Nat.cast_ofNat, show 2 - 1 = 1 by decide, pow_one,
      map_mul, map_ofNat]
    ring
  cases d with
  | zero => simp [binaryAction]
  | succ d =>
    rw [binaryAction, derivative_pow_succ, hd, pow_succ']
    simp only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_succ, map_mul, map_add, map_one]
    unfold quadratic
    ring

private theorem coeff_X_derivative (p : Polynomial R) (i : ℕ) :
    (X * derivative p).coeff i = (i : R) * p.coeff i := by
  cases i with
  | zero => simp
  | succ i => rw [coeff_X_mul, coeff_derivative, mul_comm]; push_cast; rfl

private theorem coeff_binaryAction (n : ℕ) (a b c : R) (p : Polynomial R) (i : ℕ) :
    (binaryAction n a b c p).coeff i =
      ((n : R) - 2 * i) * b * p.coeff i - 2 * a * ((i : R) + 1) * p.coeff (i + 1) +
        (if i = 0 then 0 else 2 * ((n : R) - ((i - 1 : ℕ) : R)) * c * p.coeff (i - 1)) := by
  cases i with
  | zero =>
      simp [binaryAction, coeff_derivative]
      ring
  | succ i =>
      simp only [binaryAction, coeff_add, coeff_sub, coeff_C_mul, coeff_X_mul,
        coeff_X_derivative, coeff_derivative, Nat.succ_ne_zero, Nat.succ_sub_one]
      push_cast
      ring

/-- Matrix of the affine differential action in the standard monomial basis. -/
def derivationMatrix (n : ℕ) (a b c : R) : Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
  fun i j =>
    (if j.val = i.val then ((n : R) - 2 * j.val) * b else 0) +
    (if j.val = i.val + 1 then -(2 * a * j.val) else 0) +
    (if j.val + 1 = i.val then 2 * ((n : R) - j.val) * c else 0)

/-- A factorial multiple of the invariant anti-diagonal pairing. -/
def pairingWeight (n i : ℕ) : R :=
  (-1) ^ i * (i.factorial : R) * ((n - i).factorial : R)

/-- Multiplying the binary action by the anti-diagonal pairing matrix makes it
alternating. -/
def alternatingMatrix (d : ℕ) (a b c : R) : Matrix (Fin (2 * d + 1)) (Fin (2 * d + 1)) R :=
  fun i j => pairingWeight (2 * d) i.val * derivationMatrix (2 * d) a b c i.rev j

private theorem sum_ite_index [DecidableEq R] (n k : ℕ) (f : Fin n → R) :
    (∑ j, if j.val = k then f j else 0) =
      if hk : k < n then f ⟨k, hk⟩ else 0 := by
  by_cases hk : k < n
  · rw [dite_eq_left hk, sum_eq_single ⟨k, hk⟩]
    · simp
    · intro j _ hj
      exact ite_eq_right (fun hh => hj (Fin.ext hh))
    · simp
  · rw [dite_eq_right hk]
    apply sum_eq_zero
    intro j _
    have hne : j.val ≠ k := fun hj => hk (hj ▸ j.isLt)
    exact ite_eq_right hne

theorem derivationMatrix_mulVec_apply (n : ℕ) (a b c : R) (x : Fin (n + 1) → R)
    (i : Fin (n + 1)) :
    (derivationMatrix n a b c).mulVec x i =
      ((n : R) - 2 * i.val) * b * x i +
      (if h : i.val + 1 < n + 1 then -(2 * a * ((i.val + 1 : ℕ) : R)) * x ⟨i.val + 1, h⟩ else 0) +
      (if h : 0 < i.val then
        2 * ((n : R) - ((i.val - 1 : ℕ) : R)) * c * x ⟨i.val - 1, by omega⟩ else 0) := by
  classical
  simp only [Matrix.mulVec, dotProduct, derivationMatrix, add_mul, ite_mul, zero_mul,
    sum_add_distrib]
  rw [sum_ite_index (k := i.val), dite_eq_left i.isLt, sum_ite_index (k := i.val + 1)]
  congr 1
  by_cases hi : i.val = 0
  · simp [hi]
  · have hiff (j : Fin (n + 1)) : (j.val + 1 = i.val) = (j.val = i.val - 1) := by
      apply propext
      omega
    simp_rw [hiff]
    rw [sum_ite_index, dite_eq_left (by omega : i.val - 1 < n + 1),
      dite_eq_left (by omega : 0 < i.val)]

theorem derivationMatrix_mulVec_coeff (n : ℕ) (a b c : R) (p : Polynomial R)
    (hp : p.natDegree ≤ n) (i : Fin (n + 1)) :
    (derivationMatrix n a b c).mulVec (fun j => p.coeff j.val) i =
      (binaryAction n a b c p).coeff i.val := by
  classical
  simp only [Matrix.mulVec, dotProduct, derivationMatrix, add_mul, ite_mul, zero_mul,
    sum_add_distrib]
  rw [coeff_binaryAction]
  rw [show (∑ j : Fin (n + 1), if j.val = i.val then
      ((n : R) - 2 * j.val) * b * p.coeff j.val else 0) =
      ((n : R) - 2 * i.val) * b * p.coeff i.val by
    rw [sum_ite_index, dite_eq_left i.isLt]]
  rw [sum_ite_index (k := i.val + 1)]
  have hupper : (∑ j : Fin (n + 1), if j.val + 1 = i.val then
      2 * ((n : R) - j.val) * c * p.coeff j.val else 0) =
      (if i.val = 0 then 0 else 2 * ((n : R) - ((i.val - 1 : ℕ) : R)) * c *
        p.coeff (i.val - 1)) := by
    by_cases hi : i.val = 0
    · simp [hi]
    · have hiff (j : Fin (n + 1)) : (j.val + 1 = i.val) = (j.val = i.val - 1) := by
        apply propext
        omega
      simp_rw [hiff]
      rw [sum_ite_index, dite_eq_left (by omega : i.val - 1 < n + 1), ite_eq_right hi]
  rw [hupper]
  by_cases hi : i.val + 1 < n + 1
  · rw [dite_eq_left hi]
    push_cast
    ring
  · have hz : p.coeff (i.val + 1) = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
    rw [dite_eq_right hi, hz, mul_zero, sub_zero]
    simp

theorem quadratic_natDegree_le (a b c : R) : (quadratic a b c).natDegree ≤ 2 := by
  unfold quadratic
  apply natDegree_add_le_of_degree_le
  · apply natDegree_add_le_of_degree_le
    · simp
    · exact (natDegree_C_mul_le _ _).trans (natDegree_X_le.trans (by decide))
  · exact (natDegree_C_mul_le _ _).trans (natDegree_pow_le.trans
      (Nat.mul_le_mul_left 2 natDegree_X_le))

/-- The coefficient vector of the d-th power of the quadratic lies in the
kernel of the differential action. -/
theorem derivationMatrix_quadraticPower_kernel (d : ℕ) (a b c : R) :
    (derivationMatrix (2 * d) a b c).mulVec
      (fun j => (quadratic a b c ^ d).coeff j.val) = 0 := by
  funext i
  have h : (quadratic a b c ^ d).natDegree ≤ 2 * d := by
    calc
      _ ≤ d * (quadratic a b c).natDegree := natDegree_pow_le
      _ ≤ d * 2 := Nat.mul_le_mul_left d (quadratic_natDegree_le a b c)
      _ = 2 * d := Nat.mul_comm _ _
  rw [derivationMatrix_mulVec_coeff _ _ _ _ _ h, binaryAction_quadratic_pow, coeff_zero]
  rfl

theorem alternatingMatrix_quadraticPower_kernel (d : ℕ) (a b c : R) :
    (alternatingMatrix d a b c).mulVec (fun j => (quadratic a b c ^ d).coeff j.val) = 0 := by
  funext i
  simp only [alternatingMatrix, Matrix.mulVec, dotProduct, mul_assoc, ← mul_sum]
  have h := congrFun (derivationMatrix_quadraticPower_kernel d a b c) i.rev
  change (∑ j, derivationMatrix (2 * d) a b c i.rev j * (quadratic a b c ^ d).coeff j.val) = 0 at h
  rw [h, mul_zero]
  rfl

theorem alternatingMatrix_apply (d : ℕ) (a b c : R) (i j : Fin (2 * d + 1)) :
    alternatingMatrix d a b c i j = pairingWeight (2 * d) i.val *
      ((if i.val + j.val = 2 * d then ((2 * d : ℕ) - 2 * (j.val : R)) * b else 0) +
       (if i.val + j.val = 2 * d + 1 then -(2 * a * (j.val : R)) else 0) +
       (if i.val + j.val + 1 = 2 * d then 2 * ((2 * d : ℕ) - (j.val : R)) * c else 0)) := by
  have hi := i.isLt
  unfold alternatingMatrix derivationMatrix
  rw [Fin.val_rev]
  congr 1
  have hdiag : (j.val = 2 * d + 1 - (i.val + 1)) ↔ i.val + j.val = 2 * d := by omega
  have habove : (j.val = 2 * d + 1 - (i.val + 1) + 1) ↔ i.val + j.val = 2 * d + 1 := by omega
  have hbelow : (j.val + 1 = 2 * d + 1 - (i.val + 1)) ↔ i.val + j.val + 1 = 2 * d := by omega
  simp only [hdiag, habove, hbelow]

private theorem neg_one_pow_eq_of_even_add (i j : ℕ) (h : (i + j) % 2 = 0) :
    (-1 : R) ^ i = (-1 : R) ^ j :=
  neg_one_pow_congr (by simp only [Nat.even_iff]; omega)

private theorem neg_one_pow_eq_neg_of_odd_add (i j : ℕ) (h : (i + j) % 2 = 1) :
    (-1 : R) ^ i = -((-1 : R) ^ j) := by
  calc
    (-1 : R) ^ i = (-1) ^ (j + 1) :=
      neg_one_pow_congr (by simp only [Nat.even_iff]; omega)
    _ = _ := by simp [pow_succ']

private theorem pairingWeight_of_sum (d i j : ℕ) (h : i + j = 2 * d) :
    (pairingWeight (2 * d) i : R) = pairingWeight (2 * d) j := by
  unfold pairingWeight
  rw [show 2 * d - i = j by omega, show 2 * d - j = i by omega,
    neg_one_pow_eq_of_even_add i j (by omega)]
  ring

private theorem cast_mul_factorial_pred (i : ℕ) (hi : 0 < i) :
    (i : R) * ((i - 1).factorial : R) = (i.factorial : R) := by
  cases i with
  | zero => omega
  | succ i => rw [Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul]

private theorem pairingWeight_above (d i j : ℕ) (hi : i ≤ 2 * d) (hj : j ≤ 2 * d)
    (h : i + j = 2 * d + 1) :
    (pairingWeight (2 * d) i : R) * j = -((pairingWeight (2 * d) j : R) * i) := by
  unfold pairingWeight
  rw [show 2 * d - i = j - 1 by omega, show 2 * d - j = i - 1 by omega,
    neg_one_pow_eq_neg_of_odd_add i j (by omega)]
  calc
    _ = -((-1 : R) ^ j) * (i.factorial : R) * ((j : R) * ((j - 1).factorial : R)) := by ring
    _ = -((-1 : R) ^ j) * (i.factorial : R) * (j.factorial : R) := by
      rw [cast_mul_factorial_pred j (by omega)]
    _ = -((-1 : R) ^ j * (j.factorial : R) *
        ((i : R) * ((i - 1).factorial : R))) := by
      rw [cast_mul_factorial_pred i (by omega)]
      ring
    _ = _ := by ring

private theorem pairingWeight_below (d i j : ℕ) (h : i + j + 1 = 2 * d) :
    (pairingWeight (2 * d) i : R) * ((2 * d : ℕ) - (j : R)) =
      -((pairingWeight (2 * d) j : R) * ((2 * d : ℕ) - (i : R))) := by
  have h₁ : ((2 * d : ℕ) : R) - (i : R) = ((j + 1 : ℕ) : R) := by
    rw [← Nat.cast_sub (by omega : i ≤ 2 * d), show 2 * d - i = j + 1 by omega]
  have h₂ : ((2 * d : ℕ) : R) - (j : R) = ((i + 1 : ℕ) : R) := by
    rw [← Nat.cast_sub (by omega : j ≤ 2 * d), show 2 * d - j = i + 1 by omega]
  unfold pairingWeight
  rw [h₁, h₂, show 2 * d - i = j + 1 by omega, show 2 * d - j = i + 1 by omega,
    neg_one_pow_eq_neg_of_odd_add i j (by omega), Nat.factorial_succ j, Nat.factorial_succ i]
  push_cast
  ring

theorem alternatingMatrix_skew (d : ℕ) (a b c : R) (i j : Fin (2 * d + 1)) :
    alternatingMatrix d a b c i j = -alternatingMatrix d a b c j i := by
  have hi : i.val ≤ 2 * d := by omega
  have hj : j.val ≤ 2 * d := by omega
  rw [alternatingMatrix_apply, alternatingMatrix_apply, Nat.add_comm j.val i.val]
  by_cases hdiag : i.val + j.val = 2 * d
  · simp only [ite_eq_left hdiag, ite_eq_right (by omega : i.val + j.val ≠ 2 * d + 1),
      ite_eq_right (by omega : i.val + j.val + 1 ≠ 2 * d), add_zero]
    rw [pairingWeight_of_sum d _ _ hdiag]
    have hcast := congrArg (fun n : ℕ => (n : R)) hdiag
    simp only [Nat.cast_add] at hcast
    linear_combination -2 * pairingWeight (2 * d) j.val * b * hcast
  by_cases habove : i.val + j.val = 2 * d + 1
  · simp only [ite_eq_right hdiag, ite_eq_left habove,
      ite_eq_right (by omega : i.val + j.val + 1 ≠ 2 * d), add_zero, zero_add]
    rw [show (pairingWeight (2 * d) i.val : R) * -(2 * a * (j.val : R)) =
      (pairingWeight (2 * d) i.val * (j.val : R)) * -(2 * a) by ring,
      pairingWeight_above d _ _ hi hj habove]
    ring
  by_cases hbelow : i.val + j.val + 1 = 2 * d
  · simp only [ite_eq_right hdiag, ite_eq_right habove, ite_eq_left hbelow, zero_add]
    rw [show (pairingWeight (2 * d) i.val : R) * (2 * ((2 * d : ℕ) - (j.val : R)) * c) =
      (pairingWeight (2 * d) i.val * ((2 * d : ℕ) - (j.val : R))) * (2 * c) by ring,
      pairingWeight_below d _ _ hbelow]
    ring
  · simp [hdiag, habove, hbelow]

section Domain

variable [IsDomain R] [CharZero R]

private theorem pairingWeight_ne_zero (n i : ℕ) : (pairingWeight n i : R) ≠ 0 := by
  unfold pairingWeight
  exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
    (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)))
    (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))

theorem derivationMatrix_kernel_of_alternatingMatrix_kernel (d : ℕ) (a b c : R)
    (x : Fin (2 * d + 1) → R) (h : (alternatingMatrix d a b c).mulVec x = 0) :
    (derivationMatrix (2 * d) a b c).mulVec x = 0 := by
  funext i
  have hh := congrFun h i.rev
  simp only [alternatingMatrix, Matrix.mulVec, dotProduct, mul_assoc, ← mul_sum,
    Fin.rev_rev, Pi.zero_apply] at hh
  exact (mul_eq_zero.mp hh).resolve_left (pairingWeight_ne_zero _ _)

/-- The tridiagonal recurrence determines the kernel vector from its zeroth
coefficient when the leading lowering parameter is nonzero. -/
theorem derivationMatrix_kernel_zero_of_apply_zero {n : ℕ} {a b c : R}
    (ha : a ≠ 0) (x : Fin (n + 1) → R)
    (hx : (derivationMatrix n a b c).mulVec x = 0) (hx₀ : x 0 = 0) : x = 0 := by
  have aux (i : ℕ) (hi : i < n + 1) : x ⟨i, hi⟩ = 0 := by
    induction i using Nat.strong_induction_on with
    | h i ih =>
      cases i with
      | zero => exact hx₀
      | succ i =>
        let j : Fin (n + 1) := ⟨i, by omega⟩
        have hrow := congrFun hx j
        rw [derivationMatrix_mulVec_apply, dite_eq_left hi] at hrow
        have hprev : x j = 0 := ih i (by omega) _
        have hprev' : (if h : 0 < j.val then
            2 * ((n : R) - ((j.val - 1 : ℕ) : R)) * c * x ⟨j.val - 1, by omega⟩ else 0) = 0 := by
          by_cases hj : 0 < j.val
          · rw [dite_eq_left hj, ih (j.val - 1) (by dsimp [j] at hj ⊢; omega) _, mul_zero]
          · rw [dite_eq_right hj]
        rw [hprev, hprev', mul_zero, zero_add, add_zero, Pi.zero_apply] at hrow
        have hc : (-(2 * a * (((i + 1 : ℕ) : R))) : R) ≠ 0 :=
          neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (by norm_num) ha)
            (Nat.cast_ne_zero.mpr (by omega)))
        exact (mul_eq_zero.mp hrow).resolve_left hc
  funext i
  exact aux i.val i.isLt

theorem alternatingMatrix_kernel_eq_of_apply_eq {d : ℕ} {a b c : R} (ha : a ≠ 0)
    {x y : Fin (2 * d + 1) → R}
    (hx : (alternatingMatrix d a b c).mulVec x = 0)
    (hy : (alternatingMatrix d a b c).mulVec y = 0)
    (h₀ : x 0 = y 0) : x = y := by
  have hz : (alternatingMatrix d a b c).mulVec (x - y) = 0 := by
    rw [Matrix.mulVec_sub, hx, hy, sub_self]
  apply sub_eq_zero.mp
  apply derivationMatrix_kernel_zero_of_apply_zero ha (x - y)
    (derivationMatrix_kernel_of_alternatingMatrix_kernel d a b c _ hz)
  simp [h₀]

end Domain

/-- Reverse the basis order. This puts the endpoint minor into anti-triangular
form for the first-row Pfaffian expansion. -/
def reversedAlternatingMatrix (d : ℕ) (a b c : R) :
    Matrix (Fin (2 * d + 1)) (Fin (2 * d + 1)) R :=
  fun i j => alternatingMatrix d a b c i.rev j.rev

theorem reversedAlternatingMatrix_skew (d : ℕ) (a b c : R) :
    ∀ i j, reversedAlternatingMatrix d a b c i j = -reversedAlternatingMatrix d a b c j i :=
  fun i j => alternatingMatrix_skew d a b c i.rev j.rev

theorem reversedAlternatingMatrix_mulVec_apply (d : ℕ) (a b c : R)
    (x : Fin (2 * d + 1) → R) (i : Fin (2 * d + 1)) :
    (reversedAlternatingMatrix d a b c).mulVec x i =
      (alternatingMatrix d a b c).mulVec (fun j => x j.rev) i.rev := by
  change (∑ j, alternatingMatrix d a b c i.rev j.rev * x j) =
    ∑ j, alternatingMatrix d a b c i.rev j * x j.rev
  simpa only [Fin.revPerm_apply, Fin.rev_rev] using
    (Equiv.sum_comp Fin.revPerm (fun j => alternatingMatrix d a b c i.rev j * x j.rev))

theorem reversedAlternatingMatrix_quadraticPower_kernel (d : ℕ) (a b c : R) :
    (reversedAlternatingMatrix d a b c).mulVec
      (fun j => (quadratic a b c ^ d).coeff j.rev.val) = 0 := by
  funext i
  rw [reversedAlternatingMatrix_mulVec_apply]
  simp only [Fin.rev_rev]
  exact congrFun (alternatingMatrix_quadraticPower_kernel d a b c) i.rev

theorem reversedAlternatingMatrix_kernel_eq_of_apply_eq [IsDomain R] [CharZero R]
    {d : ℕ} {a b c : R} (ha : a ≠ 0) {x y : Fin (2 * d + 1) → R}
    (hx : (reversedAlternatingMatrix d a b c).mulVec x = 0)
    (hy : (reversedAlternatingMatrix d a b c).mulVec y = 0)
    (h : x (Fin.last (2 * d)) = y (Fin.last (2 * d))) : x = y := by
  have hk (z : Fin (2 * d + 1) → R)
      (hz : (reversedAlternatingMatrix d a b c).mulVec z = 0) :
      (alternatingMatrix d a b c).mulVec (fun i => z i.rev) = 0 := by
    funext i
    simpa only [reversedAlternatingMatrix_mulVec_apply, Fin.rev_rev, Pi.zero_apply] using
      congrFun hz i.rev
  have he : (fun i : Fin (2 * d + 1) => x i.rev) = (fun i : Fin (2 * d + 1) => y i.rev) :=
    alternatingMatrix_kernel_eq_of_apply_eq ha (hk x hx) (hk y hy) (by simpa using h)
  funext i
  simpa only [Fin.rev_rev] using congrFun he i.rev

section Pfaffians

open FrobergFour.Pfaffian

variable [Algebra ℚ R]

/-- A first-row expansion of an anti-triangular alternating matrix uses
only its upper anti-diagonal entries. -/
private theorem pfaffian_antitriangular_factor (m : ℕ) (a : R)
    (B : Fin (2 * m) → Fin (2 * m) → R) (hB : ∀ i j, B i j = -B j i)
    (hzero : ∀ i j, i.val + j.val < 2 * m - 1 → B i j = 0)
    (hedge : ∀ i j, i.val + j.val = 2 * m - 1 → i < j →
      ∃ k : ℚ, k ≠ 0 ∧ B i j = algebraMap ℚ R k * a) :
    ∃ k : ℚ, k ≠ 0 ∧ pfaffian R m B = algebraMap ℚ R k * a ^ m := by
  induction m with
  | zero => exact ⟨1, one_ne_zero, by
      rw [map_one, pow_zero, mul_one]
      exact pfaffian_zero R B⟩
  | succ m ih =>
    rw [pfaffian_succ R m B hB, Finset.sum_eq_single (Fin.last (2 * m))]
    · obtain ⟨k, hk, hlast⟩ := hedge 0 (Fin.last (2 * m)).succ (by
        simp only [Fin.val_zero, Fin.val_succ, Fin.val_last]; omega) (by
        simp only [Fin.lt_def, Fin.val_zero, Fin.val_succ, Fin.val_last]; omega)
      have hsign : (-1 : R) ^ (Fin.last (2 * m)).val = 1 :=
        Even.neg_one_pow (even_two_mul m)
      obtain ⟨l, hl, hp⟩ := ih (fun i j => B ((Fin.last (2 * m)).succAbove i).succ
          ((Fin.last (2 * m)).succAbove j).succ)
        (fun i j => hB _ _)
        (by
          intro i j hij
          apply hzero
          simp only [Fin.succAbove_last, Fin.val_succ, Fin.val_castSucc]
          omega)
        (by
          intro i j hij hlt
          apply hedge
          · simp only [Fin.succAbove_last, Fin.val_succ, Fin.val_castSucc]
            omega
          · simpa only [Fin.succAbove_last, Fin.lt_def, Fin.val_succ, Fin.val_castSucc,
              Nat.add_lt_add_iff_right] using hlt)
      refine ⟨k * l, mul_ne_zero hk hl, ?_⟩
      rw [hlast]
      change (algebraMap ℚ R k * a) *
        ((-1 : R) ^ (Fin.last (2 * m)).val * pfaffian R m
          (fun i j => B ((Fin.last (2 * m)).succAbove i).succ
            ((Fin.last (2 * m)).succAbove j).succ)) = _
      rw [hsign, one_mul, hp, map_mul, pow_succ]
      ring
    · intro j _ hj
      have hjval : j.val < 2 * m := by
        have hjbound := j.isLt
        have hjne : j.val ≠ 2 * m := fun heq => hj (Fin.ext heq)
        omega
      rw [hzero 0 j.succ (by simp only [Fin.val_zero, Fin.val_succ]; omega), zero_mul]
    · exact fun h => (h (Finset.mem_univ _)).elim

private theorem signedMaximalPfaffians_reversed_last (d : ℕ) (a b c : R) :
    ∃ k : ℚ, k ≠ 0 ∧ signedMaximalPfaffians R d (reversedAlternatingMatrix d a b c)
      (Fin.last (2 * d)) = algebraMap ℚ R k * a ^ d := by
  rw [signedMaximalPfaffians]
  have hsign : (-1 : R) ^ (Fin.last (2 * d)).val = 1 :=
    Even.neg_one_pow (even_two_mul d)
  rw [hsign, one_mul]
  simp only [Fin.succAbove_last]
  apply pfaffian_antitriangular_factor d a _
    (fun i j => reversedAlternatingMatrix_skew d a b c _ _)
  · intro i j hij
    have hi := i.isLt
    have hj := j.isLt
    change alternatingMatrix d a b c i.castSucc.rev j.castSucc.rev = 0
    rw [alternatingMatrix_apply]
    simp only [Fin.val_rev, Fin.val_castSucc]
    split_ifs <;> first | omega | simp
  · intro i j hij _
    have hi := i.isLt
    have hj := j.isLt
    let I := i.castSucc.rev.val
    let J := j.castSucc.rev.val
    have hsum : I + J = 2 * d + 1 := by
      simp only [I, J, Fin.val_rev, Fin.val_castSucc]
      omega
    have hJ : 0 < J := by
      simp only [J, Fin.val_rev, Fin.val_castSucc]
      omega
    let k : ℚ := pairingWeight (2 * d) I * -(2 * (J : ℚ))
    have hk : k ≠ 0 := mul_ne_zero (pairingWeight_ne_zero _ _)
      (neg_ne_zero.mpr (mul_ne_zero (by norm_num) (Nat.cast_ne_zero.mpr (by omega))))
    refine ⟨k, hk, ?_⟩
    change alternatingMatrix d a b c i.castSucc.rev j.castSucc.rev = _
    rw [alternatingMatrix_apply]
    change pairingWeight (2 * d) I *
      ((if I + J = 2 * d then ((2 * d : ℕ) - 2 * (J : R)) * b else 0) +
       (if I + J = 2 * d + 1 then -(2 * a * (J : R)) else 0) +
       (if I + J + 1 = 2 * d then 2 * ((2 * d : ℕ) - (J : R)) * c else 0)) = _
    simp only [ite_eq_right (by omega : I + J ≠ 2 * d), ite_eq_left hsum,
      ite_eq_right (by omega : I + J + 1 ≠ 2 * d), zero_add, add_zero, k, pairingWeight,
      map_mul, map_neg, map_pow, map_one, map_ofNat, map_natCast]
    ring

/-- The maximal Pfaffian coordinates of the plane witness are a common
nonzero rational multiple of the binary quadratic power coefficients. -/
theorem signedMaximalPfaffians_reversed_coeff [IsDomain R] [CharZero R]
    (d : ℕ) (a b c : R) (ha : a ≠ 0) :
    ∃ k : ℚ, k ≠ 0 ∧ ∀ i,
      signedMaximalPfaffians R d (reversedAlternatingMatrix d a b c) i =
      algebraMap ℚ R k * (quadratic a b c ^ d).coeff i.rev.val := by
  obtain ⟨k, hk, hlast⟩ := signedMaximalPfaffians_reversed_last d a b c
  refine ⟨k, hk, ?_⟩
  let x := signedMaximalPfaffians R d (reversedAlternatingMatrix d a b c)
  let v (i : Fin (2 * d + 1)) := (quadratic a b c ^ d).coeff i.rev.val
  let y := (algebraMap ℚ R k) • v
  have hx : (reversedAlternatingMatrix d a b c).mulVec x = 0 :=
    signedMaximalPfaffians_kernel R d _ (reversedAlternatingMatrix_skew d a b c)
  have hy : (reversedAlternatingMatrix d a b c).mulVec y = 0 := by
    change (reversedAlternatingMatrix d a b c).mulVec
      (algebraMap ℚ R k • (fun i => (quadratic a b c ^ d).coeff i.rev.val)) = 0
    rw [Matrix.mulVec_smul, reversedAlternatingMatrix_quadraticPower_kernel, smul_zero]
  have hl : x (Fin.last (2 * d)) = y (Fin.last (2 * d)) := by
    rw [show x (Fin.last (2 * d)) = _ from hlast]
    simp [y, v, quadratic, coeff_zero_eq_eval_zero, Algebra.smul_def]
  exact fun i => congrFun (reversedAlternatingMatrix_kernel_eq_of_apply_eq ha hx hy hl) i

end Pfaffians

end FrobergFourMixed.PfaffianBinary

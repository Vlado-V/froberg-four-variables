module

public import FrobergFour.Mixed.PfaffianBinaryWitness
public import FrobergFour.Mixed.FourPowerSpan
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Tactic

/-! An explicit linear alternating matrix on the plane whose maximal
Pfaffian ideal contains four prescribed Lefschetz powers. -/

@[expose] public section

noncomputable section

namespace FrobergFourMixed.PfaffianBinary

open FrobergFour.Pfaffian
open scoped BigOperators

section Algebra

variable {R : Type*} [CommRing R] [Algebra ℚ R]

theorem alternatingMatrix_linear (d : ℕ) (a b c : R) (i j : Fin (2 * d + 1)) :
    alternatingMatrix d a b c i j =
      algebraMap ℚ R (alternatingMatrix d (1 : ℚ) 0 0 i j) * a +
      algebraMap ℚ R (alternatingMatrix d (0 : ℚ) 1 0 i j) * b +
      algebraMap ℚ R (alternatingMatrix d (0 : ℚ) 0 1 i j) * c := by
  simp only [alternatingMatrix_apply, pairingWeight]
  split_ifs <;>
    simp only [mul_zero, zero_mul, mul_one, neg_zero, add_zero, zero_add,
      map_sub, map_neg, map_pow, map_mul, map_one, map_zero, map_ofNat, map_natCast] <;>
    ring

omit [Algebra ℚ R] in
theorem quadratic_power_coeff_top [IsDomain R] (d : ℕ) (a b c : R) (hc : c ≠ 0) :
    (quadratic a b c ^ d).coeff (2 * d) = c ^ d := by
  have h₂ : (quadratic a b c).coeff 2 = c := by
    simp [quadratic]
  have hne : (quadratic a b c).coeff 2 ≠ 0 := h₂.trans_ne hc
  have hdeg : (quadratic a b c).natDegree = 2 :=
    le_antisymm (quadratic_natDegree_le a b c) (Polynomial.le_natDegree_of_ne_zero hne)
  have hpow : (quadratic a b c ^ d).natDegree = 2 * d := by
    rw [Polynomial.natDegree_pow, hdeg, Nat.mul_comm]
  have hc' : (quadratic a b c).leadingCoeff = c := by
    rw [Polynomial.leadingCoeff, hdeg, h₂]
  rw [← hpow]
  change (quadratic a b c ^ d).leadingCoeff = c ^ d
  rw [Polynomial.leadingCoeff_pow, hc']

end Algebra

section Plane

open MvPolynomial

variable (K : Type*) [Field K] [CharZero K]

theorem reversedAlternatingMatrix_homogeneous {σ : Type*} (d : ℕ)
    (a b c : MvPolynomial σ K)
    (ha : a.IsHomogeneous 1) (hb : b.IsHomogeneous 1) (hc : c.IsHomogeneous 1)
    (i j : Fin (2 * d + 1)) :
    (reversedAlternatingMatrix d a b c i j).IsHomogeneous 1 := by
  rw [reversedAlternatingMatrix, alternatingMatrix_linear d a b c]
  have hmap (r : ℚ) : algebraMap ℚ (MvPolynomial σ K) r = C (algebraMap ℚ K r) := rfl
  simp only [hmap]
  exact ((ha.C_mul _).add (hb.C_mul _)).add (hc.C_mul _)

/-- The four direction powers arise as constant coefficient combinations of
the maximal Pfaffians of a single ternary linear alternating matrix. -/
theorem exists_ternary_four_power_pfaffian_combinations (d : ℕ) :
    ∃ A : Matrix (Fin (2 * d + 1)) (Fin (2 * d + 1)) (MvPolynomial (Fin 3) K),
      (∀ i j, A i j = -A j i) ∧
      (∀ i j, (A i j).IsHomogeneous 1) ∧
      ∃ T : Fin 4 → Fin (2 * d + 1) → K, ∀ i : Fin 4,
        (∑ j, C (T i j) * signedMaximalPfaffians _ d A j) =
        FourPowerSpan.binaryQuadraticDirections K i ^ d := by
  let R := MvPolynomial (Fin 3) K
  let a : R := X 0
  let b : R := X 1
  let c : R := X 2
  let A := reversedAlternatingMatrix d a b c
  let P := signedMaximalPfaffians R d A
  obtain ⟨k, hk, hp⟩ := signedMaximalPfaffians_reversed_coeff d a b c (X_ne_zero _)
  let μ : K := algebraMap ℚ K k
  have hμ : μ ≠ 0 := by
    simpa only [μ, map_zero] using (algebraMap ℚ K).injective.ne hk
  let q := quadratic a b c
  have hP (j : Fin (2 * d + 1)) : P j = C μ * (q ^ d).coeff j.rev.val := hp j
  have hcancel (s : K) (f : R) : C (μ⁻¹ * s) * (C μ * f) = C s * f := by
    rw [← mul_assoc, ← map_mul, mul_comm μ⁻¹ s, mul_assoc, inv_mul_cancel₀ hμ, mul_one]
  have heval (s : K) :
      ∑ j : Fin (2 * d + 1), C (μ⁻¹ * s ^ j.rev.val) * P j =
        (Polynomial.eval (C s) q) ^ d := by
    have hdeg : (q ^ d).natDegree < 2 * d + 1 := by
      rw [Polynomial.natDegree_pow]
      have h := Nat.mul_le_mul_left d (quadratic_natDegree_le a b c)
      dsimp [q]
      omega
    rw [← Polynomial.eval_pow, Polynomial.eval_eq_sum_range' hdeg,
      ← Fin.sum_univ_eq_sum_range (fun j => (q ^ d).coeff j * (C s : R) ^ j)]
    calc
      _ = ∑ j : Fin (2 * d + 1), (q ^ d).coeff j.rev.val * (C s : R) ^ j.rev.val := by
        apply Finset.sum_congr rfl
        intro j _
        rw [hP, hcancel, map_pow, mul_comm]
      _ = _ := by
        simpa only [Fin.revPerm_apply] using
          (Equiv.sum_comp Fin.revPerm (fun j : Fin (2 * d + 1) =>
            (q ^ d).coeff j.val * (C s : R) ^ j.val))
  let T : Fin 4 → Fin (2 * d + 1) → K := ![
    (fun j => if j = Fin.last (2 * d) then μ⁻¹ else 0),
    (fun j => if j = 0 then μ⁻¹ else 0),
    (fun j => μ⁻¹ * (1 : K) ^ j.rev.val),
    (fun j => μ⁻¹ * (-1 : K) ^ j.rev.val)]
  refine ⟨A, reversedAlternatingMatrix_skew d a b c,
    reversedAlternatingMatrix_homogeneous K d a b c (isHomogeneous_X K _)
      (isHomogeneous_X K _) (isHomogeneous_X K _), T, ?_⟩
  intro i
  fin_cases i
  · change (∑ j, C (if j = Fin.last (2 * d) then μ⁻¹ else 0) * P j) = a ^ d
    rw [Finset.sum_eq_single (Fin.last (2 * d))]
    · simp only [ite_true, hP, Fin.rev_last, Fin.val_zero]
      have h := hcancel 1 ((q ^ d).coeff 0)
      simpa [q, quadratic, Polynomial.coeff_zero_eq_eval_zero] using h
    · intro j _ hj
      simp [hj]
    · simp
  · change (∑ j, C (if j = 0 then μ⁻¹ else 0) * P j) = c ^ d
    rw [Finset.sum_eq_single 0]
    · simp only [ite_true, hP, Fin.rev_zero, Fin.val_last]
      rw [show (q ^ d).coeff (2 * d) = c ^ d from
        quadratic_power_coeff_top d a b c (X_ne_zero _)]
      simpa using hcancel 1 (c ^ d)
    · intro j _ hj
      simp [hj]
    · simp
  · change (∑ j, C (μ⁻¹ * (1 : K) ^ j.rev.val) * P j) = (a + b + c) ^ d
    rw [heval]
    simp [q, quadratic]
  · change (∑ j, C (μ⁻¹ * (-1 : K) ^ j.rev.val) * P j) = (a - b + c) ^ d
    rw [heval]
    simp [q, quadratic, sub_eq_add_neg]

end Plane

end FrobergFourMixed.PfaffianBinary

module

public import FrobergFour.PfaffianHomotopy
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Units of Pfaffians of invertible alternating matrices

The Pfaffian here is the actual divided exterior-power Pfaffian defined in
`FrobergFour.Pfaffian`. The proof works over every commutative rational algebra,
including rings with zero divisors.

The exterior Euler operator shows that a homogeneous multivector of degree
below the ambient dimension is zero if every coordinate wedges it to zero.
For an invertible alternating matrix, contraction then descends vanishing of
a power of its two-form to the preceding power. Applying this in the quotient
by the Pfaffian proves that the Pfaffian generates the unit ideal.
-/

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
namespace FrobergFour.PfaffianDeterminant
open FrobergFour.Pfaffian
open scoped BigOperators
variable (R : Type*) [CommRing R] [Algebra ℚ R]

omit [Algebra ℚ R] in
/-- Wedge each coordinate after contracting by its dual coordinate. -/
def eulerOperator (n : ℕ) : CoordinateAlgebra R (Fin n) →ₗ[R] CoordinateAlgebra R (Fin n) :=
  ∑ i : Fin n,
    (LinearMap.mulLeft R (ExteriorAlgebra.ι R (coordinate R i))).comp
      (contraction R (Finsupp.lapply i))

omit [Algebra ℚ R] in
lemma eulerOperator_apply (n : ℕ) (x : CoordinateAlgebra R (Fin n)) :
    eulerOperator R n x =
      ∑ i : Fin n, ExteriorAlgebra.ι R (coordinate R i) * contraction R (Finsupp.lapply i) x := by
  simp [eulerOperator]

omit [Algebra ℚ R] in
lemma sum_coordinate (n : ℕ) (v : CoordinateSpace R (Fin n)) :
    (∑ i : Fin n, (v i) • coordinate R i) = v := by
  ext j
  simp [coordinate]

omit [Algebra ℚ R] in
lemma eulerOperator_ι_mul (n : ℕ) (v : CoordinateSpace R (Fin n))
    (x : CoordinateAlgebra R (Fin n)) :
    eulerOperator R n (ExteriorAlgebra.ι R v * x) =
      ExteriorAlgebra.ι R v * x + ExteriorAlgebra.ι R v * eulerOperator R n x := by
  have hv : (∑ i : Fin n, (v i) •
      ExteriorAlgebra.ι R (coordinate R i)) = ExteriorAlgebra.ι R v := by
    simpa only [map_sum, map_smul] using congrArg (ExteriorAlgebra.ι R) (sum_coordinate R n v)
  rw [eulerOperator_apply]
  simp only [contraction, CliffordAlgebra.contractLeft_ι_mul, mul_sub,
    mul_smul_comm, Finset.sum_sub_distrib, Finsupp.lapply_apply]
  have hfirst : (∑ i : Fin n, (v i) •
      (ExteriorAlgebra.ι R (coordinate R i) * x)) = ExteriorAlgebra.ι R v * x := by
    simp only [← smul_mul_assoc]
    rw [← Finset.sum_mul, hv]
  have hsecond : (∑ i : Fin n, ExteriorAlgebra.ι R (coordinate R i) *
      (ExteriorAlgebra.ι R v *
        CliffordAlgebra.contractLeft (Q := 0) (Finsupp.lapply i) x)) =
      -(ExteriorAlgebra.ι R v * eulerOperator R n x) := by
    rw [eulerOperator_apply, Finset.mul_sum, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [← mul_assoc, ι_mul_ι_neg (coordinate R i) v, neg_mul, mul_assoc]
    rfl
  rw [hfirst, hsecond, sub_neg_eq_add]

omit [Algebra ℚ R] in
lemma eulerOperator_ιMulti (n k : ℕ) (v : Fin k → CoordinateSpace R (Fin n)) :
    eulerOperator R n (ExteriorAlgebra.ιMulti R k v) =
      (k : R) • ExteriorAlgebra.ιMulti R k v := by
  induction k with
  | zero => simp [eulerOperator_apply, contraction, CliffordAlgebra.contractLeft_one]
  | succ k ih =>
    rw [ExteriorAlgebra.ιMulti_succ_apply, eulerOperator_ι_mul, ih]
    simp only [mul_smul_comm, Nat.cast_add, Nat.cast_one, add_smul, one_smul]
    module

omit [Algebra ℚ R] in
lemma eulerOperator_homogeneous (n k : ℕ) (x : CoordinateAlgebra R (Fin n))
    (hx : x ∈ ⋀[R]^k (CoordinateSpace R (Fin n))) :
    eulerOperator R n x = (k : R) • x := by
  rw [← ExteriorAlgebra.ιMulti_span_fixedDegree R k] at hx
  induction hx using Submodule.span_induction with
  | mem y hy =>
      obtain ⟨v, rfl⟩ := hy
      exact eulerOperator_ιMulti R n k v
  | zero => simp
  | add x y _ _ hx hy => simp [map_add, hx, hy, smul_add]
  | smul a x _ hx =>
      rw [map_smul, hx]
      exact smul_comm a (k : R) x

/-- Below top degree, a multivector annihilated by every coordinate wedge
must vanish. Positive integers are units because `R` is a rational algebra. -/
lemma eq_zero_of_coordinate_wedge_eq_zero (n k : ℕ) (hk : k < n)
    (x : CoordinateAlgebra R (Fin n))
    (hx : x ∈ ⋀[R]^k (CoordinateSpace R (Fin n)))
    (hzero : ∀ i : Fin n, ExteriorAlgebra.ι R (coordinate R i) * x = 0) : x = 0 := by
  have hi (i : Fin n) : x =
      ExteriorAlgebra.ι R (coordinate R i) * contraction R (Finsupp.lapply i) x := by
    have h := congrArg (contraction R (Finsupp.lapply i)) (hzero i)
    simpa [contraction, CliffordAlgebra.contractLeft_ι_mul, coordinate,
      sub_eq_zero] using h
  have hsum : (n : R) • x = (k : R) • x := by
    calc
      (n : R) • x = ∑ _i : Fin n, x := by simp [Nat.cast_smul_eq_nsmul]
      _ = eulerOperator R n x := by
        rw [eulerOperator_apply]
        exact Finset.sum_congr rfl (fun i _ => hi i)
      _ = (k : R) • x := eulerOperator_homogeneous R n k x hx
  have hz : ((n - k : ℕ) : R) • x = 0 := by
    have hn : n = k + (n - k) := by omega
    have hcast : (n : R) = (k : R) + ((n-k : ℕ) : R) := by
      simpa only [Nat.cast_add] using congrArg (fun t : ℕ => (t : R)) hn
    rw [hcast, add_smul] at hsum
    exact add_left_cancel (show (k : R) • x + ((n-k : ℕ) : R) • x = (k : R) • x + 0 from
      by simpa only [add_zero] using hsum)
  have h := congrArg (fun y : CoordinateAlgebra R (Fin n) => invNat R (n-k) • y) hz
  rw [smul_smul, invNat_mul_nat R (n-k) (by omega), one_smul, smul_zero] at h
  exact h

omit [Algebra ℚ R] in
lemma coordinateVector_apply {I : Type*} [Fintype I] [DecidableEq I]
    (a : I → R) (i : I) : (coordinateVector R a) i = a i := by
  simp [coordinateVector, coordinate, Finsupp.single_apply]

omit [Algebra ℚ R] in
lemma coordinateVector_vecMul {I : Type*} [Fintype I] [DecidableEq I]
    (B : Matrix I I R) (u : I → R) :
    coordinateVector R (Matrix.vecMul u B) = ∑ i, u i • coordinateVector R (B i) := by
  ext j
  simp [coordinateVector_apply, Matrix.vecMul_apply_eq_sum]

/-- Nondegeneracy of the coefficient matrix makes vanishing descend through
powers of its actual alternating two-form. -/
lemma twoForm_pow_eq_zero_descend {n : ℕ}
    (B : Matrix (Fin n) (Fin n) R) (hB : ∀ i j, B i j = -B j i)
    (hdet : IsUnit B.det) (k : ℕ) (hk : 2*k < n)
    (hpow : (twoForm R B)^(k+1) = 0) : (twoForm R B)^k = 0 := by
  have hrow (i : Fin n) :
      ExteriorAlgebra.ι R (coordinateVector R (B i)) * (twoForm R B)^k = 0 := by
    have h := congrArg (contraction R (Finsupp.lapply i)) hpow
    rw [contraction_twoForm_pow R B hB i k, map_zero] at h
    have hc := congrArg (fun x : CoordinateAlgebra R (Fin n) => invNat R (k+1) • x) h
    have hinv : invNat R (k+1) * (k+1 : R) = 1 := by
      simpa only [Nat.cast_add, Nat.cast_one] using invNat_mul_nat R (k+1) (by omega)
    rw [smul_smul, hinv, one_smul, smul_zero] at hc
    exact hc
  have hsurj : Function.Surjective B.vecMul :=
    Matrix.vecMul_surjective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det B).mpr hdet)
  apply eq_zero_of_coordinate_wedge_eq_zero R n (2*k) hk _
    (homogeneous_pow (twoForm_mem B) k)
  intro j
  obtain ⟨u, hu⟩ := hsurj (Pi.single j 1)
  have hv : coordinate R j = ∑ i, u i • coordinateVector R (B i) := by
    calc
      coordinate R j = coordinateVector R (Pi.single j 1) :=
        (FrobergFour.PfaffianHomotopy.coordinateVector_single R j).symm
      _ = coordinateVector R (Matrix.vecMul u B) := congrArg (coordinateVector R) hu.symm
      _ = _ := coordinateVector_vecMul R B u
  rw [hv, map_sum, Finset.sum_mul]
  simp only [map_smul, smul_mul_assoc, hrow, smul_zero, Finset.sum_const_zero]

lemma one_eq_zero_of_twoForm_pow_eq_zero (m : ℕ)
    (B : Matrix (Fin (2*m)) (Fin (2*m)) R) (hB : ∀ i j, B i j = -B j i)
    (hdet : IsUnit B.det) :
    ∀ k : ℕ, k ≤ m → (twoForm R B)^k = 0 → (1 : R) = 0 := by
  intro k
  induction k with
  | zero =>
      intro hk hz
      apply (ExteriorAlgebra.algebraMap_eq_zero_iff (CoordinateSpace R (Fin (2*m))) 1).mp
      simpa only [map_one, pow_zero] using hz
  | succ k ih =>
      intro hk hz
      exact ih (by omega) (twoForm_pow_eq_zero_descend R B hB hdet k (by omega) hz)

lemma one_eq_zero_of_pfaffian_eq_zero (m : ℕ)
    (B : Matrix (Fin (2*m)) (Fin (2*m)) R) (hB : ∀ i j, B i j = -B j i)
    (hdet : IsUnit B.det) (hpf : pfaffian R m B = 0) : (1 : R) = 0 := by
  have hform := top_scalar R (2*m) (pfaffianForm R m B)
  change pfaffianForm R m B = pfaffian R m B • topVolume R (2*m) at hform
  rw [hpf, zero_smul] at hform
  have h := congrArg (fun x : CoordinateAlgebra R (Fin (2*m)) =>
    (m.factorial : R) • x) (congrArg Subtype.val hform)
  have hinv : (m.factorial : R) * invNat R m.factorial = 1 := by
    rw [mul_comm, invNat_mul_nat R m.factorial (Nat.factorial_pos m)]
  simp only [pfaffianForm, smul_smul, hinv, one_smul, ZeroMemClass.coe_zero, smul_zero] at h
  exact one_eq_zero_of_twoForm_pow_eq_zero R m B hB hdet m le_rfl h

/-- An invertible even alternating matrix has a unit exterior Pfaffian.
This holds over arbitrary rational algebras, including rings with zero divisors. -/
theorem isUnit_pfaffian_of_isUnit_det (m : ℕ)
    (B : Matrix (Fin (2*m)) (Fin (2*m)) R) (hB : ∀ i j, B i j = -B j i)
    (hdet : IsUnit B.det) : IsUnit (pfaffian R m B) := by
  let I : Ideal R := Ideal.span {pfaffian R m B}
  let S := R ⧸ I
  let f : R →+* S := Ideal.Quotient.mk I
  let C : Matrix (Fin (2*m)) (Fin (2*m)) S := B.map f
  have hC : ∀ i j, C i j = -C j i := by
    intro i j
    change f (B i j) = -f (B j i)
    rw [hB i j, map_neg]
  have hdetC : IsUnit C.det := by
    have h : IsUnit (f B.det) := hdet.map f
    rw [f.map_det B] at h
    exact h
  have hpfC : pfaffian S m C = 0 := by
    have h0 : f (pfaffian R m B) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
    exact (FrobergFour.PfaffianHomotopy.map_pfaffian R f m B hB).symm.trans h0
  have hzero : (1 : S) = 0 :=
    one_eq_zero_of_pfaffian_eq_zero S m C hC hdetC hpfC
  apply Ideal.span_singleton_eq_top.mp
  apply I.eq_top_iff_one.mpr
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  simpa only [map_one] using hzero

theorem isUnit_pfaffian_of_isUnit_matrix (m : ℕ)
    (B : Matrix (Fin (2*m)) (Fin (2*m)) R) (hB : ∀ i j, B i j = -B j i)
    (hunit : IsUnit B) : IsUnit (pfaffian R m B) :=
  isUnit_pfaffian_of_isUnit_det R m B hB ((Matrix.isUnit_iff_isUnit_det B).mp hunit)

theorem isUnit_pfaffian_of_invertible (m : ℕ)
    (B : Matrix (Fin (2*m)) (Fin (2*m)) R) [Invertible B]
    (hB : ∀ i j, B i j = -B j i) : IsUnit (pfaffian R m B) :=
  isUnit_pfaffian_of_isUnit_det R m B hB (Matrix.isUnit_det_of_invertible B)

theorem pfaffian_ne_zero_of_isUnit_det [Nontrivial R] (m : ℕ)
    (B : Matrix (Fin (2*m)) (Fin (2*m)) R) (hB : ∀ i j, B i j = -B j i)
    (hdet : IsUnit B.det) : pfaffian R m B ≠ 0 :=
  (isUnit_pfaffian_of_isUnit_det R m B hB hdet).ne_zero

end FrobergFour.PfaffianDeterminant

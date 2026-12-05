module

public import FrobergFour.Pfaffian

/-!
Explicit Pfaffian cofactor homotopies, constructed by exterior multiplication.
The cofactor is the coefficient of `e_k ∧ e_i ∧ e_j ∧ ω^m/m!` in the ordered
volume form. Its identities follow from a rank-two update and the previously
proved maximal-Pfaffian kernel identity. No adjugate identity or exactness of
the Pfaffian complex is assumed here.
-/

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace FrobergFour.PfaffianHomotopy

open FrobergFour.Pfaffian
open scoped BigOperators

variable (R : Type*) [CommRing R] [Algebra ℚ R]

omit [Algebra ℚ R] in
theorem rawTwoForm_add {I : Type*} [Fintype I] (A B : I → I → R) :
    rawTwoForm R (fun i j => A i j + B i j) = rawTwoForm R A + rawTwoForm R B := by
  simp only [rawTwoForm, add_smul, Finset.sum_add_distrib]

omit [Algebra ℚ R] in
theorem rawTwoForm_sub {I : Type*} [Fintype I] (A B : I → I → R) :
    rawTwoForm R (fun i j => A i j - B i j) = rawTwoForm R A - rawTwoForm R B := by
  simp only [rawTwoForm, sub_smul, Finset.sum_sub_distrib]

omit [Algebra ℚ R] in
theorem rawTwoForm_rank_one {I : Type*} [Fintype I] (a b : I → R) :
    rawTwoForm R (fun i j => a i * b j) =
      ExteriorAlgebra.ι R (coordinateVector R a) *
        ExteriorAlgebra.ι R (coordinateVector R b) := by
  simp only [rawTwoForm, coordinateVector, map_sum, map_smul, Finset.sum_mul,
    Finset.mul_sum, smul_mul_assoc, mul_smul_comm, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [mul_comm]

def rankTwoUpdate {I : Type*} (B : I → I → R) (u v : I → R) : I → I → R :=
  fun i j => B i j + (u i * v j - v i * u j)

omit [Algebra ℚ R] in
theorem rankTwoUpdate_skew {I : Type*} (B : I → I → R)
    (hB : ∀ i j, B i j = -B j i) (u v : I → R) :
    ∀ i j, rankTwoUpdate R B u v i j = -rankTwoUpdate R B u v j i := by
  intro i j
  rw [rankTwoUpdate, rankTwoUpdate, hB i j]
  ring

theorem twoForm_rankTwoUpdate {I : Type*} [Fintype I]
    (B : I → I → R) (u v : I → R) :
    twoForm R (rankTwoUpdate R B u v) = twoForm R B +
      ExteriorAlgebra.ι R (coordinateVector R u) *
        ExteriorAlgebra.ι R (coordinateVector R v) := by
  unfold rankTwoUpdate
  rw [twoForm, rawTwoForm_add, rawTwoForm_sub,
    rawTwoForm_rank_one, rawTwoForm_rank_one,
    ι_mul_ι_neg (coordinateVector R v) (coordinateVector R u), sub_neg_eq_add,
    smul_add, smul_add, ← add_smul, invNat_two_add, one_smul]
  rfl

omit [Algebra ℚ R] in
theorem square_pair_zero {V : Type*} [AddCommGroup V] [Module R V] (u v : V) :
    (ExteriorAlgebra.ι R u * ExteriorAlgebra.ι R v) *
      (ExteriorAlgebra.ι R u * ExteriorAlgebra.ι R v) = 0 := by
  rw [mul_assoc, ← mul_assoc (ExteriorAlgebra.ι R v), ι_mul_ι_neg v u,
    neg_mul, mul_neg, ← mul_assoc, ← mul_assoc, ExteriorAlgebra.ι_sq_zero,
    zero_mul, zero_mul, neg_zero]

omit [Algebra ℚ R] in
theorem add_square_zero_pow {A : Type*} [Ring A] [Algebra R A]
    (b c : A) (hcomm : Commute b c) (hzero : c*c=0) (m : ℕ) :
    (b+c)^(m+1) = b^(m+1) + (m+1 : R) • (c*b^m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hprod : b*(c*b^m) = c*b^(m+1) := by
      rw [← mul_assoc, hcomm.eq, mul_assoc, ← pow_succ']
    have hnil : c*(c*b^m)=0 := by rw [← mul_assoc, hzero, zero_mul]
    rw [pow_succ', ih, mul_add, add_mul, add_mul, mul_smul_comm, mul_smul_comm,
      hprod, hnil, smul_zero, add_zero, ← pow_succ']
    push_cast
    module

theorem dividedPower_rankTwoUpdate {I : Type*} [Fintype I]
    (B : I → I → R) (u v : I → R) (m : ℕ) :
    (pfaffianForm R (m+1) (rankTwoUpdate R B u v)).val =
      (pfaffianForm R (m+1) B).val +
        (ExteriorAlgebra.ι R (coordinateVector R u) *
          ExteriorAlgebra.ι R (coordinateVector R v)) * (pfaffianForm R m B).val := by
  have hc : Commute (twoForm R B)
      (ExteriorAlgebra.ι R (coordinateVector R u) *
        ExteriorAlgebra.ι R (coordinateVector R v)) :=
    ((ι_commute_degree_two (R := R) (coordinateVector R u) (twoForm_mem B)).mul_left
      (ι_commute_degree_two (R := R) (coordinateVector R v) (twoForm_mem B))).symm
  simp only [pfaffianForm]
  rw [twoForm_rankTwoUpdate, add_square_zero_pow R _ _ hc (square_pair_zero R _ _) m,
    smul_add, smul_smul, invNat_factorial_mul]
  rw [mul_smul_comm]

/-- The signed exterior cofactor obtained by omitting the three displayed
coordinates. The repeated-coordinate entries vanish by alternatingness. -/
def cofactorMatrix (m : ℕ)
    (B : Matrix (Fin (2*(m+1)+1)) (Fin (2*(m+1)+1)) R)
    (i : Fin (2*(m+1)+1)) : Matrix (Fin (2*(m+1)+1)) (Fin (2*(m+1)+1)) R :=
  fun k j => topCoefficient R (2*(m+1)+1)
    (multiplyVector R (2*m+2) (coordinate R k)
      (multiplyVector R (2*m+1) (coordinate R i)
        (multiplyVector R (2*m) (coordinate R j) (pfaffianForm R m B))))

theorem signedMaximalPfaffians_eq_top (m : ℕ)
    (B : Matrix (Fin (2*m+1)) (Fin (2*m+1)) R)
    (hB : ∀ i j, B i j = -B j i) (k : Fin (2*m+1)) :
    signedMaximalPfaffians R m B k =
      topCoefficient R (2*m+1)
        (multiplyVector R (2*m) (coordinate R k) (pfaffianForm R m B)) := by
  rw [multiplyVector_pfaffian_minor R m B hB k, topCoefficient_insertCoordinate]
  rfl

omit [Algebra ℚ R] in
theorem coordinateVector_single {I : Type*} [Fintype I] [DecidableEq I] (i : I) :
    coordinateVector R (Pi.single i 1) = coordinate R i := by
  simp [coordinateVector, Pi.single_apply]

theorem maximal_rankTwoUpdate (m : ℕ)
    (B : Matrix (Fin (2*(m+1)+1)) (Fin (2*(m+1)+1)) R)
    (hB : ∀ i j, B i j = -B j i) (i : Fin (2*(m+1)+1))
    (x : Fin (2*(m+1)+1) → R) :
    signedMaximalPfaffians R (m+1) (rankTwoUpdate R B (Pi.single i 1) x) =
      signedMaximalPfaffians R (m+1) B + (cofactorMatrix R m B i).mulVec x := by
  funext k
  simp only [Pi.add_apply]
  rw [signedMaximalPfaffians_eq_top R (m+1) _ (rankTwoUpdate_skew R B hB _ _) k,
    signedMaximalPfaffians_eq_top R (m+1) B hB k]
  have hform : multiplyVector R (2*(m+1)) (coordinate R k)
      (pfaffianForm R (m+1) (rankTwoUpdate R B (Pi.single i 1) x)) =
      multiplyVector R (2*(m+1)) (coordinate R k) (pfaffianForm R (m+1) B) +
        ∑ j, x j • multiplyVector R (2*m+2) (coordinate R k)
          (multiplyVector R (2*m+1) (coordinate R i)
            (multiplyVector R (2*m) (coordinate R j) (pfaffianForm R m B))) := by
    apply Subtype.ext
    simp only [multiplyVector_coe, Submodule.coe_add, Submodule.coe_sum, Submodule.coe_smul,
      dividedPower_rankTwoUpdate]
    rw [coordinateVector_single]
    simp only [mul_add, coordinateVector, map_sum, map_smul, Finset.mul_sum, Finset.sum_mul,
      mul_smul_comm, smul_mul_assoc, mul_assoc]
  rw [hform, map_add, map_sum]
  simp only [map_smul, smul_eq_mul, Matrix.mulVec, dotProduct, cofactorMatrix]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [mul_comm]

omit [Algebra ℚ R] in
theorem triple_reverse {V : Type*} [AddCommGroup V] [Module R V]
    (u v w : V) (a : ExteriorAlgebra R V) :
    ExteriorAlgebra.ι R u * (ExteriorAlgebra.ι R v * (ExteriorAlgebra.ι R w * a)) =
      -(ExteriorAlgebra.ι R w * (ExteriorAlgebra.ι R v * (ExteriorAlgebra.ι R u * a))) := by
  calc
    _ = -(ExteriorAlgebra.ι R v *
        (ExteriorAlgebra.ι R u * (ExteriorAlgebra.ι R w * a))) := by
      rw [← mul_assoc, ι_mul_ι_neg u v, neg_mul, mul_assoc]
    _ = ExteriorAlgebra.ι R v *
        (ExteriorAlgebra.ι R w * (ExteriorAlgebra.ι R u * a)) := by
      rw [← mul_assoc (ExteriorAlgebra.ι R u), ι_mul_ι_neg u w,
        neg_mul, mul_neg, neg_neg, mul_assoc]
    _ = _ := by
      rw [← mul_assoc, ι_mul_ι_neg v w, neg_mul, mul_assoc]

theorem cofactorMatrix_skew (m : ℕ)
    (B : Matrix (Fin (2*(m+1)+1)) (Fin (2*(m+1)+1)) R)
    (i k j : Fin (2*(m+1)+1)) :
    cofactorMatrix R m B i k j = -cofactorMatrix R m B i j k := by
  have hform : multiplyVector R (2*m+2) (coordinate R k)
      (multiplyVector R (2*m+1) (coordinate R i)
        (multiplyVector R (2*m) (coordinate R j) (pfaffianForm R m B))) =
      -multiplyVector R (2*m+2) (coordinate R j)
        (multiplyVector R (2*m+1) (coordinate R i)
          (multiplyVector R (2*m) (coordinate R k) (pfaffianForm R m B))) := by
    apply Subtype.ext
    simp only [multiplyVector_coe, Submodule.coe_neg]
    exact triple_reverse R _ _ _ _
  unfold cofactorMatrix
  rw [hform, map_neg]

theorem cofactorMatrix_row_self (m : ℕ)
    (B : Matrix (Fin (2*(m+1)+1)) (Fin (2*(m+1)+1)) R)
    (i j : Fin (2*(m+1)+1)) : cofactorMatrix R m B i i j = 0 := by
  have hform : multiplyVector R (2*m+2) (coordinate R i)
      (multiplyVector R (2*m+1) (coordinate R i)
        (multiplyVector R (2*m) (coordinate R j) (pfaffianForm R m B))) = 0 := by
    apply Subtype.ext
    simp only [multiplyVector_coe, ZeroMemClass.coe_zero]
    rw [← mul_assoc, ExteriorAlgebra.ι_sq_zero, zero_mul]
  unfold cofactorMatrix
  rw [hform, map_zero]

theorem cofactorMatrix_col_self (m : ℕ)
    (B : Matrix (Fin (2*(m+1)+1)) (Fin (2*(m+1)+1)) R)
    (i j : Fin (2*(m+1)+1)) : cofactorMatrix R m B i j i = 0 := by
  rw [cofactorMatrix_skew, cofactorMatrix_row_self, neg_zero]

theorem skew_dot_mulVec_zero {I : Type*} [Fintype I]
    (H : Matrix I I R) (hH : ∀ i j, H i j = -H j i) (x : I → R) :
    dotProduct x (H.mulVec x) = 0 := by
  let z := dotProduct x (H.mulVec x)
  have hz : z = -z := by
    calc
      z = ∑ i, ∑ j, x i * H i j * x j := by
        simp [z, Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]
      _ = ∑ j, ∑ i, x i * H i j * x j := Finset.sum_comm
      _ = ∑ j, ∑ i, -(x j * H j i * x i) := by
        apply Finset.sum_congr rfl
        intro j _
        apply Finset.sum_congr rfl
        intro i _
        rw [hH i j]
        ring
      _ = -z := by simp [z, Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]
  have hadd : z + z = 0 := eq_neg_iff_add_eq_zero.mp hz
  change z = 0
  calc
    z = (invNat R 2 + invNat R 2) * z := by rw [invNat_two_add, one_mul]
    _ = invNat R 2 * (z + z) := by ring
    _ = 0 := by rw [hadd, mul_zero]

omit [Algebra ℚ R] in
theorem rankTwoUpdate_mulVec {I : Type*} [Fintype I]
    (B : Matrix I I R) (u v y : I → R) :
    Matrix.mulVec (rankTwoUpdate R B u v) y =
      B.mulVec y + (dotProduct v y) • u - (dotProduct u y) • v := by
  funext i
  simp only [rankTwoUpdate, Matrix.mulVec, dotProduct, Pi.add_apply, Pi.sub_apply,
    Pi.smul_apply, smul_eq_mul, add_mul, sub_mul, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
  ring

/-- The exterior cofactor matrix is a scalar homotopy on column vectors. -/
theorem cofactorMatrix_action (m : ℕ)
    (B : Matrix (Fin (2*(m+1)+1)) (Fin (2*(m+1)+1)) R)
    (hB : ∀ i j, B i j = -B j i) (i : Fin (2*(m+1)+1))
    (x : Fin (2*(m+1)+1) → R) :
    B.mulVec ((cofactorMatrix R m B i).mulVec x) =
      (signedMaximalPfaffians R (m+1) B i) • x -
        (dotProduct x (signedMaximalPfaffians R (m+1) B)) • Pi.single i 1 := by
  let p := signedMaximalPfaffians R (m+1) B
  let H := cofactorMatrix R m B i
  let u : Fin (2*(m+1)+1) → R := Pi.single i 1
  have hquadratic : dotProduct x (H.mulVec x) = 0 :=
    skew_dot_mulVec_zero R H (cofactorMatrix_skew R m B i) x
  have hrow : H.mulVec x i = 0 := by
    simp [H, Matrix.mulVec, dotProduct, cofactorMatrix_row_self]
  have hsupport : dotProduct u (H.mulVec x) = 0 := by
    simpa [u, dotProduct, Pi.single_apply] using hrow
  have hup := signedMaximalPfaffians_kernel R (m+1) (rankTwoUpdate R B u x)
    (rankTwoUpdate_skew R B hB u x)
  rw [maximal_rankTwoUpdate R m B hB i x, Matrix.mulVec_add,
    rankTwoUpdate_mulVec, rankTwoUpdate_mulVec,
    signedMaximalPfaffians_kernel R (m+1) B hB, hquadratic, hsupport] at hup
  have hup' : (dotProduct x p) • u - p i • x + B.mulVec (H.mulVec x) = 0 := by
    simpa only [p, H, u, zero_add, zero_smul, add_zero, sub_zero, dotProduct,
      Pi.single_apply, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true, one_mul] using hup
  apply eq_sub_iff_add_eq.mpr
  apply sub_eq_zero.mp
  calc
    B.mulVec (H.mulVec x) + (dotProduct x p) • u - p i • x =
        (dotProduct x p) • u - p i • x + B.mulVec (H.mulVec x) := by abel
    _ = 0 := hup'

/-- The first matrix identity of the maximal-Pfaffian scalar homotopy. -/
theorem matrix_mul_cofactorMatrix (m : ℕ)
    (B : Matrix (Fin (2*(m+1)+1)) (Fin (2*(m+1)+1)) R)
    (hB : ∀ i j, B i j = -B j i) (i : Fin (2*(m+1)+1)) :
    B * cofactorMatrix R m B i =
      (signedMaximalPfaffians R (m+1) B i) • 1 -
        Matrix.vecMulVec (Pi.single i 1) (signedMaximalPfaffians R (m+1) B) := by
  ext k j
  have h := congrFun (cofactorMatrix_action R m B hB i (Pi.single j 1)) k
  simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, Pi.single_apply,
    Matrix.one_apply, Matrix.vecMulVec, mul_comm, mul_left_comm, mul_assoc] using h

/-- The second matrix identity of the maximal-Pfaffian scalar homotopy. -/
theorem cofactorMatrix_mul_matrix (m : ℕ)
    (B : Matrix (Fin (2*(m+1)+1)) (Fin (2*(m+1)+1)) R)
    (hB : ∀ i j, B i j = -B j i) (i : Fin (2*(m+1)+1)) :
    cofactorMatrix R m B i * B =
      (signedMaximalPfaffians R (m+1) B i) • 1 -
        Matrix.vecMulVec (signedMaximalPfaffians R (m+1) B) (Pi.single i 1) := by
  have hBT : B.transpose = -B := by ext j k; exact hB k j
  have hHT : (cofactorMatrix R m B i).transpose = -cofactorMatrix R m B i := by
    ext j k
    exact cofactorMatrix_skew R m B i k j
  have h := congrArg Matrix.transpose (matrix_mul_cofactorMatrix R m B hB i)
  simpa only [Matrix.transpose_mul, hBT, hHT, neg_mul_neg,
    Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_one,
    Matrix.transpose_vecMulVec] using h

section Naturality

variable {S : Type*} [CommRing S] [Algebra ℚ S]

theorem map_pfaffian (f : R →+* S) (m : ℕ)
    (B : Fin (2*m) → Fin (2*m) → R) (hB : ∀ i j, B i j = -B j i) :
    f (pfaffian R m B) = pfaffian S m (fun i j => f (B i j)) := by
  induction m with
  | zero => rw [pfaffian_zero, map_one, pfaffian_zero]
  | succ m ih =>
    rw [pfaffian_succ R m B hB, map_sum,
      pfaffian_succ S m _ (by intro i j; rw [hB, map_neg])]
    apply Finset.sum_congr rfl
    intro j _
    simp only [signedMaximalPfaffians, map_mul, map_pow, map_neg, map_one]
    rw [ih _ (fun k l => hB _ _)]

theorem map_signedMaximalPfaffians (f : R →+* S) (m : ℕ)
    (B : Matrix (Fin (2*m+1)) (Fin (2*m+1)) R)
    (hB : ∀ i j, B i j = -B j i) (i : Fin (2*m+1)) :
    f (signedMaximalPfaffians R m B i) =
      signedMaximalPfaffians S m (fun k l => f (B k l)) i := by
  simp only [signedMaximalPfaffians, map_mul, map_pow, map_neg, map_one]
  rw [map_pfaffian R f m _ (fun k l => hB _ _)]

theorem cofactorMatrix_eq_difference (m : ℕ)
    (B : Matrix (Fin (2*(m+1)+1)) (Fin (2*(m+1)+1)) R)
    (hB : ∀ i j, B i j = -B j i) (i k j : Fin (2*(m+1)+1)) :
    cofactorMatrix R m B i k j =
      signedMaximalPfaffians R (m+1)
        (rankTwoUpdate R B (Pi.single i 1) (Pi.single j 1)) k -
      signedMaximalPfaffians R (m+1) B k := by
  have h := congrFun (maximal_rankTwoUpdate R m B hB i (Pi.single j 1)) k
  have h' : signedMaximalPfaffians R (m+1)
        (rankTwoUpdate R B (Pi.single i 1) (Pi.single j 1)) k =
      signedMaximalPfaffians R (m+1) B k + cofactorMatrix R m B i k j := by
    simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using h
  rw [h']
  ring

theorem map_cofactorMatrix (f : R →+* S) (m : ℕ)
    (B : Matrix (Fin (2*(m+1)+1)) (Fin (2*(m+1)+1)) R)
    (hB : ∀ i j, B i j = -B j i) (i k j : Fin (2*(m+1)+1)) :
    f (cofactorMatrix R m B i k j) =
      cofactorMatrix S m (fun a b => f (B a b)) i k j := by
  rw [cofactorMatrix_eq_difference R m B hB i k j, map_sub,
    map_signedMaximalPfaffians R f (m+1) _ (rankTwoUpdate_skew R B hB _ _),
    map_signedMaximalPfaffians R f (m+1) B hB]
  have hmap : (fun a b => f (rankTwoUpdate R B (Pi.single i 1) (Pi.single j 1) a b)) =
      rankTwoUpdate S (fun a b => f (B a b)) (Pi.single i 1) (Pi.single j 1) := by
    funext a b
    have hs : ∀ (a b : Fin (2*(m+1)+1)),
        f ((Pi.single a 1 : Fin (2*(m+1)+1) → R) b) =
          (Pi.single a 1 : Fin (2*(m+1)+1) → S) b := by
      intro c d
      by_cases h : d = c <;> simp [h]
    simp only [rankTwoUpdate, map_add, map_sub, map_mul, hs]
  rw [hmap]
  exact (cofactorMatrix_eq_difference S m _ (by intro a b; rw [hB, map_neg]) i k j).symm

end Naturality

section LinearMaps

variable {I : Type*} [Fintype I]

/-- A column, as a map from the ground ring. -/
def columnMap (p : I → R) : R →ₗ[R] (I → R) := LinearMap.smulRight LinearMap.id p

/-- A row, as a map to the ground ring. -/
def rowMap (p : I → R) : (I → R) →ₗ[R] R := dotProductBilin R R p

omit [Algebra ℚ R] [Fintype I] in
@[simp] theorem columnMap_apply (p : I → R) (a : R) : columnMap R p a = a • p := rfl
omit [Algebra ℚ R] in
@[simp] theorem rowMap_apply (p x : I → R) : rowMap R p x = dotProduct p x := rfl

/-- Scalar null homotopy at the term immediately before the Pfaffian row. -/
theorem scalarHomotopy_at_row (m : ℕ)
    (B : Matrix (Fin (2*(m+1)+1)) (Fin (2*(m+1)+1)) R)
    (hB : ∀ i j, B i j = -B j i) (i : Fin (2*(m+1)+1)) :
    B.mulVecLin.comp (cofactorMatrix R m B i).mulVecLin +
      (columnMap R (Pi.single i 1)).comp (rowMap R (signedMaximalPfaffians R (m+1) B)) =
        signedMaximalPfaffians R (m+1) B i • LinearMap.id := by
  apply LinearMap.ext
  intro x
  change B.mulVec ((cofactorMatrix R m B i).mulVec x) +
    (dotProduct (signedMaximalPfaffians R (m+1) B) x) • Pi.single i 1 =
      signedMaximalPfaffians R (m+1) B i • x
  rw [cofactorMatrix_action R m B hB i, dotProduct_comm (signedMaximalPfaffians R (m+1) B) x,
    sub_add_cancel]

/-- Scalar null homotopy at the term immediately after the Pfaffian column. -/
theorem scalarHomotopy_at_column (m : ℕ)
    (B : Matrix (Fin (2*(m+1)+1)) (Fin (2*(m+1)+1)) R)
    (hB : ∀ i j, B i j = -B j i) (i : Fin (2*(m+1)+1)) :
    (columnMap R (signedMaximalPfaffians R (m+1) B)).comp (rowMap R (Pi.single i 1)) +
      (cofactorMatrix R m B i).mulVecLin.comp B.mulVecLin =
        signedMaximalPfaffians R (m+1) B i • LinearMap.id := by
  apply LinearMap.ext
  intro x
  change (dotProduct (Pi.single i 1) x) • signedMaximalPfaffians R (m+1) B +
    (cofactorMatrix R m B i).mulVec (B.mulVec x) =
      signedMaximalPfaffians R (m+1) B i • x
  rw [Matrix.mulVec_mulVec, cofactorMatrix_mul_matrix R m B hB i, Matrix.sub_mulVec,
    Matrix.smul_mulVec, Matrix.one_mulVec]
  have houter : (Matrix.vecMulVec (signedMaximalPfaffians R (m+1) B)
      (Pi.single i 1)).mulVec x =
      (dotProduct (Pi.single i 1) x) • signedMaximalPfaffians R (m+1) B := by
    ext k
    simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec, Matrix.of_apply, Pi.smul_apply,
      smul_eq_mul, mul_assoc, ← Finset.mul_sum]
    exact mul_comm _ _
  rw [houter]
  abel

/-- The same homotopy at the terminal ground-ring term. -/
theorem scalarHomotopy_at_bottom (m : ℕ)
    (B : Matrix (Fin (2*(m+1)+1)) (Fin (2*(m+1)+1)) R)
    (i : Fin (2*(m+1)+1)) :
    (rowMap R (signedMaximalPfaffians R (m+1) B)).comp (columnMap R (Pi.single i 1)) =
      signedMaximalPfaffians R (m+1) B i • LinearMap.id := by
  apply LinearMap.ext
  intro x
  simp [rowMap, columnMap, dotProduct, Pi.single_apply, mul_comm]

/-- The same homotopy at the initial ground-ring term. -/
theorem scalarHomotopy_at_top (m : ℕ)
    (B : Matrix (Fin (2*(m+1)+1)) (Fin (2*(m+1)+1)) R)
    (i : Fin (2*(m+1)+1)) :
    (rowMap R (Pi.single i 1)).comp (columnMap R (signedMaximalPfaffians R (m+1) B)) =
      signedMaximalPfaffians R (m+1) B i • LinearMap.id := by
  apply LinearMap.ext
  intro x
  simp [rowMap, columnMap, dotProduct, Pi.single_apply, mul_comm]

/-- The Pfaffian column followed by the alternating matrix is zero. -/
theorem matrix_comp_columnMap (m : ℕ)
    (B : Matrix (Fin (2*m+1)) (Fin (2*m+1)) R)
    (hB : ∀ i j, B i j = -B j i) :
    B.mulVecLin.comp (columnMap R (signedMaximalPfaffians R m B)) = 0 := by
  apply LinearMap.ext
  intro x
  change B.mulVec (x • signedMaximalPfaffians R m B) = 0
  rw [Matrix.mulVec_smul, signedMaximalPfaffians_kernel R m B hB, smul_zero]

/-- The alternating matrix followed by the Pfaffian row is zero. -/
theorem rowMap_comp_matrix (m : ℕ)
    (B : Matrix (Fin (2*m+1)) (Fin (2*m+1)) R)
    (hB : ∀ i j, B i j = -B j i) :
    (rowMap R (signedMaximalPfaffians R m B)).comp B.mulVecLin = 0 := by
  apply LinearMap.ext
  intro x
  change dotProduct (signedMaximalPfaffians R m B) (B.mulVec x) = 0
  rw [Matrix.dotProduct_mulVec, signedMaximalPfaffians_vecMul R m B hB]
  simp

end LinearMaps

section Homogeneity

variable {K σ : Type*} [Field K] [CharZero K] [Finite σ]

omit [CharZero K] [Finite σ] in
theorem optionEquivLeft_rename (q : MvPolynomial σ K) :
    MvPolynomial.optionEquivLeft K σ (MvPolynomial.rename some q) = Polynomial.C q := by
  induction q using MvPolynomial.induction_on with
  | C a => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | mul_X a i ha => simp only [map_mul, MvPolynomial.rename_X,
      MvPolynomial.optionEquivLeft_X_some, ha]

set_option backward.isDefEq.respectTransparency true in
set_option maxHeartbeats 300000 in
/-- Exterior cofactors of a matrix of degree-`e` forms have degree `m*e`.
For linear entries this is the homotopy degree one below the maximal Pfaffians. -/
theorem cofactorMatrix_isHomogeneous (m e : ℕ)
    (B : Matrix (Fin (2*(m+1)+1)) (Fin (2*(m+1)+1)) (MvPolynomial σ K))
    (hB : ∀ a b, B a b = -B b a)
    (hdegree : ∀ a b, (B a b).IsHomogeneous e)
    (i k j : Fin (2*(m+1)+1)) :
    (cofactorMatrix (MvPolynomial σ K) m B i k j).IsHomogeneous (m*e) := by
  classical
  let S := MvPolynomial (Option σ) K
  let f : MvPolynomial σ K →+* S := (MvPolynomial.rename some).toRingHom
  let D : Matrix (Fin (2*(m+1)+1)) (Fin (2*(m+1)+1)) S := fun a b => f (B a b)
  let T : S := MvPolynomial.X none ^ e
  let v : Fin (2*(m+1)+1) → S := T • Pi.single j 1
  have hD : ∀ a b, D a b = -D b a := by
    intro a b
    dsimp [D]
    rw [hB a b, map_neg]
  have hDdegree : ∀ a b, (D a b).IsHomogeneous e := by
    intro a b
    exact (hdegree a b).rename_isHomogeneous
  have hT : T.IsHomogeneous e := MvPolynomial.isHomogeneous_X_pow none e
  have hc (a b : Fin (2*(m+1)+1)) : ((Pi.single a 1 : Fin (2*(m+1)+1) → S) b).IsHomogeneous 0 := by
    by_cases hab : b = a
    · simpa [Pi.single_apply, hab] using (MvPolynomial.isHomogeneous_one (R := K) (σ := Option σ))
    · simp only [Pi.single_eq_of_ne hab]
      exact MvPolynomial.isHomogeneous_zero _ _ _
  have hv (a : Fin (2*(m+1)+1)) : (v a).IsHomogeneous e := by
    simpa only [v, Pi.smul_apply, smul_eq_mul, add_zero] using hT.mul (hc j a)
  have hupdate : ∀ a b, (rankTwoUpdate S D (Pi.single i 1) v a b).IsHomogeneous e := by
    intro a b
    change (D a b + ((Pi.single i 1 : Fin (2*(m+1)+1) → S) a * v b -
      v a * (Pi.single i 1 : Fin (2*(m+1)+1) → S) b)).IsHomogeneous e
    have hl : ((Pi.single i 1 : Fin (2*(m+1)+1) → S) a * v b).IsHomogeneous e := by
      simpa only [zero_add] using (hc i a).mul (hv b)
    have hr : (v a * (Pi.single i 1 : Fin (2*(m+1)+1) → S) b).IsHomogeneous e := by
      simpa only [add_zero] using (hv a).mul (hc i b)
    exact (hDdegree a b).add (hl.sub hr)
  have hp := (signedMaximalPfaffians_isHomogeneous (m+1) e _
    (rankTwoUpdate_skew S D hD (Pi.single i 1) v) hupdate k).sub
      (signedMaximalPfaffians_isHomogeneous (m+1) e D hD hDdegree k)
  have hdiff : signedMaximalPfaffians S (m+1) (rankTwoUpdate S D (Pi.single i 1) v) k -
      signedMaximalPfaffians S (m+1) D k =
      T * f (cofactorMatrix (MvPolynomial σ K) m B i k j) := by
    have h := congrFun (maximal_rankTwoUpdate S m D hD i v) k
    rw [h, Pi.add_apply, add_sub_cancel_left]
    rw [map_cofactorMatrix (MvPolynomial σ K) f m B hB i k j]
    simp [v, Matrix.mulVec, dotProduct, Pi.single_apply, D, mul_comm]
  rw [hdiff] at hp
  let q := cofactorMatrix (MvPolynomial σ K) m B i k j
  have hpoly : ((MvPolynomial.optionEquivLeft K σ).symm
      (Polynomial.X ^ e * Polynomial.C q)).IsHomogeneous ((m+1)*e) := by
    have heq : (MvPolynomial.optionEquivLeft K σ).symm
        (Polynomial.X ^ e * Polynomial.C q) = T * f q := by
      apply (MvPolynomial.optionEquivLeft K σ).injective
      rw [AlgEquiv.apply_symm_apply, map_mul]
      change Polynomial.X ^ e * Polynomial.C q =
        (MvPolynomial.optionEquivLeft K σ) (MvPolynomial.X none ^ e) *
          (MvPolynomial.optionEquivLeft K σ) (MvPolynomial.rename some q)
      rw [map_pow, MvPolynomial.optionEquivLeft_X_none, optionEquivLeft_rename]
    rw [heq]
    exact hp
  have hcoeff := MvPolynomial.IsHomogeneous.coeff_isHomogeneous_of_optionEquivLeft_symm
    hpoly e (m*e) (by ring)
  simpa only [Polynomial.coeff_mul_C, Polynomial.coeff_X_pow_self, one_mul] using hcoeff

theorem cofactorMatrix_linear (m : ℕ)
    (B : Matrix (Fin (2*(m+1)+1)) (Fin (2*(m+1)+1)) (MvPolynomial σ K))
    (hB : ∀ a b, B a b = -B b a)
    (hdegree : ∀ a b, (B a b).IsHomogeneous 1)
    (i k j : Fin (2*(m+1)+1)) :
    (cofactorMatrix (MvPolynomial σ K) m B i k j).IsHomogeneous m := by
  simpa only [Nat.mul_one] using cofactorMatrix_isHomogeneous m 1 B hB hdegree i k j

end Homogeneity

end FrobergFour.PfaffianHomotopy

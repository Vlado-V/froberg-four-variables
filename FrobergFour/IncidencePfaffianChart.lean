module

public import FrobergFour.IncidenceCoordinates
public import FrobergFour.PfaffianBlock
public import FrobergFour.PfaffianDeterminant

/-!
The actual maximal-Pfaffian ideal on a Schur chart.

This combines determinant-one Schur congruence with proved Pfaffian
covariance and the even-block/three-block product formula. The resulting
ideal equality is scheme theoretic, over the coefficient ring itself.
-/

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace FrobergFour.Incidence

open Matrix
open FrobergFour.Pfaffian FrobergFour.PfaffianCongruence

variable (R : Type*) [CommRing R] [Algebra ℚ R]

/-- Put a Schur-chart matrix in the conventional `Fin` coordinate order. -/
def schurChartMatrix (m : ℕ) (A : Matrix (Fin (2*m)) (Fin (2*m)) R)
    (B : Matrix (Fin (2*m)) (Fin 3) R) (D : Matrix (Fin 3) (Fin 3) R)
    (e : Fin (2*m+3) ≃ Fin (2*m) ⊕ Fin 3) :
    Matrix (Fin (2*m+3)) (Fin (2*m+3)) R :=
  (fromBlocks A B (-B.transpose) D).submatrix e e

omit [Algebra ℚ R] in
theorem schurChartMatrix_skew (m : ℕ) (A : Matrix (Fin (2*m)) (Fin (2*m)) R)
    (B : Matrix (Fin (2*m)) (Fin 3) R) (D : Matrix (Fin 3) (Fin 3) R)
    (e : Fin (2*m+3) ≃ Fin (2*m) ⊕ Fin 3)
    (hA : A.transpose = -A) (hD : D.transpose = -D) :
    ∀ i j, schurChartMatrix R m A B D e i j =
      -schurChartMatrix R m A B D e j i := by
  intro i j
  change fromBlocks A B (-B.transpose) D (e i) (e j) =
    -fromBlocks A B (-B.transpose) D (e j) (e i)
  cases hi : e i with
  | inl a =>
    cases hj : e j with
    | inl b => exact congrArg (fun M => M b a) hA
    | inr b => simp
  | inr a =>
    cases hj : e j with
    | inl b => simp
    | inr b => exact congrArg (fun M => M b a) hD

omit [Algebra ℚ R] in
/-- Congruence in arbitrary `Fin` coordinate order. -/
theorem schurChartMatrix_congruence (m : ℕ)
    (A : Matrix (Fin (2*m)) (Fin (2*m)) R) [Invertible A]
    (B : Matrix (Fin (2*m)) (Fin 3) R) (D : Matrix (Fin 3) (Fin 3) R)
    (e : Fin (2*m+3) ≃ Fin (2*m) ⊕ Fin 3) (hA : A.transpose = -A) :
    let P := (schurEliminator A B).submatrix e e
    P.transpose * schurChartMatrix R m A B D e * P =
      PfaffianBlock.blockThree R m A (skewSchur A B D) e := by
  dsimp only
  simp only [schurChartMatrix, Matrix.transpose_submatrix,
    Matrix.submatrix_mul_equiv, skewSchur_congruence A B D hA,
    PfaffianBlock.blockThree]

/-- The local Pfaffian ideal is precisely the three Schur equations. -/
theorem maximalPfaffianIdeal_schur (m : ℕ)
    (A : Matrix (Fin (2*m)) (Fin (2*m)) R) [Invertible A]
    (B : Matrix (Fin (2*m)) (Fin 3) R) (D : Matrix (Fin 3) (Fin 3) R)
    (e : Fin (2*m+3) ≃ Fin (2*m) ⊕ Fin 3)
    (hA : A.transpose = -A) (hD : D.transpose = -D) :
    Ideal.span (Set.range (signedMaximalPfaffians R (m+1)
      (schurChartMatrix R m A B D e))) =
      Ideal.span ({skewSchur A B D 0 1, skewSchur A B D 0 2,
        skewSchur A B D 1 2} : Set R) := by
  let P := (schurEliminator A B).submatrix e e
  have hP : IsUnit P := by
    apply (Matrix.isUnit_iff_isUnit_det P).mpr
    rw [Matrix.det_submatrix_equiv_self, schurEliminator_det]
    exact isUnit_one
  have hskew := schurChartMatrix_skew R m A B D e hA hD
  have hS := skewSchur_transpose A B D hA hD
  have hpf : IsUnit (pfaffian R m A) :=
    PfaffianDeterminant.isUnit_pfaffian_of_invertible R m A
      (fun i j => congrArg (fun M => M j i) hA)
  calc
    _ = Ideal.span (Set.range (signedMaximalPfaffians R (m+1)
        (P.transpose * schurChartMatrix R m A B D e * P))) :=
      (maximalPfaffianIdeal_congruence R (m+1) P _ hP hskew).symm
    _ = Ideal.span (Set.range (signedMaximalPfaffians R (m+1)
        (PfaffianBlock.blockThree R m A (skewSchur A B D) e))) := by
      rw [show P.transpose * schurChartMatrix R m A B D e * P =
        PfaffianBlock.blockThree R m A (skewSchur A B D) e from
          schurChartMatrix_congruence R m A B D e hA]
    _ = _ := PfaffianBlock.maximalPfaffianIdeal_blockThree_entries R m A _
      (fun i j => congrArg (fun M => M j i) hA)
      (fun i j => congrArg (fun M => M j i) hS) e hpf

/-- The three free upper entries are actual polynomial variables. -/
def polynomialSchurChartMatrix (m : ℕ)
    (A : Matrix (Fin (2*m)) (Fin (2*m)) R)
    (B : Matrix (Fin (2*m)) (Fin 3) R)
    (e : Fin (2*m+3) ≃ Fin (2*m) ⊕ Fin 3) :
    Matrix (Fin (2*m+3)) (Fin (2*m+3)) (MvPolynomial (Fin 3) R) :=
  schurChartMatrix (MvPolynomial (Fin 3) R) m (A.map MvPolynomial.C)
    (B.map MvPolynomial.C)
    (alternatingThree (MvPolynomial.X 0) (MvPolynomial.X 1) (MvPolynomial.X 2)) e

/-- The Pfaffian ideal of this genuine polynomial matrix. -/
def polynomialPfaffianChartIdeal (m : ℕ)
    (A : Matrix (Fin (2*m)) (Fin (2*m)) R)
    (B : Matrix (Fin (2*m)) (Fin 3) R)
    (e : Fin (2*m+3) ≃ Fin (2*m) ⊕ Fin 3) : Ideal (MvPolynomial (Fin 3) R) :=
  Ideal.span (Set.range (signedMaximalPfaffians (MvPolynomial (Fin 3) R) (m+1)
    (polynomialSchurChartMatrix R m A B e)))

omit [Algebra ℚ R] in
theorem map_polynomialSchurChartMatrix {S : Type*} [CommRing S] [Algebra ℚ S]
    (f : R →+* S) (m : ℕ) (A : Matrix (Fin (2*m)) (Fin (2*m)) R)
    (B : Matrix (Fin (2*m)) (Fin 3) R)
    (e : Fin (2*m+3) ≃ Fin (2*m) ⊕ Fin 3) :
    (polynomialSchurChartMatrix R m A B e).map (MvPolynomial.map f) =
      polynomialSchurChartMatrix S m (A.map f) (B.map f) e := by
  funext i j
  change MvPolynomial.map f
    (Matrix.fromBlocks (A.map MvPolynomial.C) (B.map MvPolynomial.C)
      (-(B.map MvPolynomial.C).transpose)
      (alternatingThree (MvPolynomial.X 0) (MvPolynomial.X 1) (MvPolynomial.X 2)) (e i) (e j)) =
      Matrix.fromBlocks ((A.map f).map MvPolynomial.C) ((B.map f).map MvPolynomial.C)
        (-((B.map f).map MvPolynomial.C).transpose)
        (alternatingThree (MvPolynomial.X 0) (MvPolynomial.X 1) (MvPolynomial.X 2)) (e i) (e j)
  cases hi : e i with
  | inl a =>
    cases hj : e j with
    | inl b => simp
    | inr b => simp
  | inr a =>
    cases hj : e j with
    | inl b => simp
    | inr b =>
      fin_cases a <;> fin_cases b <;> simp [alternatingThree]

/-- The actual chart ideal commutes with arbitrary coefficient base change. -/
theorem map_polynomialPfaffianChartIdeal {S : Type*} [CommRing S] [Algebra ℚ S]
    (f : R →+* S) (m : ℕ) (A : Matrix (Fin (2*m)) (Fin (2*m)) R)
    (B : Matrix (Fin (2*m)) (Fin 3) R)
    (e : Fin (2*m+3) ≃ Fin (2*m) ⊕ Fin 3) (hA : A.transpose = -A) :
    (polynomialPfaffianChartIdeal R m A B e).map (MvPolynomial.map f) =
      polynomialPfaffianChartIdeal S m (A.map f) (B.map f) e := by
  have hM := schurChartMatrix_skew (MvPolynomial (Fin 3) R) m
    (A.map MvPolynomial.C) (B.map MvPolynomial.C)
    (alternatingThree (MvPolynomial.X 0) (MvPolynomial.X 1) (MvPolynomial.X 2)) e
    (by
      funext i j
      change MvPolynomial.C (A j i) = -MvPolynomial.C (A i j)
      rw [show A j i = -A i j from congrArg (fun M => M i j) hA, map_neg])
    (alternatingThree_transpose _ _ _)
  change ∀ i j, polynomialSchurChartMatrix R m A B e i j =
    -polynomialSchurChartMatrix R m A B e j i at hM
  unfold polynomialPfaffianChartIdeal
  rw [Ideal.map_span, ← Set.range_comp]
  congr 1
  apply congrArg Set.range
  funext i
  simp only [Function.comp_apply]
  rw [PfaffianHomotopy.map_signedMaximalPfaffians _ (MvPolynomial.map f) (m+1)
    (polynomialSchurChartMatrix R m A B e) hM i]
  have hm := map_polynomialSchurChartMatrix R f m A B e
  change (polynomialSchurChartMatrix R m A B e).map (MvPolynomial.map f) = _ at hm
  rw [← hm]
  rfl

/-- Actual maximal Pfaffians eliminate the three independent upper-entry
variables; this is an equality of ideals, with no set-theoretic radical. -/
theorem polynomialPfaffianChartIdeal_eq_solved (m : ℕ)
    (A : Matrix (Fin (2*m)) (Fin (2*m)) R) [Invertible A]
    (B : Matrix (Fin (2*m)) (Fin 3) R)
    (e : Fin (2*m+3) ≃ Fin (2*m) ⊕ Fin 3) (hA : A.transpose = -A) :
    polynomialPfaffianChartIdeal R m A B e = solvedIdeal (schurSolvedValues A B) := by
  let := polynomialPivotInvertible A
  have hA' : (A.map (MvPolynomial.C : R →+* MvPolynomial (Fin 3) R)).transpose =
      -(A.map MvPolynomial.C) := by
    funext i j
    change MvPolynomial.C (A j i) = -MvPolynomial.C (A i j)
    rw [show A j i = -A i j from congrArg (fun M => M i j) hA, map_neg]
  have h := maximalPfaffianIdeal_schur (MvPolynomial (Fin 3) R) m
    (A.map MvPolynomial.C) (B.map MvPolynomial.C)
    (alternatingThree (MvPolynomial.X 0) (MvPolynomial.X 1) (MvPolynomial.X 2))
    e hA' (alternatingThree_transpose _ _ _)
  change polynomialPfaffianChartIdeal R m A B e = _ at h
  rw [← polynomialSchur_eq_skewSchur A B] at h
  rw [h, ← range_threeEntries, polynomialSchur_upperIdeal]

/-- The coordinate ring of the actual Pfaffian chart is the ring of its
remaining coefficients. This includes the coefficient localizations that
make the chosen even pivot invertible. -/
def polynomialPfaffianChartQuotientEquiv (m : ℕ)
    (A : Matrix (Fin (2*m)) (Fin (2*m)) R) [Invertible A]
    (B : Matrix (Fin (2*m)) (Fin 3) R)
    (e : Fin (2*m+3) ≃ Fin (2*m) ⊕ Fin 3) (hA : A.transpose = -A) :
    (MvPolynomial (Fin 3) R ⧸ polynomialPfaffianChartIdeal R m A B e) ≃ₐ[R] R :=
  (Ideal.quotientEquivAlgOfEq R
    (polynomialPfaffianChartIdeal_eq_solved R m A B e hA)).trans
      (solvedQuotientEquiv (schurSolvedValues A B))

/-- Primeness of the actual Pfaffian chart follows from the coefficient
domain and the explicit elimination isomorphism. -/
theorem polynomialPfaffianChartIdeal_isPrime [IsDomain R] (m : ℕ)
    (A : Matrix (Fin (2*m)) (Fin (2*m)) R) [Invertible A]
    (B : Matrix (Fin (2*m)) (Fin 3) R)
    (e : Fin (2*m+3) ≃ Fin (2*m) ⊕ Fin 3) (hA : A.transpose = -A) :
    (polynomialPfaffianChartIdeal R m A B e).IsPrime := by
  rw [polynomialPfaffianChartIdeal_eq_solved R m A B e hA]
  exact solvedIdeal_isPrime _

theorem polynomialPfaffianChartQuotient_isDomain [IsDomain R] (m : ℕ)
    (A : Matrix (Fin (2*m)) (Fin (2*m)) R) [Invertible A]
    (B : Matrix (Fin (2*m)) (Fin 3) R)
    (e : Fin (2*m+3) ≃ Fin (2*m) ⊕ Fin 3) (hA : A.transpose = -A) :
    IsDomain (MvPolynomial (Fin 3) R ⧸ polynomialPfaffianChartIdeal R m A B e) :=
  (Ideal.Quotient.isDomain_iff_prime _).mpr
    (polynomialPfaffianChartIdeal_isPrime R m A B e hA)

end FrobergFour.Incidence

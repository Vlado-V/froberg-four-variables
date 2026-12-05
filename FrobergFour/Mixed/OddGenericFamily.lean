module

public import FrobergFour.PfaffianHomotopy
public import FrobergFour.Mixed.Multiplication
public import FrobergFour.Mixed.CoordinateSection
public import FrobergFour.Mixed.OddPlaneSpecialization

/-! The independently parameterized alternating matrix, six Pfaffian
combinations, and their linear factors in the odd part of Lemma B.3. -/

@[expose] public section

noncomputable section

namespace FrobergFourMixed.OddGenericFamily

open MvPolynomial FrobergFour.Pfaffian FrobergFour.PfaffianHomotopy
open scoped BigOperators

abbrev Row (d : ℕ) := Fin (2 * d + 1)

inductive Parameter (d n : ℕ)
  | block : Row d → Row d → Fin n → Parameter d n
  | combination : Fin 6 → Row d → Parameter d n
  | factor : Fin 6 → ℕ → Fin n → Parameter d n
  deriving DecidableEq

abbrev CoeffRing (K : Type*) [CommRing K] (d n : ℕ) := MvPolynomial (Parameter d n) K

def linearPolynomial {R : Type*} [CommSemiring R] {n : ℕ} (a : Fin n → R) :
    MvPolynomial (Fin n) R := ∑ k, C (a k) * X k

theorem linearPolynomial_homogeneous {R : Type*} [CommSemiring R] {n : ℕ}
    (a : Fin n → R) : (linearPolynomial a).IsHomogeneous 1 :=
  IsHomogeneous.sum _ _ 1 (fun i _ => (isHomogeneous_X R i).C_mul (a i))

@[simp] theorem linearPolynomial_coeff {R : Type*} [CommSemiring R] {n : ℕ}
    (a : Fin n → R) (k : Fin n) :
    (linearPolynomial a).coeff (Finsupp.single k 1) = a k := by
  classical
  simp [linearPolynomial, coeff_C_mul, coeff_X, Finsupp.single_left_inj Nat.one_ne_zero]

theorem linearPolynomial_of_coeff {R : Type*} [CommSemiring R] {n : ℕ}
    (f : MvPolynomial (Fin n) R) (hf : f.IsHomogeneous 1) :
    linearPolynomial (fun t => f.coeff (Finsupp.single t 1)) = f := by
  apply MvPolynomial.ext
  intro a
  by_cases ha : a.degree = 1
  · change a.sum (fun _ n => n) = 1 at ha
    obtain ⟨t, rfl⟩ := (Finsupp.sum_eq_one_iff a).mp ha
    exact linearPolynomial_coeff _ t
  · rw [(linearPolynomial_homogeneous _).coeff_eq_zero ha, hf.coeff_eq_zero ha]

theorem map_linearPolynomial {R S : Type*} [CommSemiring R] [CommSemiring S] {n : ℕ}
    (φ : R →+* S) (a : Fin n → R) :
    MvPolynomial.map φ (linearPolynomial a) = linearPolynomial (fun k => φ (a k)) := by
  simp [linearPolynomial, map_sum, map_mul]

variable (K : Type*) [Field K] [CharZero K]

def universalAlternating (d n : ℕ) :
    Matrix (Row d) (Row d) (MvPolynomial (Fin n) (CoeffRing K d n)) :=
  fun i j => if i < j then linearPolynomial (fun k : Fin n =>
    (X (Parameter.block i j k) : CoeffRing K d n))
    else if j < i then -linearPolynomial (fun k : Fin n =>
      (X (Parameter.block j i k) : CoeffRing K d n)) else 0

omit [CharZero K] in
theorem universalAlternating_skew (d n : ℕ) (i j : Row d) :
    universalAlternating K d n i j = -universalAlternating K d n j i := by
  rcases lt_trichotomy i j with h | h | h
  · simp [universalAlternating, h, not_lt_of_gt h]
  · simp [h, universalAlternating]
  · simp [universalAlternating, h, not_lt_of_gt h]

omit [CharZero K] in
theorem universalAlternating_homogeneous (d n : ℕ) (i j : Row d) :
    (universalAlternating K d n i j).IsHomogeneous 1 := by
  unfold universalAlternating
  split_ifs
  · exact linearPolynomial_homogeneous _
  · exact (linearPolynomial_homogeneous _).neg
  · exact isHomogeneous_zero _ _ _

def pfaffianCombination (d n : ℕ) (i : Fin 6) :
    MvPolynomial (Fin n) (CoeffRing K d n) :=
  ∑ j, C (X (.combination i j)) *
    signedMaximalPfaffians _ d (universalAlternating K d n) j

def factor (d n : ℕ) (i : Fin 6) (j : ℕ) :
    MvPolynomial (Fin n) (CoeffRing K d n) :=
  linearPolynomial (fun k => X (.factor i j k))

def factoredRow (d n : ℕ) (e : Fin 6 → ℕ) (i : Fin 6) :
    MvPolynomial (Fin n) (CoeffRing K d n) :=
  pfaffianCombination K d n i * ∏ j ∈ Finset.range (e i), factor K d n i j

section MappedFamily

variable {d : ℕ} {L : Type*} [Field L] [CharZero L]

def mappedAlternating (φ : CoeffRing K d 4 →+* L) :
    Matrix (Row d) (Row d) (Poly L 4) :=
  (universalAlternating K d 4).map (MvPolynomial.map φ)

omit [CharZero K] [CharZero L] in
theorem mappedAlternating_skew (φ : CoeffRing K d 4 →+* L) (i j : Row d) :
    mappedAlternating K φ i j = -mappedAlternating K φ j i := by
  simp only [mappedAlternating, Matrix.map_apply]
  rw [universalAlternating_skew K d 4 i j, map_neg]

omit [CharZero K] [CharZero L] in
theorem mappedAlternating_homogeneous (φ : CoeffRing K d 4 →+* L) (i j : Row d) :
    (mappedAlternating K φ i j).IsHomogeneous 1 :=
  (universalAlternating_homogeneous K d 4 i j).map φ

def mappedFactors (φ : CoeffRing K d 4 →+* L)
    (i : Fin 6) (j : ℕ) : Forms L 4 1 :=
  ⟨MvPolynomial.map φ (factor K d 4 i j), (linearPolynomial_homogeneous _).map φ⟩

def mappedCombinations (φ : CoeffRing K d 4 →+* L)
    (i : Fin 6) (j : Row d) : L := φ (X (.combination i j))

theorem map_factoredRow (φ : CoeffRing K d 4 →+* L) (e : Fin 6 → ℕ) (i : Fin 6) :
    MvPolynomial.map φ (factoredRow K d 4 e i) =
      OddPlaneSpecialization.factoredPfaffianRow (mappedAlternating K φ)
        (mappedCombinations K φ) e (mappedFactors K φ) i := by
  simp only [factoredRow, pfaffianCombination, OddPlaneSpecialization.factoredPfaffianRow,
    map_mul, map_sum, map_prod, MvPolynomial.map_C,
    mappedCombinations, mappedFactors]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [map_signedMaximalPfaffians _ (MvPolynomial.map φ) d _
    (universalAlternating_skew K d 4)]
  rfl

theorem map_factoredRow_homogeneous (φ : CoeffRing K d 4 →+* L) (e : Fin 6 → ℕ) (i : Fin 6) :
    (MvPolynomial.map φ (factoredRow K d 4 e i)).IsHomogeneous (d + e i) := by
  rw [map_factoredRow]
  apply OddPlaneSpecialization.factoredPfaffianRow_homogeneous
  · exact mappedAlternating_skew K φ
  · exact mappedAlternating_homogeneous K φ

end MappedFamily

variable {d n : ℕ}
variable {L : Type*} [Field L] [CharZero L]

def specializeParameter (A : Matrix (Row d) (Row d) (Poly L n))
    (c : Fin 6 → Row d → L) (f : Fin 6 → ℕ → Forms L n 1) :
    Parameter d n → L
  | .block i j k => (A i j).coeff (Finsupp.single k 1)
  | .combination i j => c i j
  | .factor i j k => (f i j).val.coeff (Finsupp.single k 1)

omit [CharZero K] in
theorem specialize_alternating (φ : K →+* L)
    (A : Matrix (Row d) (Row d) (Poly L n)) (hSkew : ∀ i j, A i j = -A j i)
    (hLin : ∀ i j, (A i j).IsHomogeneous 1) (c : Fin 6 → Row d → L)
    (f : Fin 6 → ℕ → Forms L n 1) :
    (universalAlternating K d n).map (MvPolynomial.map (eval₂Hom φ (specializeParameter A c f))) = A := by
  apply Matrix.ext
  intro i j
  rcases lt_trichotomy i j with h | h | h
  · simp only [Matrix.map_apply, universalAlternating, ite_eq_left h, map_linearPolynomial,
      eval₂Hom_X', specializeParameter]
    exact linearPolynomial_of_coeff _ (hLin i j)
  · subst j
    have hdiag : A i i = 0 := by
      have he := hSkew i i
      have htwo : (2 : Poly L n) * A i i = 0 := by
        rw [two_mul]
        exact eq_neg_iff_add_eq_zero.mp he
      exact (mul_eq_zero.mp htwo).resolve_left (by norm_num)
    simp [universalAlternating, hdiag]
  · simp only [Matrix.map_apply, universalAlternating, ite_eq_right (not_lt_of_gt h),
      ite_eq_left h, map_neg, map_linearPolynomial, eval₂Hom_X', specializeParameter]
    rw [linearPolynomial_of_coeff _ (hLin j i), ← hSkew i j]

theorem specialize_factoredRow (φ : K →+* L)
    (A : Matrix (Row d) (Row d) (Poly L n)) (hSkew : ∀ i j, A i j = -A j i)
    (hLin : ∀ i j, (A i j).IsHomogeneous 1) (c : Fin 6 → Row d → L)
    (f : Fin 6 → ℕ → Forms L n 1) (e : Fin 6 → ℕ) (i : Fin 6) :
    MvPolynomial.map (eval₂Hom φ (specializeParameter A c f)) (factoredRow K d n e i) =
      (∑ j, C (c i j) * signedMaximalPfaffians _ d A j) *
        ∏ j ∈ Finset.range (e i), (f i j).val := by
  let ev : MvPolynomial (Fin n) (CoeffRing K d n) →+* Poly L n :=
    MvPolynomial.map (eval₂Hom φ (specializeParameter A c f))
  simp only [factoredRow, pfaffianCombination, map_mul, map_sum, map_prod, MvPolynomial.map_C,
    eval₂Hom_X', specializeParameter]
  congr 1
  · apply Finset.sum_congr rfl
    intro j _
    change C (c i j) * ev (signedMaximalPfaffians _ d (universalAlternating K d n) j) = _
    rw [map_signedMaximalPfaffians _ ev d _ (universalAlternating_skew K d n)]
    exact congrArg (fun T : Matrix (Row d) (Row d) (Poly L n) =>
      C (c i j) * signedMaximalPfaffians _ d T j) (specialize_alternating K φ A hSkew hLin c f)
  · apply Finset.prod_congr rfl
    intro j _
    simp only [factor, map_linearPolynomial, eval₂Hom_X', specializeParameter]
    exact linearPolynomial_of_coeff _ (f i j).property

end FrobergFourMixed.OddGenericFamily

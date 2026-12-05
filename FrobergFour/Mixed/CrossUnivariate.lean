module

public import FrobergFour.Mixed.CrossColumnLift

/-! The one-variable base of the rectangular cross-matrix construction in Appendix B.2. -/

@[expose] public section

noncomputable section

namespace FrobergFourMixed.CrossBlock

open FrobergFourMixed MvPolynomial Matrix
open scoped BigOperators

variable {K : Type*} [Field K]

/-- A homogeneous polynomial in one variable is a scalar multiple of its unique monomial. -/
private theorem univariate_eq_monomial {p : Poly K 1} {d : ℕ} (hp : p.IsHomogeneous d) :
    p = monomial (Finsupp.single 0 d) (p.coeff (Finsupp.single 0 d)) := by
  apply eq_monomial_of_support_subset_singleton
  intro m hm
  have hdeg : m.degree = d := by
    simpa only [Finsupp.degree_apply] using (hp.degree_eq_sum_deg_support hm).symm
  have h0 : m 0 = d := by simpa [Finsupp.degree_eq_sum, Fin.sum_univ_one] using hdeg
  apply Finsupp.ext
  intro i
  obtain rfl : i = 0 := Subsingleton.elim _ _
  simpa using h0

/-- A square diagonal specialization in one variable covers every shifted target once
all its source shifts lie below the strand degree. -/
theorem exists_univariate_matrix_of_bounds {I J : Type*} [Fintype J]
    (e : I ≃ J) (a : I → ℕ) (b : J → ℕ) (t : ℕ)
    (hab : ∀ i, a i ≤ b (e i)) (hbt : ∀ j, b j ≤ t) :
    ∃ M : Matrix I J (Poly K 1), MatrixHasShifts M a b ∧
      Function.Surjective (shiftedMatrixMap M a b t) := by
  classical
  let M : Matrix I J (Poly K 1) := fun i j =>
    if j = e i then monomial (Finsupp.single 0 (b j - a i)) 1 else 0
  have hM : MatrixHasShifts M a b := by
    intro i j
    by_cases hj : j = e i
    · subst j
      simpa [M, Multipliers, hab i] using
        (isHomogeneous_monomial (1 : K) (Finsupp.degree_single (0 : Fin 1) (b (e i) - a i)))
    · simp [M, hj]
  refine ⟨M, hM, ?_⟩
  intro y
  let c : I → K := fun i => (y i).val.coeff (Finsupp.single 0 (t - a i))
  let x : J → Poly K 1 := fun j =>
    monomial (Finsupp.single 0 (t - b j)) (c (e.symm j))
  apply exists_shifted_preimage hM y x
  intro i
  have hat := (hab i).trans (hbt (e i))
  have hy : (y i).val.IsHomogeneous (t - a i) := by
    simpa [Multipliers, hat] using (y i).property
  change (∑ j, M i j * x j) = (y i).val
  rw [Finset.sum_eq_single (e i)]
  · change (if e i = e i then _ else 0) * _ = _
    simp only [ite_true, x, Equiv.symm_apply_apply, monomial_mul_monomial, one_mul,
      ← Finsupp.single_add]
    rw [show b (e i) - a i + (t - b (e i)) = t - a i by
      have := hab i
      have := hbt (e i)
      omega]
    exact (univariate_eq_monomial hy).symm
  · intro j _ hj
    simp [M, hj]
  · simp

open Finset in
private theorem univariate_source_bound {I J : Type*} [Fintype I] [Fintype J]
    (a : I → ℕ) (b : J → ℕ) (t : ℕ) (hcard : Fintype.card I = Fintype.card J)
    (ha : ∀ i, a i ≤ 1) (ha0 : ∃ i, a i = 0) (hb : ∀ j, 1 ≤ b j)
    (hsum : ∑ j, b j ≤ t + ∑ i, a i) : ∀ j, b j ≤ t := by
  classical
  obtain ⟨i, hi⟩ := ha0
  intro j
  have hSmall : ∑ x ∈ univ.erase i, a x ≤ (univ.erase i).card := by
    simpa using (sum_le_sum (s := univ.erase i) (g := fun _ => 1) (fun x _ => ha x))
  have hLarge : (univ.erase j).card ≤ ∑ y ∈ univ.erase j, b y := by
    simpa using (sum_le_sum (s := univ.erase j) (f := fun _ => 1) (fun y _ => hb y))
  rw [card_erase_of_mem (mem_univ i), card_univ] at hSmall
  rw [card_erase_of_mem (mem_univ j), card_univ] at hLarge
  have hAi := sum_erase_add univ a (mem_univ i)
  have hBj := sum_erase_add univ b (mem_univ j)
  omega

/-- Appendix B.2 in one variable. The sum condition forces every source shift
to lie below the degree, permitting the diagonal pure-power specialization. -/
theorem exists_univariate_matrix {I J : Type*} [Fintype I] [Fintype J]
    (a : I → ℕ) (b : J → ℕ) (t : ℕ) (hcard : Fintype.card I = Fintype.card J)
    (ha : ∀ i, a i ≤ 1) (ha0 : ∃ i, a i = 0) (hb : ∀ j, 1 ≤ b j)
    (hsum : ∑ j, b j ≤ t + ∑ i, a i) :
    ∃ M : Matrix I J (Poly K 1), MatrixHasShifts M a b ∧
      Function.Surjective (shiftedMatrixMap M a b t) := by
  let e := Fintype.equivOfCardEq hcard
  exact exists_univariate_matrix_of_bounds e a b t (fun i => (ha i).trans (hb (e i)))
    (univariate_source_bound a b t hcard ha ha0 hb hsum)

end FrobergFourMixed.CrossBlock

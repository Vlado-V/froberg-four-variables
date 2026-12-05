module

public import Mathlib.Algebra.Order.Rearrangement
public import Mathlib.Data.Finsupp.Multiset
public import Mathlib.Data.Multiset.Sort
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Order.Hom.Set
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! Maximal minors of the rectangular Toeplitz matrix in four variables. -/

@[expose] public section

noncomputable section

namespace FrobergFour.Mixed

open scoped BigOperators
open MvPolynomial

/-- Matching increasing sequences in order strictly minimizes squared offsets. -/
theorem strictMono_sum_sq_sub_lt_of_perm_ne {p : ℕ} {f g : Fin p → ℤ}
    (hf : StrictMono f) (hg : StrictMono g) (σ : Equiv.Perm (Fin p)) (hσ : σ ≠ 1) :
    (∑ i, (g i - f i) ^ 2) < ∑ i, (g i - f (σ i)) ^ 2 := by
  have hmono := hf.monotone.monovary hg.monotone
  have hprod : (∑ i, f (σ i) * g i) < ∑ i, f i * g i := by
    apply (hmono.sum_comp_perm_mul_lt_sum_mul_iff (σ := σ)).mpr
    intro hs
    have hσmono : Monotone σ := by
      intro i j hij
      exact hf.le_iff_le.mp (hg.trans_monovary hs hij)
    have hσstrict := hσmono.strictMono_of_injective σ.injective
    have hinv : Monotone σ.symm := by
      intro i j hij
      exact hσstrict.le_iff_le.mp (by simpa using hij)
    apply hσ
    ext i : 1
    have he := congrArg (fun u : Fin p ≃o Fin p => u i)
      (Subsingleton.elim (σ.toOrderIso hσmono hinv) (OrderIso.refl _))
    exact he
  have hperm : (∑ i, f (σ i) ^ 2) = ∑ i, f i ^ 2 :=
    Equiv.sum_comp σ (fun i => f i ^ 2)
  simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, mul_assoc,
    ← Finset.mul_sum, hperm]
  have hcomm₁ : (∑ i, g i * f i) = ∑ i, f i * g i := by simp only [mul_comm]
  have hcomm₂ : (∑ i, g i * f (σ i)) = ∑ i, f (σ i) * g i := by simp only [mul_comm]
  rw [hcomm₁, hcomm₂]
  omega

/-- A nonidentity determinant term has strictly larger squared-offset weight. -/
theorem toeplitz_square_weight_lt {p : ℕ} (c : Fin p → Fin (p + 3))
    (hc : StrictMono c) (σ : Equiv.Perm (Fin p)) (hσ : σ ≠ 1) :
    (∑ i, ((c i).val - (i.val : ℤ)) ^ 2) <
      ∑ i, ((c i).val - ((σ i).val : ℤ)) ^ 2 := by
  apply strictMono_sum_sq_sub_lt_of_perm_ne _ _ σ hσ
  · intro i j hij
    change (i.val : ℤ) < j.val
    exact_mod_cast (show i.val < j.val from hij)
  · intro i j hij
    change ((c i).val : ℤ) < (c j).val
    exact_mod_cast (show (c i).val < (c j).val from hc hij)

/-- The exponent whose multiplicities count the offsets. -/
def toeplitzExponent {p : ℕ} (o : Fin p → Fin 4) : Fin 4 →₀ ℕ :=
  ∑ i, Finsupp.single (o i) 1

theorem toeplitzExponent_degree {p : ℕ} (o : Fin p → Fin 4) :
    (toeplitzExponent o).degree = p := by
  simp [toeplitzExponent, map_sum, Finsupp.degree_single]

private theorem multiset_ofFn_eq_sum {α : Type*} {p : ℕ} (o : Fin p → α) :
    (List.ofFn o : Multiset α) = ∑ i, ({o i} : Multiset α) := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [List.ofFn_succ, Fin.sum_univ_succ, ← Multiset.cons_coe, ih, Multiset.singleton_add]

/-- Every degree-`p` exponent is obtained from a nondecreasing offset list. -/
theorem exists_sorted_toeplitzOffsets {p : ℕ} (a : Fin 4 →₀ ℕ) (ha : a.degree = p) :
    ∃ o : Fin p → Fin 4, Monotone o ∧ toeplitzExponent o = a := by
  let m := Finsupp.toMultiset a
  let s := m.sort
  have hs : s.length = p := by
    rw [show s = m.sort from rfl, Multiset.length_sort]
    change (Finsupp.toMultiset a).card = p
    rw [Finsupp.card_toMultiset]
    exact ha
  let o : Fin p → Fin 4 := fun i => s.get (Fin.cast hs.symm i)
  have hsort : s.SortedLE := (Multiset.pairwise_sort m (· ≤ ·)).sortedLE
  refine ⟨o, fun i j hij => hsort.monotone_get hij, ?_⟩
  suffices h : Finsupp.toMultiset (toeplitzExponent o) = m by
    ext k
    simpa only [m, Finsupp.count_toMultiset] using congrArg (Multiset.count k) h
  rw [toeplitzExponent, Finsupp.toMultiset_sum]
  simp only [Finsupp.toMultiset_single, one_nsmul, ← multiset_ofFn_eq_sum]
  have hlist : List.ofFn o = s := by
    apply List.ext_get
    · simp [hs]
    · intro i hi₁ hi₂
      simp [o]
  rw [hlist]
  exact Multiset.sort_eq m (· ≤ ·)

/-- Select columns by adding the sorted diagonal offsets to the row indices. -/
def toeplitzColumns {p : ℕ} (o : Fin p → Fin 4) (ho : Monotone o) : Fin p ↪o Fin (p + 3) :=
  OrderEmbedding.ofStrictMono (fun i => ⟨i.val + (o i).val, by omega⟩) (by
    intro i j hij
    have h := ho hij.le
    change (o i).val ≤ (o j).val at h
    change i.val < j.val at hij
    change i.val + (o i).val < j.val + (o j).val
    omega)

variable (K : Type*) [Field K]

/-- The four-variable banded Toeplitz matrix with rows indexed by the target. -/
def toeplitzMatrix (p : ℕ) : Matrix (Fin p) (Fin (p + 3)) (MvPolynomial (Fin 4) K) :=
  fun i j => if h : i.val ≤ j.val ∧ j.val < i.val + 4 then
    X ⟨j.val - i.val, by omega⟩ else 0

def toeplitzMinor {p : ℕ} (c : Fin p → Fin (p + 3)) : MvPolynomial (Fin 4) K :=
  ((toeplitzMatrix K p).submatrix id c).det

/-- Squared-offset weight of a monomial. -/
def toeplitzWeight (a : Fin 4 →₀ ℕ) : ℕ := ∑ i : Fin 4, i.val ^ 2 * a i

private theorem toeplitzWeight_exponent {p : ℕ} (o : Fin p → Fin 4) :
    toeplitzWeight (toeplitzExponent o) = ∑ i, (o i).val ^ 2 := by
  classical
  simp only [toeplitzWeight, toeplitzExponent, Finsupp.finsetSum_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  simp [Finsupp.single_apply]

private theorem prod_X_eq_monomial {p : ℕ} (o : Fin p → Fin 4) :
    (∏ i, (X (o i) : MvPolynomial (Fin 4) K)) = monomial (toeplitzExponent o) 1 := by
  classical
  unfold toeplitzExponent
  generalize (Finset.univ : Finset (Fin p)) = t
  induction t using Finset.induction_on with
  | empty => simp
  | @insert i t hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, ih, X, monomial_mul_monomial, one_mul]

private theorem toeplitz_term_eq_monomial_of_valid {p : ℕ} (c : Fin p → Fin (p + 3))
    (σ : Equiv.Perm (Fin p))
    (h : ∀ i, (σ i).val ≤ (c i).val ∧ (c i).val < (σ i).val + 4) :
    let o : Fin p → Fin 4 := fun i => ⟨(c i).val - (σ i).val, by have := h i; omega⟩
    (∏ i, toeplitzMatrix K p (σ i) (c i)) = monomial (toeplitzExponent o) 1 := by
  dsimp
  simp only [toeplitzMatrix, dite_eq_left (h _)]
  exact prod_X_eq_monomial K _

private theorem toeplitz_term_zero_of_invalid {p : ℕ} (c : Fin p → Fin (p + 3))
    (σ : Equiv.Perm (Fin p))
    (h : ¬∀ i, (σ i).val ≤ (c i).val ∧ (c i).val < (σ i).val + 4) :
    (∏ i, toeplitzMatrix K p (σ i) (c i)) = 0 := by
  classical
  obtain ⟨i, hi⟩ := not_forall.mp h
  apply Finset.prod_eq_zero (i := i) (Finset.mem_univ i)
  exact dite_eq_right hi

private theorem toeplitz_diagonal_term {p : ℕ} (o : Fin p → Fin 4) (ho : Monotone o) :
    (∏ i, toeplitzMatrix K p i (toeplitzColumns o ho i)) = monomial (toeplitzExponent o) 1 := by
  rw [← prod_X_eq_monomial K o]
  apply Finset.prod_congr rfl
  intro i _
  have hv : i.val ≤ (toeplitzColumns o ho i).val ∧ (toeplitzColumns o ho i).val < i.val + 4 := by
    change i.val ≤ i.val + (o i).val ∧ i.val + (o i).val < i.val + 4
    have := (o i).isLt
    omega
  rw [toeplitzMatrix, dite_eq_left hv]
  congr 1
  apply Fin.ext
  change i.val + (o i).val - i.val = (o i).val
  omega

private theorem toeplitzWeight_lt_of_valid_perm {p : ℕ} (o : Fin p → Fin 4) (ho : Monotone o)
    (σ : Equiv.Perm (Fin p)) (hσ : σ ≠ 1)
    (hv : ∀ i, (σ i).val ≤ (toeplitzColumns o ho i).val ∧
      (toeplitzColumns o ho i).val < (σ i).val + 4) :
    let v : Fin p → Fin 4 := fun i => ⟨(toeplitzColumns o ho i).val - (σ i).val,
      by have := hv i; omega⟩
    toeplitzWeight (toeplitzExponent o) < toeplitzWeight (toeplitzExponent v) := by
  intro v
  rw [toeplitzWeight_exponent, toeplitzWeight_exponent]
  have h := toeplitz_square_weight_lt (toeplitzColumns o ho)
    (toeplitzColumns o ho).strictMono σ hσ
  have hleft (i : Fin p) : ((toeplitzColumns o ho i).val - (i.val : ℤ)) = (o i).val := by
    change ((i.val + (o i).val : ℕ) : ℤ) - i.val = (o i).val
    push_cast
    omega
  have hright (i : Fin p) : ((toeplitzColumns o ho i).val - ((σ i).val : ℤ)) = (v i).val := by
    dsimp only [v]
    rw [Nat.cast_sub (hv i).1]
  simp only [hleft, hright] at h
  exact_mod_cast h

/-- The least-weight coefficient of a selected minor is the diagonal monomial,
with coefficient one. Every other coefficient of no greater weight is zero. -/
theorem coeff_toeplitzMinor_of_weight_le {p : ℕ} (o : Fin p → Fin 4) (ho : Monotone o)
    {a : Fin 4 →₀ ℕ} (ha : toeplitzWeight a ≤ toeplitzWeight (toeplitzExponent o)) :
    (toeplitzMinor K (toeplitzColumns o ho)).coeff a =
      if toeplitzExponent o = a then 1 else 0 := by
  classical
  rw [toeplitzMinor, Matrix.det_apply, coeff_sum]
  simp only [Matrix.submatrix_apply, id_eq]
  rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin p))]
  · simp only [map_one, one_smul, Equiv.Perm.one_apply, toeplitz_diagonal_term]
    exact coeff_monomial _ _ _
  · intro σ _ hσ
    by_cases hv : ∀ i, (σ i).val ≤ (toeplitzColumns o ho i).val ∧
        (toeplitzColumns o ho i).val < (σ i).val + 4
    · have hlt := toeplitzWeight_lt_of_valid_perm o ho σ hσ hv
      let v : Fin p → Fin 4 := fun i => ⟨(toeplitzColumns o ho i).val - (σ i).val,
        by have := hv i; omega⟩
      have hneq : toeplitzExponent v ≠ a := fun he => by
        change toeplitzWeight (toeplitzExponent o) < toeplitzWeight (toeplitzExponent v) at hlt
        rw [he] at hlt
        exact hlt.not_ge ha
      rw [toeplitz_term_eq_monomial_of_valid K _ σ hv]
      rw [coeff_smul, coeff_monomial, ite_eq_right hneq, smul_zero]
    · rw [toeplitz_term_zero_of_invalid K _ σ hv, smul_zero]
      simp
  · simp

theorem toeplitzMinor_isHomogeneous {p : ℕ} (c : Fin p → Fin (p + 3)) :
    (toeplitzMinor K c).IsHomogeneous p := by
  classical
  change toeplitzMinor K c ∈ homogeneousSubmodule (Fin 4) K p
  rw [toeplitzMinor, Matrix.det_apply]
  refine Submodule.sum_mem _ fun σ _ => ?_
  simp only [Matrix.submatrix_apply, id_eq]
  by_cases hv : ∀ i, (σ i).val ≤ (c i).val ∧ (c i).val < (σ i).val + 4
  · rw [toeplitz_term_eq_monomial_of_valid K _ σ hv]
    rw [smul_monomial]
    exact isHomogeneous_monomial _ (toeplitzExponent_degree _)
  · rw [toeplitz_term_zero_of_invalid K _ σ hv, smul_zero]
    exact Submodule.zero_mem _

def toeplitzMinorSpan (p : ℕ) : Submodule K (MvPolynomial (Fin 4) K) :=
  Submodule.span K (Set.range (fun c : Fin p ↪o Fin (p + 3) => toeplitzMinor K c))

private theorem toeplitzWeight_le (a : Fin 4 →₀ ℕ) : toeplitzWeight a ≤ 9 * a.degree := by
  unfold toeplitzWeight
  rw [Finsupp.degree_eq_sum, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  apply Nat.mul_le_mul_right
  have hi : i.val ≤ 3 := by omega
  exact Nat.pow_le_pow_left hi 2

private theorem monomial_mem_toeplitzMinorSpan {p : ℕ} (a : Fin 4 →₀ ℕ) (ha : a.degree = p) :
    monomial a 1 ∈ toeplitzMinorSpan K p := by
  classical
  suffices h : ∀ w : ℕ, ∀ b : Fin 4 →₀ ℕ, b.degree = p →
      9 * p - toeplitzWeight b = w → monomial b 1 ∈ toeplitzMinorSpan K p from h _ a ha rfl
  intro w
  induction w using Nat.strong_induction_on with
  | h w ih =>
    intro b hb hw
    obtain ⟨o, ho, rfl⟩ := exists_sorted_toeplitzOffsets b hb
    let c := toeplitzColumns o ho
    let S := toeplitzMinorSpan K p
    let term (σ : Equiv.Perm (Fin p)) :=
      Equiv.Perm.sign σ • ∏ i, toeplitzMatrix K p (σ i) (c i)
    let rem := ∑ σ ∈ Finset.univ.erase 1, term σ
    have hrem : rem ∈ S := by
      refine Submodule.sum_mem _ fun σ hσ => ?_
      have hne : σ ≠ 1 := (Finset.mem_erase.mp hσ).1
      dsimp [term]
      by_cases hv : ∀ i, (σ i).val ≤ (c i).val ∧ (c i).val < (σ i).val + 4
      · let v : Fin p → Fin 4 := fun i => ⟨(c i).val - (σ i).val, by have := hv i; omega⟩
        have hpv := toeplitzExponent_degree v
        have hlt : toeplitzWeight (toeplitzExponent o) < toeplitzWeight (toeplitzExponent v) :=
          toeplitzWeight_lt_of_valid_perm o ho σ hne hv
        have hcap := toeplitzWeight_le (toeplitzExponent v)
        rw [hpv] at hcap
        have hsmall : 9 * p - toeplitzWeight (toeplitzExponent v) < w := by omega
        have hmem : monomial (toeplitzExponent v) 1 ∈ S := ih _ hsmall _ hpv rfl
        rw [toeplitz_term_eq_monomial_of_valid K _ σ hv, Units.smul_def]
        simpa only [Int.cast_smul_eq_zsmul] using
          S.smul_mem ((Equiv.Perm.sign σ : ℤ) : K) hmem
      · rw [toeplitz_term_zero_of_invalid K _ σ hv, smul_zero]
        exact S.zero_mem
    have hminor : toeplitzMinor K c ∈ S := Submodule.subset_span ⟨c, rfl⟩
    have hdecomp : toeplitzMinor K c = rem + monomial (toeplitzExponent o) 1 := by
      rw [toeplitzMinor, Matrix.det_apply]
      change (∑ σ, term σ) = _
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (1 : Equiv.Perm (Fin p)))]
      change rem + term 1 = _
      simp only [term, map_one, one_smul, Equiv.Perm.one_apply, c, toeplitz_diagonal_term]
    have hsub := S.sub_mem hminor hrem
    rw [hdecomp, add_comm, add_sub_cancel_right] at hsub
    exact hsub

/-- The maximal minors span the full homogeneous piece of degree `p`. -/
theorem toeplitzMinorSpan_eq_homogeneousSubmodule (p : ℕ) :
    toeplitzMinorSpan K p = homogeneousSubmodule (Fin 4) K p := by
  apply le_antisymm
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨c, rfl⟩
    exact toeplitzMinor_isHomogeneous K c
  · intro f hf
    rw [f.as_sum]
    refine Submodule.sum_mem _ fun a ha => ?_
    have hdeg : a.degree = p := by
      change f.IsHomogeneous p at hf
      rw [Finsupp.degree_eq_weight_one]
      exact hf (mem_support_iff.mp ha)
    have hm := monomial_mem_toeplitzMinorSpan K a hdeg
    have hs := (toeplitzMinorSpan K p).smul_mem (f.coeff a) hm
    rwa [smul_monomial, smul_eq_mul, mul_one] at hs

end FrobergFour.Mixed

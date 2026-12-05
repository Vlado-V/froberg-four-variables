module

public import FrobergFour.Pfaffian
public import Mathlib.Data.Fintype.Sum

/-! Homogeneous Pfaffian degrees for signed or doubled vertex weights. Zero
entries can be assigned any weight, including a negative weight. -/

@[expose] public section

noncomputable section

namespace FrobergFourMixed.PfaffianHomogeneity

open MvPolynomial FrobergFour.Pfaffian Finset
open scoped BigOperators

variable {K σ : Type*} [Field K]

def WeightedDegree (s : ℤ) (f : MvPolynomial σ K) (w : ℤ) : Prop :=
  f = 0 ∨ ∃ e : ℕ, f.IsHomogeneous e ∧ s * e = w

theorem WeightedDegree.isHomogeneous {s : ℤ} (hs : s ≠ 0)
    {f : MvPolynomial σ K} {e : ℕ} (h : WeightedDegree s f (s * e)) :
    f.IsHomogeneous e := by
  rcases h with rfl | ⟨d, hd, he⟩
  · exact isHomogeneous_zero _ _ _
  · have hde := mul_left_cancel₀ hs he
    exact (Int.ofNat_inj.mp hde) ▸ hd

private theorem weightedDegree_add {s w : ℤ} (hs : s ≠ 0)
    {f g : MvPolynomial σ K} (hf : WeightedDegree s f w) (hg : WeightedDegree s g w) :
    WeightedDegree s (f + g) w := by
  rcases hf with rfl | ⟨d, hd, hds⟩
  · rwa [zero_add]
  · have hgd := WeightedDegree.isHomogeneous hs (hds.symm ▸ hg)
    exact Or.inr ⟨d, hd.add hgd, hds⟩

private theorem weightedDegree_sum {I : Type*} {s w : ℤ} (hs : s ≠ 0)
    (A : Finset I) (f : I → MvPolynomial σ K)
    (hf : ∀ i ∈ A, WeightedDegree s (f i) w) :
    WeightedDegree s (∑ i ∈ A, f i) w := by
  classical
  induction A using Finset.induction_on with
  | empty => exact Or.inl sum_empty
  | insert a A ha ih =>
    rw [sum_insert ha]
    exact weightedDegree_add hs (hf a (mem_insert_self _ _))
      (ih (fun i hi => hf i (mem_insert_of_mem hi)))

private theorem weightedDegree_mul {s w₁ w₂ : ℤ} {f g : MvPolynomial σ K}
    (hf : WeightedDegree s f w₁) (hg : WeightedDegree s g w₂) :
    WeightedDegree s (f * g) (w₁ + w₂) := by
  rcases hf with rfl | ⟨d, hd, hds⟩
  · exact Or.inl (zero_mul _)
  rcases hg with rfl | ⟨e, he, hes⟩
  · exact Or.inl (mul_zero _)
  exact Or.inr ⟨d + e, hd.mul he, by rw [Nat.cast_add, mul_add, hds, hes]⟩

private theorem weightedDegree_sign (s : ℤ) (e : ℕ) :
    WeightedDegree s ((-1 : MvPolynomial σ K) ^ e) 0 := by
  refine Or.inr ⟨0, ?_, by simp⟩
  simpa only [map_pow, map_neg, map_one] using isHomogeneous_C σ ((-1 : K) ^ e)

variable [CharZero K]

/-- Even Pfaffians have the sum of the vertex weights. This formulation
covers both the signed construction and the half-integral construction after
doubling the weights. -/
theorem pfaffian_weightedDegree (s : ℤ) (hs : s ≠ 0) (m : ℕ)
    (B : Matrix (Fin (2 * m)) (Fin (2 * m)) (MvPolynomial σ K))
    (w : Fin (2 * m) → ℤ) (hB : ∀ i j, B i j = - B j i)
    (hdeg : ∀ i j, WeightedDegree s (B i j) (w i + w j)) :
    WeightedDegree s (pfaffian (MvPolynomial σ K) m B) (∑ i, w i) := by
  induction m with
  | zero =>
    rw [pfaffian_zero]
    refine Or.inr ⟨0, ?_, by simp⟩
    simpa using isHomogeneous_C σ (1 : K)
  | succ m ih =>
    rw [pfaffian_succ (MvPolynomial σ K) m B hB]
    apply weightedDegree_sum hs
    intro j _
    have hminor := ih
      (fun i k => B (j.succAbove i).succ (j.succAbove k).succ)
      (fun i => w (j.succAbove i).succ) (fun i k => hB _ _) (fun i k => hdeg _ _)
    have hsum : (∑ i, w i) =
        w 0 + w j.succ + ∑ i : Fin (2 * m), w (j.succAbove i).succ := by
      calc
        _ = w 0 + ∑ i : Fin (2 * m + 1), w i.succ := Fin.sum_univ_succ w
        _ = w 0 + (w j.succ + ∑ i : Fin (2 * m), w (j.succAbove i).succ) :=
          congrArg (fun z => w 0 + z) (Fin.sum_univ_succAbove (fun i => w i.succ) j)
        _ = _ := (add_assoc _ _ _).symm
    rw [hsum]
    simpa only [signedMaximalPfaffians, zero_add, add_assoc] using
      weightedDegree_mul (hdeg 0 j.succ) (weightedDegree_mul (weightedDegree_sign s j.val) hminor)

/-- Removing a vertex subtracts its weight from the degree of the Pfaffian. -/
theorem maximalPfaffian_weightedDegree (s : ℤ) (hs : s ≠ 0) (m : ℕ)
    (B : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) (MvPolynomial σ K))
    (w : Fin (2 * m + 1) → ℤ) (hB : ∀ i j, B i j = - B j i)
    (hdeg : ∀ i j, WeightedDegree s (B i j) (w i + w j)) (i : Fin (2 * m + 1)) :
    WeightedDegree s (signedMaximalPfaffians (MvPolynomial σ K) m B i)
      ((∑ j, w j) - w i) := by
  have hminor := pfaffian_weightedDegree s hs m
    (fun j k => B (i.succAbove j) (i.succAbove k))
    (fun j => w (i.succAbove j)) (fun j k => hB _ _) (fun j k => hdeg _ _)
  have hsum : (∑ j, w j) - w i = ∑ j, w (i.succAbove j) := by
    rw [Fin.sum_univ_succAbove _ i]
    omega
  rw [hsum]
  simpa only [signedMaximalPfaffians, zero_add] using
    weightedDegree_mul (weightedDegree_sign s i.val) hminor

def positiveGeneratorDegree {k n : ℕ} (p : ℕ) (d : Fin k → ℕ) :
    Fin k ⊕ Fin n → ℕ :=
  Sum.elim d (fun _ => p)

def positiveLayoutWeight {k n : ℕ} (p : ℕ) (d : Fin k → ℕ)
    (i : Fin k ⊕ Fin n) : ℤ := 2 * (p : ℤ) + 1 - 2 * positiveGeneratorDegree p d i

def positiveEntryDegree {k n : ℕ} (p : ℕ) (d : Fin k → ℕ) (i j : Fin k ⊕ Fin n) : ℕ :=
  2 * p + 1 - positiveGeneratorDegree p d i - positiveGeneratorDegree p d j

theorem positiveEntryDegree_weight {k n : ℕ} (p : ℕ) (d : Fin k → ℕ)
    (hd : ∀ i, d i ≤ p) (i j : Fin k ⊕ Fin n) :
    2 * (positiveEntryDegree p d i j : ℤ) = positiveLayoutWeight p d i + positiveLayoutWeight p d j := by
  have hi : positiveGeneratorDegree p d i ≤ p := by cases i <;> simp [positiveGeneratorDegree, hd]
  have hj : positiveGeneratorDegree p d j ≤ p := by cases j <;> simp [positiveGeneratorDegree, hd]
  unfold positiveEntryDegree positiveLayoutWeight
  omega

theorem positiveEntryDegree_omitted {k n : ℕ} (p : ℕ) (d : Fin k → ℕ) (i j : Fin n) :
    positiveEntryDegree p d (Sum.inr i) (Sum.inr j) = 1 := by
  simp only [positiveEntryDegree, positiveGeneratorDegree, Sum.elim_inr]
  omega

theorem positiveEntryDegree_mixed {k n : ℕ} (p : ℕ) (d : Fin k → ℕ) (i : Fin n) (j : Fin k) :
    positiveEntryDegree p d (Sum.inr i) (Sum.inl j) = p + 1 - d j := by
  simp only [positiveEntryDegree, positiveGeneratorDegree, Sum.elim_inr, Sum.elim_inl]
  omega

theorem positiveEntryDegree_add_row_shift {k n : ℕ}
    (p : ℕ) (d : Fin k → ℕ) (hd : ∀ i, d i ≤ p) (i j : Fin k ⊕ Fin n) :
    positiveEntryDegree p d i j + positiveGeneratorDegree p d i =
      2 * p + 1 - positiveGeneratorDegree p d j := by
  have hi : positiveGeneratorDegree p d i ≤ p := by cases i <;> simp [positiveGeneratorDegree, hd]
  have hj : positiveGeneratorDegree p d j ≤ p := by cases j <;> simp [positiveGeneratorDegree, hd]
  unfold positiveEntryDegree
  omega

theorem positiveLayout_sum_weights {k n : ℕ} (p : ℕ) (d : Fin k → ℕ)
    (hn : (n : ℤ) = 2 * (p : ℤ) + k + 1 - 2 * (∑ i : Fin k, ((p : ℤ) + 1 - (d i : ℤ)))) :
    (∑ i : Fin k ⊕ Fin n, positiveLayoutWeight p d i) = 2 * (p : ℤ) + 1 := by
  rw [Fintype.sum_sum_type]
  have hr (i : Fin k) : positiveLayoutWeight (n := n) p d (Sum.inl i) =
      2 * ((p : ℤ) + 1 - d i) - 1 := by simp [positiveLayoutWeight, positiveGeneratorDegree]; omega
  have hs (j : Fin n) : positiveLayoutWeight p d (Sum.inr j) = 1 := by
    simp [positiveLayoutWeight, positiveGeneratorDegree]
  simp only [hr, hs, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at hn ⊢
  omega

/-- The positive-weight layout produces the specified generator degrees
whenever the doubled weights have their required total. -/
theorem positiveLayout_maximalPfaffian {k n m : ℕ} (p : ℕ) (d : Fin k → ℕ)
    (hd : ∀ i, d i ≤ p) (e : Fin (2 * m + 1) ≃ (Fin k ⊕ Fin n))
    (htotal : (∑ i : Fin k ⊕ Fin n, positiveLayoutWeight p d i) = 2 * (p : ℤ) + 1)
    (B : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) (MvPolynomial σ K))
    (hB : ∀ i j, B i j = -B j i)
    (hdeg : ∀ i j, (B i j).IsHomogeneous (positiveEntryDegree p d (e i) (e j)))
    (i : Fin (2 * m + 1)) :
    (signedMaximalPfaffians (MvPolynomial σ K) m B i).IsHomogeneous
      (positiveGeneratorDegree p d (e i)) := by
  have hw (i j) : WeightedDegree 2 (B i j)
      (positiveLayoutWeight p d (e i) + positiveLayoutWeight p d (e j)) :=
    Or.inr ⟨_, hdeg i j, positiveEntryDegree_weight p d hd (e i) (e j)⟩
  have hpf := maximalPfaffian_weightedDegree 2 (by decide) m B
    (fun i => positiveLayoutWeight p d (e i)) hB hw i
  have hsum : (∑ j, positiveLayoutWeight p d (e j)) =
      ∑ j : Fin k ⊕ Fin n, positiveLayoutWeight p d j :=
    Fintype.sum_equiv e _ _ (fun _ => rfl)
  rw [hsum, htotal] at hpf
  apply WeightedDegree.isHomogeneous (s := 2) (by decide)
  convert hpf using 1
  unfold positiveLayoutWeight
  omega

/-- Signed construction: the generator degree is the integer n minus the
vertex weight. A negative degree in a zero block does not enter the argument. -/
theorem signedLayout_maximalPfaffian {m : ℕ}
    (n : ℤ) (w : Fin (2 * m + 1) → ℤ) (d : Fin (2 * m + 1) → ℕ)
    (htotal : (∑ i, w i) = n) (hd : ∀ i, n - w i = (d i : ℤ))
    (B : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) (MvPolynomial σ K))
    (hB : ∀ i j, B i j = -B j i)
    (hdeg : ∀ i j, WeightedDegree 1 (B i j) (w i + w j))
    (i : Fin (2 * m + 1)) :
    (signedMaximalPfaffians (MvPolynomial σ K) m B i).IsHomogeneous (d i) := by
  have hpf := maximalPfaffian_weightedDegree 1 (by decide) m B w hB hdeg i
  rw [htotal, hd i, ← one_mul (d i : ℤ)] at hpf
  exact WeightedDegree.isHomogeneous (by decide) hpf

end FrobergFourMixed.PfaffianHomogeneity

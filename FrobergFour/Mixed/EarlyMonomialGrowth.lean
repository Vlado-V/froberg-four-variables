module

public import FrobergFour.Mixed.Multiplication
public import Mathlib.Order.UpperLower.Basic
public import Mathlib.Algebra.BigOperators.Sym

/-!
Normalized growth for actual monomial downsets.

The degree-`b` slice is a finite subset of the monomial basis `Sym (Fin n) b`,
with membership tested on its finitely supported exponent vector. Removing
one variable gives a weighted edge count between adjacent slices. Summing
the weights proves the one-step inequality and hence normalized monotonicity.
No Hilbert-function growth theorem or initial-ideal theorem is assumed here.
-/

@[expose] public section

noncomputable section

namespace FrobergFourMixed.Early

open Finset
open scoped BigOperators

/-- Exponent vectors and monomial multisets encode the same degree piece. -/
abbrev exponentEquiv (n b : ℕ) := Sym.equivNatSum (Fin n) b

variable {n : ℕ}

/-- The actual degree-`b` monomial basis vectors whose exponents belong to `D`. -/
def monomialSlice (D : Set (Fin n →₀ ℕ)) (b : ℕ) : Finset (Sym (Fin n) b) := by
  classical
  exact Finset.univ.filter (fun m => Multiset.toFinsupp (m : Multiset (Fin n)) ∈ D)

/-- The number of degree-`b` monomials in an exponent set. -/
def monomialHilbertCount (D : Set (Fin n →₀ ℕ)) (b : ℕ) : ℕ :=
  (monomialSlice D b).card

@[simp] theorem mem_monomialSlice (D : Set (Fin n →₀ ℕ)) (b : ℕ)
    (m : Sym (Fin n) b) : m ∈ monomialSlice D b ↔
      Multiset.toFinsupp (m : Multiset (Fin n)) ∈ D := by
  classical
  simp [monomialSlice]

/-- The same finite slice, expressed directly as finitely supported exponent
vectors, without any arbitrary finite ambient bounding box. -/
def monomialExponentSlice (D : Set (Fin n →₀ ℕ)) (b : ℕ) :
    Finset (Fin n →₀ ℕ) := by
  classical
  exact (monomialSlice D b).image (fun m : Sym (Fin n) b =>
    Multiset.toFinsupp (m : Multiset (Fin n)))

@[simp] theorem mem_monomialExponentSlice (D : Set (Fin n →₀ ℕ)) (b : ℕ)
    (e : Fin n →₀ ℕ) : e ∈ monomialExponentSlice D b ↔ e ∈ D ∧ e.degree = b := by
  classical
  simp only [monomialExponentSlice, Finset.mem_image]
  constructor
  · rintro ⟨m, hm, rfl⟩
    refine ⟨(mem_monomialSlice D b m).mp hm, ?_⟩
    change (Multiset.toFinsupp (m : Multiset (Fin n))).sum (fun _ => id) = b
    rw [Multiset.toFinsupp_sum_eq, Sym.card_coe]
  · rintro ⟨heD, heb⟩
    let m : Sym (Fin n) b := (exponentEquiv n b).symm ⟨e, heb⟩
    have he : Multiset.toFinsupp (m : Multiset (Fin n)) = e :=
      congrArg Subtype.val ((exponentEquiv n b).apply_symm_apply ⟨e, heb⟩)
    refine ⟨m, (mem_monomialSlice D b m).mpr ?_, he⟩
    rwa [he]

/-- The Sym-basis count is exactly the cardinality of the finite exponent
set with the stated degree and membership conditions. -/
theorem card_monomialExponentSlice (D : Set (Fin n →₀ ℕ)) (b : ℕ) :
    (monomialExponentSlice D b).card = monomialHilbertCount D b := by
  classical
  unfold monomialExponentSlice monomialHilbertCount
  apply Finset.card_image_of_injective
  intro a b hab
  apply Sym.coe_injective
  exact Multiset.toFinsupp.injective hab

theorem monomialHilbertCount_le_choose (D : Set (Fin n →₀ ℕ)) (b : ℕ) :
    monomialHilbertCount D b ≤ (n + b - 1).choose b := by
  classical
  have h := Finset.card_le_card (Finset.subset_univ (monomialSlice D b))
  simpa only [Finset.card_univ, Sym.card_sym_eq_choose, Fintype.card_fin,
    monomialHilbertCount] using h

@[simp] theorem monomialHilbertCount_univ (n b : ℕ) :
    monomialHilbertCount (Set.univ : Set (Fin n →₀ ℕ)) b =
      (n + b - 1).choose b := by
  classical
  simp [monomialHilbertCount, monomialSlice, Sym.card_sym_eq_choose]

/-- Degree-`b` monomials whose product by variable `i` belongs to `D`. -/
def monomialConsSlice (D : Set (Fin n →₀ ℕ)) (b : ℕ) (i : Fin n) :
    Finset (Sym (Fin n) b) := by
  classical
  exact Finset.univ.filter (fun m =>
    Multiset.toFinsupp ((Sym.cons i m) : Multiset (Fin n)) ∈ D)

@[simp] theorem mem_monomialConsSlice (D : Set (Fin n →₀ ℕ)) (b : ℕ)
    (i : Fin n) (m : Sym (Fin n) b) : m ∈ monomialConsSlice D b i ↔
      Multiset.toFinsupp ((Sym.cons i m) : Multiset (Fin n)) ∈ D := by
  classical
  simp [monomialConsSlice]

/-- The weighted edges labelled by one variable can be counted from either
degree. Removing one occurrence of `i` has inverse `Sym.cons i`. -/
theorem monomial_weighted_edges (D : Set (Fin n →₀ ℕ)) (b : ℕ) (i : Fin n) :
    ∑ m ∈ monomialSlice D (b + 1), (m : Multiset (Fin n)).count i =
      ∑ m ∈ monomialConsSlice D b i, ((m : Multiset (Fin n)).count i + 1) := by
  classical
  let A := (monomialSlice D (b + 1)).filter (fun m => i ∈ m)
  let B := monomialConsSlice D b i
  have hsum : ∑ m ∈ monomialSlice D (b + 1), (m : Multiset (Fin n)).count i =
      ∑ m ∈ A, (m : Multiset (Fin n)).count i := by
    dsimp [A]
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro m hm
    by_cases hi : i ∈ m <;> simp [hi]
  rw [hsum]
  change ∑ m ∈ A, (m : Multiset (Fin n)).count i =
    ∑ m ∈ B, ((m : Multiset (Fin n)).count i + 1)
  have hmem {m : Sym (Fin n) (b + 1)} (hm : m ∈ A) : i ∈ m :=
    (Finset.mem_filter.mp hm).2
  apply Finset.sum_bij (fun m hm => m.erase i (hmem hm))
  · intro m hm
    simp only [B, mem_monomialConsSlice]
    rw [Sym.cons_erase]
    exact (mem_monomialSlice D (b + 1) m).mp (Finset.mem_filter.mp hm).1
  · intro m hm m' hm' he
    have hc := congrArg (Sym.cons i) he
    simpa only [Sym.cons_erase] using hc
  · intro m hm
    refine ⟨Sym.cons i m, ?_, ?_⟩
    · simp only [A, Finset.mem_filter, mem_monomialSlice]
      exact ⟨(mem_monomialConsSlice D b i m).mp hm, Sym.mem_cons_self i m⟩
    · exact Sym.erase_cons_head m i
  · intro m hm
    have hc := congrArg (fun x : Sym (Fin n) (b + 1) =>
      (x : Multiset (Fin n)).count i) (Sym.cons_erase (hmem hm))
    simpa only [Sym.coe_cons, Multiset.count_cons_self] using hc.symm

/-- A monomial downset contains the lower endpoint of every incoming edge. -/
theorem monomialConsSlice_subset (D : Set (Fin n →₀ ℕ)) (hD : IsLowerSet D)
    (b : ℕ) (i : Fin n) : monomialConsSlice D b i ⊆ monomialSlice D b := by
  intro m hm
  apply (mem_monomialSlice D b m).mpr
  apply hD ?_ ((mem_monomialConsSlice D b i m).mp hm)
  exact Multiset.toFinsupp_strictMono.monotone (Multiset.le_cons_self _ i)

theorem sum_monomial_counts (b : ℕ) (m : Sym (Fin n) b) :
    ∑ i : Fin n, (m : Multiset (Fin n)).count i = b := by
  classical
  have h := Multiset.sum_count_eq_card
    (s := (Finset.univ : Finset (Fin n))) (m := (m : Multiset (Fin n)))
    (fun i _ => Finset.mem_univ i)
  simpa only [Sym.card_coe] using h

/-- Weighted outgoing edges have total `(b+1) * h_(b+1)`. For each lower
monomial the available incoming weight is at most `b+n`. -/
theorem monomialHilbertCount_step (D : Set (Fin n →₀ ℕ)) (hD : IsLowerSet D)
    (b : ℕ) :
    (b + 1) * monomialHilbertCount D (b + 1) ≤
      (b + n) * monomialHilbertCount D b := by
  classical
  calc
    (b + 1) * monomialHilbertCount D (b + 1) =
        ∑ m ∈ monomialSlice D (b + 1), ∑ i : Fin n,
          (m : Multiset (Fin n)).count i := by
      simp [monomialHilbertCount, Nat.mul_comm]
    _ = ∑ i : Fin n, ∑ m ∈ monomialSlice D (b + 1),
        (m : Multiset (Fin n)).count i := Finset.sum_comm
    _ = ∑ i : Fin n, ∑ m ∈ monomialConsSlice D b i,
        ((m : Multiset (Fin n)).count i + 1) := by
      apply Finset.sum_congr rfl
      intro i _
      exact monomial_weighted_edges D b i
    _ ≤ ∑ i : Fin n, ∑ m ∈ monomialSlice D b,
        ((m : Multiset (Fin n)).count i + 1) := by
      apply Finset.sum_le_sum
      intro i _
      exact Finset.sum_le_sum_of_subset_of_nonneg (monomialConsSlice_subset D hD b i)
        (fun _ _ _ => Nat.zero_le _)
    _ = ∑ m ∈ monomialSlice D b, ∑ i : Fin n,
        ((m : Multiset (Fin n)).count i + 1) := Finset.sum_comm
    _ = (b + n) * monomialHilbertCount D b := by
      simp [Finset.sum_add_distrib, monomialHilbertCount,
        Nat.mul_comm]

/-- The adjacent binomial counts have exactly the same weight ratio as the
full adjacent monomial slices. -/
theorem monomial_count_choose_step (hn : 0 < n) (b : ℕ) :
    (b + 1) * (n + (b + 1) - 1).choose (b + 1) =
      (n + b) * (n + b - 1).choose b := by
  have h := Nat.add_one_mul_choose_eq (n + b - 1) b
  have ht : n + b - 1 + 1 = n + b := by omega
  have ht' : n + (b + 1) - 1 = n + b := by omega
  rw [ht] at h
  simpa only [ht', Nat.mul_comm] using h.symm

/-- Normalized Hilbert counts decrease along every monomial downset,
expressed by cross multiplication entirely in the natural numbers. -/
theorem monomialHilbertCount_normalized_le (D : Set (Fin n →₀ ℕ))
    (hD : IsLowerSet D) (hn : 0 < n) {a b : ℕ} (hab : a ≤ b) :
    monomialHilbertCount D b * (n + a - 1).choose a ≤
      monomialHilbertCount D a * (n + b - 1).choose b := by
  induction b, hab using Nat.le_induction with
  | base => exact le_rfl
  | succ b hab ih =>
      have hstep := monomialHilbertCount_step D hD b
      have hchoose := monomial_count_choose_step hn b
      apply Nat.le_of_mul_le_mul_left (c := b + 1) ?_ (by omega)
      calc
        (b + 1) * (monomialHilbertCount D (b + 1) * (n + a - 1).choose a) =
            ((b + 1) * monomialHilbertCount D (b + 1)) *
              (n + a - 1).choose a := by ring
        _ ≤ ((b + n) * monomialHilbertCount D b) * (n + a - 1).choose a :=
          Nat.mul_le_mul_right _ hstep
        _ = (b + n) * (monomialHilbertCount D b * (n + a - 1).choose a) := by ring
        _ ≤ (b + n) * (monomialHilbertCount D a * (n + b - 1).choose b) :=
          Nat.mul_le_mul_left _ ih
        _ = monomialHilbertCount D a *
            ((n + b) * (n + b - 1).choose b) := by ring
        _ = (b + 1) * (monomialHilbertCount D a *
            (n + (b + 1) - 1).choose (b + 1)) := by rw [← hchoose]; ring

/-- The usual rational normalized form of the monomial growth inequality. -/
theorem monomialHilbertCount_div_le (D : Set (Fin n →₀ ℕ))
    (hD : IsLowerSet D) (hn : 0 < n) {a b : ℕ} (hab : a ≤ b) :
    (monomialHilbertCount D b : ℚ) / (n + b - 1).choose b ≤
      (monomialHilbertCount D a : ℚ) / (n + a - 1).choose a := by
  have ha : (0 : ℚ) < (n + a - 1).choose a := by
    exact_mod_cast Nat.choose_pos (show a ≤ n + a - 1 by omega)
  have hb : (0 : ℚ) < (n + b - 1).choose b := by
    exact_mod_cast Nat.choose_pos (show b ≤ n + b - 1 by omega)
  apply (div_le_div_iff₀ hb ha).mpr
  exact_mod_cast monomialHilbertCount_normalized_le D hD hn hab

/-- The normalized inequality directly for the finite exponent sets. -/
theorem monomialExponentSlice_normalized_le (D : Set (Fin n →₀ ℕ))
    (hD : IsLowerSet D) (hn : 0 < n) {a b : ℕ} (hab : a ≤ b) :
    (monomialExponentSlice D b).card * (n + a - 1).choose a ≤
      (monomialExponentSlice D a).card * (n + b - 1).choose b := by
  simpa only [card_monomialExponentSlice] using
    monomialHilbertCount_normalized_le D hD hn hab

/-- Standard monomials of any upward-closed monomial exponent set satisfy
the same normalized count inequality. -/
theorem standardMonomialCount_normalized_le (I : Set (Fin n →₀ ℕ))
    (hI : IsUpperSet I) (hn : 0 < n) {a b : ℕ} (hab : a ≤ b) :
    monomialHilbertCount Iᶜ b * (n + a - 1).choose a ≤
      monomialHilbertCount Iᶜ a * (n + b - 1).choose b :=
  monomialHilbertCount_normalized_le Iᶜ hI.compl hn hab

end FrobergFourMixed.Early

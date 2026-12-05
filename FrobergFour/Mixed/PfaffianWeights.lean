module

public import Mathlib.Algebra.BigOperators.Group.Finset.Lemmas
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic

/-! The cyclic assignments of Lemma B.3 and the weight bounds for Proposition 3.2. -/

@[expose] public section

namespace FrobergFourMixed.PfaffianWeights

open Finset
open scoped BigOperators

def prefixWeight (a : ℕ → ℕ) (i : ℕ) : ℕ := ∑ j ∈ range i, a j

private theorem prefixWeight_succ (a : ℕ → ℕ) (i : ℕ) :
    prefixWeight a (i + 1) = prefixWeight a i + a i := sum_range_succ a i

private theorem prefixWeight_mono (a : ℕ → ℕ) : Monotone (prefixWeight a) :=
  fun _ _ h => sum_le_sum_of_subset (range_mono h)

/-- The residual slots visited by assigning consecutive blocks of lengths `a i`
around a cycle of `M` slots. -/
def cyclicOmissions (M : ℕ) (a : ℕ → ℕ) (i : ℕ) : Finset ℕ :=
  (range (a i)).image (fun x => (prefixWeight a i + x) % M)

theorem cyclicOmissions_card (M : ℕ) (a : ℕ → ℕ) (i : ℕ) (hi : a i ≤ M) :
    (cyclicOmissions M a i).card = a i := by
  calc
    (cyclicOmissions M a i).card = (range (a i)).card := ?_
    _ = a i := card_range _
  apply card_image_iff.mpr
  intro x hx y hy hxy
  have hx' : x < a i := mem_range.mp hx
  have hy' : y < a i := mem_range.mp hy
  have heq : x ≡ y [MOD M] :=
    Nat.ModEq.add_left_cancel' (prefixWeight a i) hxy
  change x % M = y % M at heq
  rwa [Nat.mod_eq_of_lt (hx'.trans_le hi), Nat.mod_eq_of_lt (hy'.trans_le hi)] at heq

theorem cyclicOmissions_subset (M : ℕ) (a : ℕ → ℕ) (i : ℕ) (hM : 0 < M) :
    cyclicOmissions M a i ⊆ range M := by
  intro j hj
  obtain ⟨x, _, rfl⟩ := mem_image.mp hj
  exact mem_range.mpr (Nat.mod_lt _ hM)

/-- If the total block length is at most `b*M`, every slot occurs in the
omission sets of at most `b` columns. In Lemma B.3, `b` is two. -/
theorem cyclicOmissions_column_bound (M b r : ℕ) (a : ℕ → ℕ) (hM : 0 < M)
    (htotal : prefixWeight a r ≤ b * M) (j : ℕ) :
    ((range r).filter (fun i => j ∈ cyclicOmissions M a i)).card ≤ b := by
  classical
  let cols := (range r).filter (fun i => j ∈ cyclicOmissions M a i)
  have hex (i : ℕ) (hi : i ∈ cols) :
      ∃ x, x < a i ∧ (prefixWeight a i + x) % M = j := by
    obtain ⟨x, hx, he⟩ := mem_image.mp (mem_filter.mp hi).2
    exact ⟨x, mem_range.mp hx, he⟩
  choose x hx hres using hex
  let n (i : ℕ) : ℕ := if hi : i ∈ cols then prefixWeight a i + x i hi else 0
  have hrange (i) (hi : i ∈ cols) :
      prefixWeight a i ≤ n i ∧ n i < prefixWeight a (i + 1) := by
    simp only [n, dite_eq_left hi, prefixWeight_succ]
    exact ⟨Nat.le_add_right _ _, Nat.add_lt_add_left (hx i hi) _⟩
  have hmod (i) (hi : i ∈ cols) : n i % M = j := by
    simpa only [n, dite_eq_left hi] using hres i hi
  have hlt (i) (hi : i ∈ cols) : n i < b * M := by
    have hir : i < r := mem_range.mp (mem_filter.mp hi).1
    exact (hrange i hi).2.trans_le ((prefixWeight_mono a hir).trans htotal)
  have hsep (i i') (hi : i ∈ cols) (hi' : i' ∈ cols) (hii' : i < i') : n i < n i' :=
    (hrange i hi).2.trans_le ((prefixWeight_mono a hii').trans (hrange i' hi').1)
  rw [← card_range b]
  apply card_le_card_of_injOn (fun i => n i / M)
  · intro i hi
    exact mem_range.mpr ((Nat.div_lt_iff_lt_mul hM).mpr (hlt i hi))
  · intro i hi i' hi' he
    change n i / M = n i' / M at he
    have he' : n i = n i' := by
      calc
        n i = M * (n i / M) + n i % M := (Nat.div_add_mod _ _).symm
        _ = M * (n i' / M) + n i' % M := by rw [he, hmod i hi, hmod i' hi']
        _ = n i' := Nat.div_add_mod _ _
    rcases lt_trichotomy i i' with h | h | h
    · exact False.elim ((hsep i i' hi hi' h).ne he')
    · exact h
    · exact False.elim ((hsep i' i hi' hi h).ne he'.symm)

/-- A union of two omitted labels loses at most four columns in the six-column
plane interpolation argument. -/
theorem cyclicOmissions_pair_bound (M r : ℕ) (a : ℕ → ℕ) (hM : 0 < M)
    (htotal : prefixWeight a r ≤ 2 * M) (j j' : ℕ) :
    ((range r).filter (fun i => j ∈ cyclicOmissions M a i ∨ j' ∈ cyclicOmissions M a i)).card
      ≤ 4 := by
  let s := (range r).filter (fun i => j ∈ cyclicOmissions M a i)
  let t := (range r).filter (fun i => j' ∈ cyclicOmissions M a i)
  have heq : (range r).filter (fun i => j ∈ cyclicOmissions M a i ∨ j' ∈ cyclicOmissions M a i)
      = s ∪ t := by
    ext i
    simp [s, t, and_or_left]
  rw [heq]
  exact (card_union_le s t).trans (Nat.add_le_add
    (cyclicOmissions_column_bound M 2 r a hM htotal j)
    (cyclicOmissions_column_bound M 2 r a hM htotal j'))

/-- The total number of factors introduced in the first j rounds is at most
twice j when the six prescribed weights are assigned cyclically. -/
theorem cyclicOmissions_round_budget (M r j : ℕ) (a : ℕ → ℕ) (hM : 0 < M)
    (htotal : prefixWeight a r ≤ 2 * M) :
    (∑ i ∈ range r, ((cyclicOmissions M a i).filter (fun q => q < j)).card) ≤ 2 * j := by
  have he (i : ℕ) :
      (cyclicOmissions M a i).filter (fun q => q < j) =
        (range j).filter (fun q => q ∈ cyclicOmissions M a i) := by
    ext q
    simp [and_comm]
  simp_rw [he, card_eq_sum_ones, sum_filter]
  rw [sum_comm]
  have hbound (q) (_hq : q ∈ range j) :
      (∑ i ∈ range r, if q ∈ cyclicOmissions M a i then 1 else 0) ≤ 2 := by
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    exact cyclicOmissions_column_bound M 2 r a hM htotal q
  exact (sum_le_sum hbound).trans_eq (by simp [mul_comm])

def lowDeficit (p : ℤ) (d : ℕ → ℤ) (k : ℕ) : ℤ := ∑ i ∈ range k, (p - d i)

def columnWeight (p : ℤ) (d : ℕ → ℤ) (k i : ℕ) : ℤ :=
  if i < k then p + 1 - d i else d i - p

/-- Doubled weights for the retained vertices of Proposition B.4. Omitted
vertices each have doubled weight one. -/
def doubledRetainedWeight (p : ℤ) (d : ℕ → ℤ) (i : ℕ) : ℤ := 2 * p + 1 - 2 * d i

theorem positive_weight_total (p : ℤ) (d : ℕ → ℤ) (k : ℕ) :
    (∑ i ∈ range k, doubledRetainedWeight p d i) +
        (2 * p + k + 1 - 2 * (lowDeficit p d k + k)) = 2 * p + 1 := by
  have h (i : ℕ) : doubledRetainedWeight p d i = 2 * (p - d i) + 1 := by
    unfold doubledRetainedWeight
    omega
  simp only [h, sum_add_distrib, sum_const, card_range, nsmul_eq_mul, mul_one,
    ← mul_sum, lowDeficit]
  omega

/-- The weighted presentation has an odd number of vertices. -/
theorem positive_weight_odd (p K : ℤ) (k : ℕ) :
    ((k : ℤ) + (2 * p + k + 1 - 2 * K)) % 2 = 1 := by omega

def layoutHalf (p K : ℤ) (k : ℕ) : ℤ := p + ((k : ℤ) + 1) / 2 - K

def layoutParity (k : ℕ) : ℤ := ((k : ℤ) + 1) % 2

theorem layout_size (p K : ℤ) (k : ℕ) :
    2 * layoutHalf p K k + layoutParity k = 2 * p + k + 1 - 2 * K := by
  unfold layoutHalf layoutParity
  omega

theorem layout_column_budget (p q : ℤ) (d : ℕ → ℤ) (k : ℕ) :
    q + 3 - layoutHalf p (lowDeficit p d k + k) k - layoutParity k =
      lowDeficit p d k + 2 + ((k : ℤ) + 1) / 2 + (q - p) := by
  unfold layoutHalf layoutParity
  omega

/-- In the remaining case of Proposition 3.2, an omitted block smaller than
the size required by Lemma B.3 has exactly two retained degrees. -/
theorem layout_half_or_exception (p : ℤ) (d : ℕ → ℤ) (k : ℕ)
    (hk : 1 ≤ k) (hmin : 2 ≤ d 0) (hK : lowDeficit p d k + k ≤ p) :
    2 ≤ layoutHalf p (lowDeficit p d k + k) k ∨ k = 2 ∧ d 0 + d 1 = p + 2 := by
  by_cases hk1 : k = 1
  · subst k
    left
    simpa [lowDeficit, layoutHalf] using hmin
  by_cases hk2 : k = 2
  · subst k
    have hsum : lowDeficit p d 2 = (p - d 0) + (p - d 1) := by
      simp [lowDeficit, sum_range_succ]
      omega
    unfold layoutHalf
    omega
  · left
    unfold layoutHalf
    omega

/-- The arithmetic that selects the six columns of Proposition 3.2.
The first `k` degrees are at most `p`, and the remaining degrees exceed `p`.
When `k` is at least six only the bound on the low degrees is needed. -/
theorem six_column_bounds (p q : ℤ) (d : ℕ → ℤ) (k : ℕ)
    (hq₁ : p - 1 ≤ q) (hq₂ : q ≤ p)
    (hlo : ∀ i < k, d i ≤ p) (hhi : ∀ i < 6, k ≤ i → p < d i)
    (hS : ∑ i ∈ range 6, d i ≤ 3 * (p + q) + 4) :
    let A := q + 3 - layoutHalf p (lowDeficit p d k + k) k - layoutParity k
    (∀ i < 6, 0 < columnWeight p d k i ∧ columnWeight p d k i ≤ A) ∧
      (∑ i ∈ range 6, columnWeight p d k i) ≤ 2 * A := by
  rw [layout_column_budget]
  let X := lowDeficit p d k
  let A := X + 2 + ((k : ℤ) + 1) / 2 + (q - p)
  change (∀ i < 6, 0 < columnWeight p d k i ∧ columnWeight p d k i ≤ A) ∧
    (∑ i ∈ range 6, columnWeight p d k i) ≤ 2 * A
  have hX₀ : 0 ≤ X := sum_nonneg (fun i hi => sub_nonneg.mpr (hlo i (mem_range.mp hi)))
  have hloBound (i) (hi : i < k) : 0 < columnWeight p d k i ∧ columnWeight p d k i ≤ A := by
    have hX : p - d i ≤ X := single_le_sum
      (fun j hj => sub_nonneg.mpr (hlo j (mem_range.mp hj))) (mem_range.mpr hi)
    have hlo' := hlo i hi
    simp only [columnWeight, ite_eq_left hi, A]
    omega
  have hsumLow (n) (hn : n ≤ k) :
      (∑ i ∈ range n, columnWeight p d k i) = lowDeficit p d n + n := by
    have hw : ∀ i ∈ range n, columnWeight p d k i = (p - d i) + 1 := by
      intro i hi
      simp only [columnWeight, ite_eq_left ((mem_range.mp hi).trans_le hn)]
      omega
    simp only [sum_congr rfl hw, sum_add_distrib, sum_const, card_range, nsmul_eq_mul,
      mul_one, lowDeficit]
  by_cases hk : 6 ≤ k
  · refine ⟨fun i hi => hloBound i (hi.trans_le hk), ?_⟩
    have hlow : lowDeficit p d 6 ≤ X := sum_le_sum_of_subset_of_nonneg (range_mono hk)
      (fun i hi _ => sub_nonneg.mpr (hlo i (mem_range.mp hi)))
    rw [hsumLow 6 hk]
    dsimp [A]
    omega
  have hk' : k ≤ 6 := by omega
  let h := 6 - k
  let high (j : ℕ) := d (k + j) - p
  let Y := ∑ j ∈ range h, high j
  have hkAdd : k + h = 6 := by dsimp [h]; omega
  have hhigh (j : ℕ) (hj : j ∈ range h) : 1 ≤ high j := by
    have hj' : j < h := mem_range.mp hj
    have hd := hhi (k + j) (by omega) (by omega)
    dsimp [high]
    omega
  have hSplit (f : ℕ → ℤ) : (∑ i ∈ range 6, f i) =
      (∑ i ∈ range k, f i) + ∑ j ∈ range h, f (k + j) := by
    conv_lhs => rw [← hkAdd, sum_range_add]
  have hY : Y ≤ X + 3 * (q - p) + 4 := by
    have hXform : X = (k : ℤ) * p - ∑ i ∈ range k, d i := by
      simp [X, lowDeficit, sum_sub_distrib]
    have hYform : Y = (∑ j ∈ range h, d (k + j)) - (h : ℤ) * p := by
      simp [Y, high, sum_sub_distrib]
    have hconst : (k : ℤ) * p + (h : ℤ) * p = 6 * p := by
      rw [← add_mul, ← Nat.cast_add, hkAdd]
      norm_num
    rw [hSplit d] at hS
    omega
  refine ⟨?_, ?_⟩
  · intro i hi
    by_cases hik : i < k
    · exact hloBound i hik
    have hj : i - k ∈ range h := mem_range.mpr (by omega)
    have hji : k + (i - k) = i := by omega
    have hweight : columnWeight p d k i = high (i - k) := by
      simp [columnWeight, hik, high, hji]
    have hcount : ((range h).erase (i - k)).card = h - 1 := by
      rw [card_erase_of_mem hj, card_range]
    have hone : (↑(((range h).erase (i - k)).card) : ℤ) ≤
        ∑ j ∈ (range h).erase (i - k), high j := by
      simpa only [sum_const, nsmul_eq_mul, mul_one] using
        (sum_le_sum (fun j hj' => hhigh j (mem_of_mem_erase hj')) :
          ∑ _j ∈ (range h).erase (i - k), (1 : ℤ) ≤ _)
    have hpartition := sum_erase_add (range h) high hj
    have hpos := hhigh _ hj
    rw [hcount] at hone
    change _ + _ = Y at hpartition
    rw [hweight]
    dsimp [A]
    omega
  · have hw : (∑ j ∈ range h, columnWeight p d k (k + j)) = Y := by
      apply sum_congr rfl
      intro j _
      simp [columnWeight, high]
    rw [hSplit, hsumLow k le_rfl, hw]
    change X + k + Y ≤ 2 * A
    dsimp [A]
    omega

/-- The four unchanged rows in the odd-block induction impose total vanishing
order strictly exceeding twice the curve degree. -/
theorem odd_round_apolar_order (d j : ℤ) (a : ℕ → ℤ)
    (ha : ∑ i ∈ range 4, a i ≤ 2 * j) :
    let v := 2 * d - 1 + j
    2 * v < ∑ i ∈ range 4, max 0 (v - d - a i + 1) := by
  dsimp only
  let v := 2 * d - 1 + j
  change 2 * v < ∑ i ∈ range 4, max 0 (v - d - a i + 1)
  have hsum : (∑ i ∈ range 4, ((v - d + 1) - a i)) = 4 * (v - d + 1) -
      ∑ i ∈ range 4, a i := by
    rw [sum_sub_distrib]
    simp
  have hle : (∑ i ∈ range 4, ((v - d + 1) - a i)) ≤
      ∑ i ∈ range 4, max 0 (v - d - a i + 1) := by
    apply sum_le_sum
    intro i _
    have h := le_max_right 0 (v - d - a i + 1)
    omega
  rw [hsum] at hle
  dsimp [v] at hle ⊢
  omega

end FrobergFourMixed.PfaffianWeights

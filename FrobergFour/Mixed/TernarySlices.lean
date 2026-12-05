module

public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finsupp.Weight
public import Mathlib.Order.Interval.Finset.Nat

/-!
# Slice updates for ternary monomial matchings

Fix the first exponent of the source monomials. Order them by decreasing
third exponent. In a slice of the target with fixed first exponent, the
available third exponents form an initial interval. The next row chooses
the smallest feasible first exponent, then the largest feasible third
exponent. This file gives the exact remaining intervals under this rule.
-/

@[expose] public section

namespace FrobergFour.Mixed.Ternary

/-- The ternary monomial of total degree `k` with first exponent `i` and
third exponent `v`, when `i + v ≤ k`. -/
noncomputable def sliceMonomial (k i v : ℕ) : Fin 3 →₀ ℕ :=
  Finsupp.single 0 i + Finsupp.single 1 (k - i - v) + Finsupp.single 2 v

theorem sliceMonomial_degree {k i v : ℕ} (h : i + v ≤ k) :
    (sliceMonomial k i v).degree = k := by
  simp only [sliceMonomial, map_add, Finsupp.degree_single]
  omega

/-- A shift of the first exponent by `j` leaves `a - j` factors for the
other variables. The resulting interval in the third exponent is exactly
the divisibility condition for the two monomials. -/
theorem sliceMonomial_dvd_iff {k i v a r : ℕ} (j : Fin (a + 1))
    (_hv : i + v ≤ k) (hr : i + j.val + r ≤ k + a) :
    sliceMonomial k i v ≤ sliceMonomial (k + a) (i + j.val) r ↔
      v ≤ r ∧ r ≤ v + (a - j.val) := by
  have hj := j.isLt
  constructor
  · intro h
    have h1 := h 1
    have h2 := h 2
    simp [sliceMonomial] at h1 h2
    omega
  · rintro ⟨h₁, h₂⟩ t
    have ht : t = 0 ∨ t = 1 ∨ t = 2 := by omega
    rcases ht with rfl | rfl | rfl <;> simp [sliceMonomial] <;> omega

variable {a : ℕ}

/-- The largest original count among columns of smaller first exponent. -/
def earlierHeight (c : Fin (a + 1) → ℕ) (j : Fin (a + 1)) : ℕ :=
  (Finset.univ.filter fun l => l < j).sup c

theorem earlierHeight_le_iff (c : Fin (a + 1) → ℕ) (j : Fin (a + 1)) (v : ℕ) :
    earlierHeight c j ≤ v ↔ ∀ l < j, c l ≤ v := by
  simp [earlierHeight, Finset.sup_le_iff]

/-- A row can first fit in column `j` precisely when its third exponent
reaches every earlier interval's end and is still within this one. -/
def assignedColumn (c : Fin (a + 1) → ℕ) (j : Fin (a + 1)) (v : ℕ) : Prop :=
  earlierHeight c j ≤ v ∧ v < c j

theorem existsUnique_assignedColumn {c : Fin (a + 1) → ℕ} {v : ℕ}
    (h : ∃ j, v < c j) : ∃! j, assignedColumn c j v := by
  let choices := Finset.univ.filter fun j => v < c j
  have hne : choices.Nonempty := by
    obtain ⟨j, hj⟩ := h
    exact ⟨j, by simp [choices, hj]⟩
  let j := choices.min' hne
  have hj : j ∈ choices := Finset.min'_mem _ _
  have hv : v < c j := (Finset.mem_filter.mp hj).2
  have hbefore : ∀ l < j, c l ≤ v := by
    intro l hl
    by_contra! hbad
    exact (not_le_of_gt hl) (Finset.min'_le _ _ (by simp [choices, hbad]))
  refine ⟨j, ⟨(earlierHeight_le_iff c j v).mpr hbefore, hv⟩, ?_⟩
  rintro l ⟨hl, hvl⟩
  apply le_antisymm _ (Finset.min'_le _ _ (by simp [choices, hvl]))
  by_contra! hjl
  exact (not_lt_of_ge ((earlierHeight_le_iff c l v).mp hl j hjl)) hv

/-- The number of factors of the third variable in the greedily chosen
multiplier, for a column whose original height is `height`. -/
def thirdExponentShift (b height : ℕ) : ℕ := height - min b height

/-- Remaining height after matching source rows with third exponent at
least `cut`. There are `b` source rows, with exponents `0, …, b - 1`. -/
def remainingHeight (b : ℕ) (c : Fin (a + 1) → ℕ) (j : Fin (a + 1)) (cut : ℕ) : ℕ :=
  c j - (min b (c j) - max cut (earlierHeight c j))

/-- The prescribed assignments remove a suffix of each available interval.
The recurrence is valid even when the preceding column is full and taller
than the current column. -/
theorem available_iff_lt_remainingHeight
    (b : ℕ) (c : Fin (a + 1) → ℕ) (j : Fin (a + 1)) (cut r : ℕ) :
    (r < c j ∧ ¬∃ v, cut ≤ v ∧ v < b ∧ assignedColumn c j v ∧
      r = v + thirdExponentShift b (c j)) ↔
      r < remainingHeight b c j cut := by
  unfold remainingHeight thirdExponentShift assignedColumn
  constructor
  · rintro ⟨hr, hfree⟩
    by_contra! hbad
    have hrshift : c j - min b (c j) ≤ r := by omega
    let v := r - (c j - min b (c j))
    apply hfree
    refine ⟨v, ?_, ?_, ⟨?_, ?_⟩, ?_⟩ <;> dsimp [v] <;> omega
  · intro hr
    refine ⟨by omega, ?_⟩
    rintro ⟨v, hcut, hb, ⟨hprev, hc⟩, rfl⟩
    omega

open scoped Classical in
/-- Finishing the row slice leaves exactly this many available monomials in
each target column. -/
theorem card_after_slice (b : ℕ) (c : Fin (a + 1) → ℕ) (j : Fin (a + 1)) :
    ((Finset.range (c j)).filter fun r => ¬∃ v, v < b ∧ assignedColumn c j v ∧
      r = v + thirdExponentShift b (c j)).card =
      c j - (min b (c j) - earlierHeight c j) := by
  classical
  have hfilter : ((Finset.range (c j)).filter fun r =>
      ¬∃ v, v < b ∧ assignedColumn c j v ∧ r = v + thirdExponentShift b (c j)) =
      Finset.range (remainingHeight b c j 0) := by
    ext r
    simpa only [Finset.mem_filter, Finset.mem_range, Nat.zero_le, true_and] using
      available_iff_lt_remainingHeight b c j 0 r
  rw [hfilter, Finset.card_range]
  simp [remainingHeight]

/-- The remaining intervals characterize the genuine greedy choice at
row `v`. The capacity bound ensures all selected multipliers have degree
`a`. An earlier column has no feasible point, and a larger third exponent
in the chosen column is already unavailable. -/
theorem assignedTarget_is_greedy {b v : ℕ} {c : Fin (a + 1) → ℕ}
    {j : Fin (a + 1)} (hb : v < b) (hj : assignedColumn c j v)
    (hcap : c j ≤ b + (a - j.val)) :
    let r := v + thirdExponentShift b (c j)
    (v ≤ r ∧ r ≤ v + (a - j.val) ∧ r < remainingHeight b c j (v + 1)) ∧
      (∀ l < j, ∀ w, v ≤ w → remainingHeight b c l (v + 1) ≤ w) ∧
      (∀ w, w < remainingHeight b c j (v + 1) → w ≤ r) := by
  rcases hj with ⟨hprev, hc⟩
  have hheight : remainingHeight b c j (v + 1) =
      v + thirdExponentShift b (c j) + 1 := by
    simp only [remainingHeight, thirdExponentShift]
    omega
  dsimp only
  rw [hheight]
  refine ⟨⟨by omega, ?_, by omega⟩, ?_, by omega⟩
  · unfold thirdExponentShift
    omega
  · intro l hl w hw
    have hc' := (earlierHeight_le_iff c j v).mp hprev l hl
    unfold remainingHeight
    omega

/-- The number of degree-`k` monomials with first exponent `j`. -/
def sliceWidth (k j : ℕ) : ℕ := k + 1 - j

def precedingHeight (i j : ℕ) (c : ℕ → ℕ) : ℕ := (Finset.Ico i j).sup c

/-- The complete update for the source slice at first exponent `i`. -/
def sliceUpdate (k a i : ℕ) (c : ℕ → ℕ) (j : ℕ) : ℕ :=
  if i ≤ j ∧ j ≤ i + a then
    c j - (min (sliceWidth k (i + a)) (c j) - precedingHeight i j c)
  else c j

theorem sliceUpdate_eq_remainingHeight (k a i : ℕ) (c : ℕ → ℕ) (j : Fin (a + 1)) :
    sliceUpdate k a i c (i + j.val) = remainingHeight (sliceWidth k (i + a))
      (fun l => c (i + l.val)) j 0 := by
  have hprefix : precedingHeight i (i + j.val) c = earlierHeight (fun l => c (i + l.val)) j := by
    apply le_antisymm
    · apply Finset.sup_le_iff.mpr
      intro x hx
      have hi := (Finset.mem_Ico.mp hx).1
      have hj := (Finset.mem_Ico.mp hx).2
      let l : Fin (a + 1) := ⟨x - i, by have := j.isLt; omega⟩
      have hl : l < j := by change x - i < j.val; omega
      have heq : i + l.val = x := by dsimp [l]; omega
      rw [← heq]
      exact Finset.le_sup (f := fun l : Fin (a + 1) => c (i + l.val))
        (Finset.mem_filter.mpr ⟨Finset.mem_univ l, hl⟩)
    · apply Finset.sup_le_iff.mpr
      intro l hl
      have hlt := (Finset.mem_filter.mp hl).2
      apply Finset.le_sup
      exact Finset.mem_Ico.mpr ⟨by omega, by have := Fin.lt_def.mp hlt; omega⟩
  have hj : i ≤ i + j.val ∧ i + j.val ≤ i + a := by have := j.isLt; omega
  simp [sliceUpdate, hj, remainingHeight, hprefix]

theorem sliceUpdate_le (k a i : ℕ) (c : ℕ → ℕ) (j : ℕ) :
    sliceUpdate k a i c j ≤ c j := by
  unfold sliceUpdate
  split <;> omega

/-- Before the full terminal columns, successive heights increase strictly
except along the initial zeros and a possible plateau at height `m`. -/
def SliceGrowth (m u v : ℕ) : Prop :=
  u ≤ v ∧ (u = v → u = 0 ∨ u = m)

/-- The slice counts used in the ternary matching induction. -/
structure SliceProfile (k m : ℕ) (c : ℕ → ℕ) : Prop where
  bounded : ∀ j, c j ≤ sliceWidth k j
  boundedByFirst : ∀ j, c j ≤ m
  fullTail : ∀ ⦃j l⦄, j ≤ l → c j = sliceWidth k j → c l = sliceWidth k l
  growth : ∀ j, c (j + 1) < sliceWidth k (j + 1) → SliceGrowth m (c j) (c (j + 1))

/-- The complement of the leading monomial of the first generic form has
these slice counts. -/
theorem sliceProfile_initial (k m : ℕ) : SliceProfile k m (fun j => min m (sliceWidth k j)) := by
  refine ⟨fun _ => min_le_right _ _, fun _ => min_le_left _ _, ?_, ?_⟩
  · intro j l hj hfull
    unfold sliceWidth at *
    omega
  · intro j hj
    unfold sliceWidth at *
    exact ⟨by omega, fun _ => Or.inr (by omega)⟩

theorem SliceProfile.incomplete_of_le {k m : ℕ} {c : ℕ → ℕ} (hc : SliceProfile k m c)
    {j l : ℕ} (hjl : j ≤ l) (hl : c l < sliceWidth k l) : c j < sliceWidth k j := by
  have hj := hc.bounded j
  by_contra! h
  exact (ne_of_lt hl) (hc.fullTail hjl (le_antisymm hj h))

theorem SliceProfile.mono_before_full {k m : ℕ} {c : ℕ → ℕ} (hc : SliceProfile k m c)
    {j l : ℕ} (hjl : j ≤ l) (hl : c l < sliceWidth k l) : c j ≤ c l := by
  induction l with
  | zero =>
    have : j = 0 := by omega
    subst j
    rfl
  | succ l ih =>
    by_cases h : j = l + 1
    · subst j; rfl
    · exact (ih (by omega) (hc.incomplete_of_le (by omega) hl)).trans (hc.growth l hl).1

theorem SliceProfile.precedingHeight_eq {k m i j : ℕ} {c : ℕ → ℕ}
    (hc : SliceProfile k m c) (hij : i ≤ j) (hj : c j < sliceWidth k j) :
    precedingHeight i (j + 1) c = c j := by
  apply le_antisymm
  · apply Finset.sup_le_iff.mpr
    intro l hl
    exact hc.mono_before_full (by have := (Finset.mem_Ico.mp hl).2; omega) hj
  · exact Finset.le_sup (Finset.mem_Ico.mpr ⟨hij, by omega⟩)

private theorem sliceGrowth_of_update {m b u v w : ℕ} (huv : SliceGrowth m u v)
    (hstrict : 0 < u → u < m → w < u) (hum : u ≤ m) :
    SliceGrowth m (u - (min b u - w)) (v - (min b v - u)) := by
  obtain ⟨hmono, hflat⟩ := huv
  refine ⟨by omega, ?_⟩
  intro hEq
  by_cases hu0 : u = 0
  · exact Or.inl (by omega)
  by_cases hum' : u = m
  · exact Or.inr (by omega)
  have huv' : u < v := by
    by_contra! hLe
    exact (hflat (le_antisymm hmono hLe)).elim hu0 hum'
  have hwu' := hstrict (by omega) (by omega)
  omega

/-- One update preserves the profile once the adjacent pair at the left
edge is controlled. Consecutive updates provide that pair. -/
theorem SliceProfile.update {k m a i : ℕ} {c : ℕ → ℕ} (hc : SliceProfile k m c)
    (ha : m ≤ a) (hi : i + a ≤ k)
    (hleft : ∀ j, j + 1 = i → SliceGrowth m (c j) (c i - sliceWidth k (i + a))) :
    SliceProfile k m (sliceUpdate k a i c) := by
  let b := sliceWidth k (i + a)
  let next := sliceUpdate k a i c
  have hUpdate {j : ℕ} (hl : i ≤ j) (hr : j ≤ i + a) :
      next j = c j - (min b (c j) - precedingHeight i j c) := by
    simp [next, sliceUpdate, hl, hr, b]
  have hOutside {j : ℕ} (h : j < i ∨ i + a < j) : next j = c j := by
    unfold next sliceUpdate
    rw [ite_eq_right (by omega)]
  have hSmall {j : ℕ} (hj : j ≤ i) : c j < sliceWidth k j := by
    have h := hc.boundedByFirst j
    unfold sliceWidth
    omega
  have hOldFull {j : ℕ} (hj : next j = sliceWidth k j) : c j = sliceWidth k j :=
    le_antisymm (hc.bounded j) (hj ▸ sliceUpdate_le k a i c j)
  have hNewFirst : next i = c i - b := by
    have hEmpty : precedingHeight i i c = 0 := by simp [precedingHeight]
    rw [hUpdate le_rfl (by omega), hEmpty, Nat.sub_zero]
    omega
  refine ⟨fun j => (sliceUpdate_le k a i c j).trans (hc.bounded j),
    fun j => (sliceUpdate_le k a i c j).trans (hc.boundedByFirst j), ?_, ?_⟩
  · intro j l hjl hj
    change next l = sliceWidth k l
    have hSame := hOldFull hj
    have hFull := hc.fullTail hjl hSame
    by_cases hlj : l = j
    · simpa only [hlj] using hj
    by_cases hlOut : i + a < l
    · exact (hOutside (Or.inr hlOut)).trans hFull
    have hLeft : i ≤ j := by
      by_contra! h
      exact (ne_of_lt (hSmall h.le)) hSame
    have hsup : c j ≤ precedingHeight i l c :=
      Finset.le_sup (Finset.mem_Ico.mpr ⟨hLeft, by omega⟩)
    have hwidth : b ≤ c j := by rw [hSame]; unfold b sliceWidth; omega
    rw [hUpdate (j := l) (by omega) (by omega), hFull]
    omega
  · intro j hj
    change next (j + 1) < sliceWidth k (j + 1) at hj
    change SliceGrowth m (next j) (next (j + 1))
    by_cases hPrior : j + 1 < i
    · rw [hOutside (j := j) (Or.inl (by omega)), hOutside (Or.inl hPrior)]
      rw [hOutside (Or.inl hPrior)] at hj
      exact hc.growth j hj
    by_cases hEq : j + 1 = i
    · rw [hOutside (j := j) (Or.inl (by omega)), hEq, hNewFirst]
      exact hleft j hEq
    by_cases hAfter : i + a < j + 1
    · rw [hOutside (Or.inr hAfter)] at hj ⊢
      obtain ⟨hLe, hEq'⟩ := hc.growth j hj
      have hDecrease : next j ≤ c j := sliceUpdate_le k a i c j
      refine ⟨hDecrease.trans hLe, ?_⟩
      intro hn
      have hSame : c j = c (j + 1) := by omega
      rw [hn, ← hSame]
      exact hEq' hSame
    have hUpdate' := hUpdate (j := j + 1) (by omega) (by omega)
    have hPrev : c j < sliceWidth k j := by
      by_contra! h
      have hFull : c j = sliceWidth k j := le_antisymm (hc.bounded j) h
      have hFull' := hc.fullTail (show j ≤ j + 1 by omega) hFull
      have hsup : c j ≤ precedingHeight i (j + 1) c :=
        Finset.le_sup (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
      have hb : b ≤ c j := by rw [hFull]; unfold b sliceWidth; omega
      rw [hUpdate', hFull'] at hj
      omega
    have hs := hc.precedingHeight_eq (i := i) (by omega) hPrev
    rw [hs] at hUpdate'
    have hGrowth : SliceGrowth m (c j) (c (j + 1)) := by
      by_cases hInc : c (j + 1) < sliceWidth k (j + 1)
      · exact hc.growth j hInc
      have hFull : c (j + 1) = sliceWidth k (j + 1) :=
        le_antisymm (hc.bounded (j + 1)) (by omega)
      refine ⟨by unfold sliceWidth at *; omega, ?_⟩
      intro hSame
      rw [hUpdate', ← hSame, Nat.sub_eq_zero_of_le (min_le_right _ _), Nat.sub_zero, hSame, hFull] at hj
      exact ((Nat.lt_irrefl _) hj).elim
    rw [hUpdate (j := j) (by omega) (by omega), hUpdate']
    apply sliceGrowth_of_update hGrowth _ (hc.boundedByFirst j)
    intro hPos hBound
    by_cases hji : j = i
    · rw [hji, show precedingHeight i i c = 0 by simp [precedingHeight]]
      exact hji ▸ hPos
    have hPrev' : c (j - 1) < sliceWidth k (j - 1) :=
      hc.incomplete_of_le (Nat.sub_le _ _) hPrev
    have hSucc : j - 1 + 1 = j := by omega
    have hstep := hc.growth (j - 1)
    rw [hSucc] at hstep
    have hlt : c (j - 1) < c j := by
      obtain ⟨hle, heq⟩ := hstep hPrev
      by_contra! h
      have hh := le_antisymm hle h
      rcases heq hh with hz | hm' <;> omega
    have hs' := hc.precedingHeight_eq (i := i) (by omega) hPrev'
    rw [hSucc] at hs'
    rwa [hs']

theorem sliceUpdate_first (k a i : ℕ) (c : ℕ → ℕ) :
    sliceUpdate k a i c i = c i - sliceWidth k (i + a) := by
  simp [sliceUpdate, precedingHeight]
  omega

/-- If any monomial is left in the current first column, all rows of that
source slice were assigned there and later columns are untouched. -/
theorem sliceUpdate_tail_of_first_positive {k a i j : ℕ} {c : ℕ → ℕ}
    (hfirst : 0 < sliceUpdate k a i c i) (hij : i < j) :
    sliceUpdate k a i c j = c j := by
  rw [sliceUpdate_first] at hfirst
  by_cases hj : j ≤ i + a
  · have hs : c i ≤ precedingHeight i j c := Finset.le_sup
      (Finset.mem_Ico.mpr ⟨le_rfl, hij⟩)
    rw [sliceUpdate, ite_eq_left ⟨hij.le, hj⟩]
    omega
  · simp [sliceUpdate, hj]

/-- The preceding update supplies the adjacent growth at the next update's
left edge. A positive first column is left unchanged by subsequent stages. -/
theorem SliceProfile.growth_after_update {k m a i : ℕ} {c : ℕ → ℕ}
    (hc : SliceProfile k m c) (hm : m ≤ a) (hi : i + 1 + a ≤ k) :
    SliceGrowth m (sliceUpdate k a i c i)
      (sliceUpdate k a i c (i + 1) - sliceWidth k (i + 1 + a)) := by
  by_cases hfirst : 0 < sliceUpdate k a i c i
  · have hnext := sliceUpdate_tail_of_first_positive hfirst (show i < i + 1 by omega)
    have hcap := hc.boundedByFirst (i + 1)
    have hinc : c (i + 1) < sliceWidth k (i + 1) := by
      unfold sliceWidth
      omega
    have hgr := (hc.growth i hinc).1
    rw [hnext, sliceUpdate_first]
    rw [sliceUpdate_first] at hfirst
    unfold sliceWidth at hfirst ⊢
    have hlt : c i - (k + 1 - (i + a)) < c (i + 1) - (k + 1 - (i + 1 + a)) := by
      omega
    exact ⟨hlt.le, fun h => (hlt.ne h).elim⟩
  · have h : sliceUpdate k a i c i = 0 := by omega
    rw [h]
    exact ⟨Nat.zero_le _, fun _ => Or.inl rfl⟩

/-- Process successive first-coordinate slices, starting at zero. -/
def sliceUpdates (k a : ℕ) (c : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0 => c
  | i + 1 => sliceUpdate k a i (sliceUpdates k a c i)

/-- The strict profile persists through the entire run of slice updates. -/
theorem SliceProfile.updates {k m a : ℕ} {c : ℕ → ℕ}
    (hc : SliceProfile k m c) (hm : m ≤ a) (n : ℕ) (hn : n ≤ k + 1 - a) :
    SliceProfile k m (sliceUpdates k a c n) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => exact hc
    | succ i =>
      have hcur := ih i (by omega) (by omega)
      change SliceProfile k m (sliceUpdate k a i (sliceUpdates k a c i))
      apply hcur.update hm (by omega)
      intro j hj
      have hprev := ih j (by omega) (by omega)
      rw [← hj]
      exact hprev.growth_after_update hm (by omega)

/-- Moving one column to the right and performing one source update can
only increase the height, as long as the new column is incomplete. -/
theorem SliceProfile.prev_le_update_of_incomplete {k m a i j : ℕ} {c : ℕ → ℕ}
    (hc : SliceProfile k m c) (hij : i ≤ j)
    (hinc : sliceUpdate k a i c (j + 1) < sliceWidth k (j + 1)) :
    c j ≤ sliceUpdate k a i c (j + 1) ∧ c j < sliceWidth k j := by
  by_cases hright : i + a < j + 1
  · have hsame : sliceUpdate k a i c (j + 1) = c (j + 1) := by
      simp [sliceUpdate, show ¬j + 1 ≤ i + a by omega]
    rw [hsame] at hinc ⊢
    exact ⟨(hc.growth j hinc).1, hc.incomplete_of_le (by omega) hinc⟩
  have hle : j + 1 ≤ i + a := by omega
  have hupdate : sliceUpdate k a i c (j + 1) =
      c (j + 1) - (min (sliceWidth k (i + a)) (c (j + 1)) - precedingHeight i (j + 1) c) := by
    simp [sliceUpdate, hle, show i ≤ j + 1 by omega]
  have hj : c j < sliceWidth k j := by
    by_contra! h
    have hfull : c j = sliceWidth k j := le_antisymm (hc.bounded j) h
    have hfull' := hc.fullTail (show j ≤ j + 1 by omega) hfull
    have hs : c j ≤ precedingHeight i (j + 1) c :=
      Finset.le_sup (Finset.mem_Ico.mpr ⟨hij, by omega⟩)
    rw [hupdate, hfull'] at hinc
    rw [hfull] at hs
    unfold sliceWidth at *
    omega
  have hle' : c j ≤ c (j + 1) := by
    by_cases h : c (j + 1) < sliceWidth k (j + 1)
    · exact (hc.growth j h).1
    · have hw := hc.bounded (j + 1)
      unfold sliceWidth at *
      omega
  rw [hupdate, hc.precedingHeight_eq hij hj]
  exact ⟨by omega, hj⟩

/-- At fixed multiplier first exponent, the available heights along a
diagonal grow across the source updates until a full column is reached. -/
theorem SliceProfile.diagonal_le_of_incomplete {k m a : ℕ} {c : ℕ → ℕ}
    (hc : SliceProfile k m c) (hm : m ≤ a) {i₀ i₁ r : ℕ}
    (hi : i₀ ≤ i₁) (hstage : i₁ ≤ k + 1 - a)
    (hinc : sliceUpdates k a c i₁ (i₁ + r) < sliceWidth k (i₁ + r)) :
    sliceUpdates k a c i₀ (i₀ + r) ≤ sliceUpdates k a c i₁ (i₁ + r) := by
  induction i₁ with
  | zero =>
    have h : i₀ = 0 := by omega
    subst i₀
    rfl
  | succ n ih =>
    by_cases hEq : i₀ = n + 1
    · subst i₀
      rfl
    have hprev := hc.updates hm n (by omega)
    have hIndex : n + 1 + r = n + r + 1 := by omega
    rw [hIndex] at hinc ⊢
    have hn := hprev.prev_le_update_of_incomplete (j := n + r) (by omega) hinc
    exact (ih (by omega) (by omega) hn.2).trans hn.1

/-- A column strictly to the right of the previously accessible columns
still has its original height. -/
theorem sliceUpdates_rightmost_unchanged (k a : ℕ) (c : ℕ → ℕ) {n j : ℕ}
    (hj : n + a ≤ j) : sliceUpdates k a c n j = c j := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change sliceUpdate k a n (sliceUpdates k a c n) j = _
    have h : ¬j ≤ n + a := by omega
    simp [sliceUpdate, h, ih (by omega)]

/-- If all shifted source monomials were initially available, earlier
source slices cannot exhaust the rightmost eligible column of the current
slice. Thus every source row has a greedy assignment. -/
theorem existsUnique_assignedColumn_of_purePower (k a i v : ℕ) (c : ℕ → ℕ)
    (hv : v < c (i + a)) :
    ∃! j, assignedColumn (fun l : Fin (a + 1) => sliceUpdates k a c i (i + l.val)) j v := by
  apply existsUnique_assignedColumn
  refine ⟨Fin.last a, ?_⟩
  simpa [sliceUpdates_rightmost_unchanged k a c (n := i) (j := i + a) le_rfl] using hv

/-- The greedy multipliers satisfy the order condition used in the unique
determinant argument. If a later source divides an earlier target, either
the later multiplier has a smaller first exponent or its first exponent
agrees and its third exponent is at least as large. -/
theorem SliceProfile.assignedMultiplier_mono {k m a : ℕ} {c : ℕ → ℕ}
    (hc : SliceProfile k m c) (hm : m ≤ a) {i₀ i₁ v₀ v₁ : ℕ}
    (hi : i₀ ≤ i₁) (hstage : i₁ + a ≤ k)
    {j₀ j₁ : Fin (a + 1)}
    (hrow₀ : v₀ < sliceWidth k (i₀ + a))
    (hrow₁ : v₁ < sliceWidth k (i₁ + a))
    (h₀ : assignedColumn (fun l => sliceUpdates k a c i₀ (i₀ + l.val)) j₀ v₀)
    (h₁ : assignedColumn (fun l => sliceUpdates k a c i₁ (i₁ + l.val)) j₁ v₁)
    (hdiv : v₁ ≤ v₀ + thirdExponentShift (sliceWidth k (i₀ + a))
      (sliceUpdates k a c i₀ (i₀ + j₀.val))) :
    j₁ ≤ j₀ ∧ (j₁ = j₀ →
      thirdExponentShift (sliceWidth k (i₀ + a)) (sliceUpdates k a c i₀ (i₀ + j₀.val)) ≤
        thirdExponentShift (sliceWidth k (i₁ + a)) (sliceUpdates k a c i₁ (i₁ + j₁.val))) := by
  let b₀ := sliceWidth k (i₀ + a)
  let b₁ := sliceWidth k (i₁ + a)
  let c₀ (l : Fin (a + 1)) := sliceUpdates k a c i₀ (i₀ + l.val)
  let c₁ (l : Fin (a + 1)) := sliceUpdates k a c i₁ (i₁ + l.val)
  change v₀ < b₀ at hrow₀
  change v₁ < b₁ at hrow₁
  change assignedColumn c₀ j₀ v₀ at h₀
  change assignedColumn c₁ j₁ v₁ at h₁
  change v₁ ≤ v₀ + thirdExponentShift b₀ (c₀ j₀) at hdiv
  change j₁ ≤ j₀ ∧ (j₁ = j₀ → thirdExponentShift b₀ (c₀ j₀) ≤ thirdExponentShift b₁ (c₁ j₁))
  have hwidth₀ : c₀ j₀ ≤ sliceWidth k (i₀ + j₀.val) :=
    (hc.updates hm i₀ (by omega)).bounded _
  have hwidth₁ : c₁ j₀ ≤ sliceWidth k (i₁ + j₀.val) :=
    (hc.updates hm i₁ (by omega)).bounded _
  have hlt₀ : v₀ < c₀ j₀ := h₀.2
  have hv₀ : v₀ + thirdExponentShift b₀ (c₀ j₀) < c₀ j₀ := by
    unfold thirdExponentShift
    omega
  have hfits : v₁ < c₁ j₀ ∧ thirdExponentShift b₀ (c₀ j₀) ≤ thirdExponentShift b₁ (c₁ j₀) := by
    have hj := j₀.isLt
    by_cases hfull : c₁ j₀ = sliceWidth k (i₁ + j₀.val)
    · rw [hfull]
      unfold thirdExponentShift
      dsimp [b₀, b₁] at *
      unfold sliceWidth at *
      omega
    · have hinc : c₁ j₀ < sliceWidth k (i₁ + j₀.val) :=
        lt_of_le_of_ne hwidth₁ hfull
      have hdiag : c₀ j₀ ≤ c₁ j₀ := hc.diagonal_le_of_incomplete hm hi (by omega) hinc
      unfold thirdExponentShift
      dsimp [b₀, b₁] at *
      unfold sliceWidth at *
      omega
  refine ⟨?_, fun h => h ▸ hfits.2⟩
  by_contra! h
  exact (not_lt_of_ge ((earlierHeight_le_iff c₁ j₁ v₁).mp h₁.1 j₀ h)) hfits.1

/-- A partial source slice gives the same count update as its full width
if every accessible target column is at most the partial source height. -/
theorem remainingHeight_of_partial {b b' : ℕ} (c : Fin (a + 1) → ℕ) (j : Fin (a + 1))
    (hbb : b ≤ b') (hc : c j ≤ b) (cut : ℕ) :
    remainingHeight b c j cut = remainingHeight b' c j cut := by
  simp [remainingHeight, Nat.min_eq_right hc, Nat.min_eq_right (hc.trans hbb)]

/-- If a source slice is partial, upward closure of the monomial ideal
puts its first excluded third exponent outside every accessible target
interval. -/
theorem partialSource_bounds_target {k i a b : ℕ} (I : Set (Fin 3 →₀ ℕ))
    (hup : ∀ {u v}, u ≤ v → u ∈ I → v ∈ I)
    (hdeg : i + b ≤ k) (hbad : sliceMonomial k i b ∈ I)
    (c : Fin (a + 1) → ℕ)
    (havailable : ∀ j v, v < c j →
      i + j.val + v ≤ k + a ∧ sliceMonomial (k + a) (i + j.val) v ∉ I) :
    ∀ j, c j ≤ b := by
  intro j
  by_contra! h
  obtain ⟨hdeg', hfree⟩ := havailable j b h
  have hdvd := (sliceMonomial_dvd_iff j hdeg hdeg').mpr ⟨le_rfl, Nat.le_add_right _ _⟩
  exact hfree (hup hdvd hbad)

theorem sliceUpdates_antitone (k a : ℕ) (c : ℕ → ℕ) (j : ℕ) :
    Antitone (fun n => sliceUpdates k a c n j) :=
  antitone_nat_of_succ_le (fun n => sliceUpdate_le k a n (sliceUpdates k a c n) j)

/-- A short, incomplete column lying below the current source height loses
at least one unit at every accessible update while it remains positive. -/
theorem SliceProfile.update_lt_of_short_positive {k m a i j : ℕ} {c : ℕ → ℕ}
    (hc : SliceProfile k m c) (hij : i ≤ j) (hja : j ≤ i + a) (hpos : 0 < c j)
    (hshort : c j < m) (hinc : c j < sliceWidth k j)
    (hb : c j ≤ sliceWidth k (i + a)) : sliceUpdate k a i c j < c j := by
  by_cases hEq : j = i
  · subst j
    rw [sliceUpdate_first]
    omega
  have hright : j - 1 + 1 = j := by omega
  have hprev := hc.incomplete_of_le (Nat.sub_le j 1) hinc
  have hs := hc.precedingHeight_eq (i := i) (by omega) hprev
  rw [hright] at hs
  have hg := hc.growth (j - 1)
  rw [hright] at hg
  have hearlier : c (j - 1) < c j := by
    obtain ⟨hle, hflat⟩ := hg hinc
    by_contra! h
    have heq := le_antisymm hle h
    rcases hflat heq with hz | hm <;> omega
  rw [sliceUpdate, ite_eq_left ⟨hij, hja⟩, hs, Nat.min_eq_right hb]
  omega

/-- In Nenashev's short-column situation there are enough consecutive
updates to remove the whole column. -/
theorem SliceProfile.zero_at_end_of_short {k m a n j : ℕ} {c : ℕ → ℕ}
    (hc : SliceProfile k m c) (hm : m ≤ a) (hn : n ≤ k + 1 - a)
    (hij : n ≤ j) (hja : j ≤ n + a)
    (hshort : sliceUpdates k a c n j < m)
    (hinc : sliceUpdates k a c n j < sliceWidth k j)
    (hb : sliceUpdates k a c n j ≤ sliceWidth k (n + a)) :
    sliceUpdates k a c (k + 1 - a) j = 0 := by
  by_cases hz : sliceUpdates k a c n j = 0
  · exact Nat.eq_zero_of_le_zero (hz ▸ sliceUpdates_antitone k a c j hn)
  have hstage : n < k + 1 - a := by
    unfold sliceWidth at hb
    omega
  have hnext := (hc.updates hm n hn).update_lt_of_short_positive hij hja (by omega) hshort hinc hb
  change sliceUpdates k a c (n + 1) j < sliceUpdates k a c n j at hnext
  by_cases heq : n = j
  · subst j
    have hnextZero : sliceUpdates k a c (n + 1) n = 0 := by
      change sliceUpdate k a n (sliceUpdates k a c n) n = 0
      rw [sliceUpdate_first, Nat.sub_eq_zero_of_le hb]
    exact Nat.eq_zero_of_le_zero (hnextZero ▸ sliceUpdates_antitone k a c n (by omega))
  apply hc.zero_at_end_of_short hm (n := n + 1) (by omega) (by omega) (by omega)
    (hnext.trans hshort) (hnext.trans hinc)
  unfold sliceWidth at hb ⊢
  omega
termination_by k + 1 - a - n

/-- A column with a surviving left neighbor cannot lose any monomial
through a source slice lying strictly to its left. -/
theorem SliceProfile.update_right_of_survivor {k m a n j : ℕ} {c : ℕ → ℕ}
    (hc : SliceProfile k m c) (hm : m ≤ a) (hn : n ≤ k + 1 - a) (hij : n ≤ j)
    (hpos : 0 < sliceUpdates k a c (k + 1 - a) j) :
    sliceUpdates k a c (n + 1) (j + 1) = sliceUpdates k a c n (j + 1) := by
  let old := sliceUpdates k a c n
  change sliceUpdate k a n old (j + 1) = old (j + 1)
  unfold sliceUpdate
  split
  · rename_i hrange
    have hbefore : old j ≤ precedingHeight n (j + 1) old :=
      Finset.le_sup (Finset.mem_Ico.mpr ⟨hij, by omega⟩)
    by_contra! hchange
    have hlt : old j < min (sliceWidth k (n + a)) (old (j + 1)) := by omega
    have hp := hc.updates hm n hn
    have hcap := hp.bounded (j + 1)
    have hcap' := hp.boundedByFirst (j + 1)
    change old (j + 1) ≤ m at hcap'
    have hpart : old j < sliceWidth k j := by
      change old (j + 1) ≤ sliceWidth k (j + 1) at hcap
      unfold sliceWidth at *
      omega
    have hz := hc.zero_at_end_of_short hm hn hij (by omega)
      (show old j < m by omega) hpart (show old j ≤ sliceWidth k (n + a) by omega)
    omega
  · rfl

theorem sliceUpdate_mono {c d : ℕ → ℕ} (hcd : ∀ j, c j ≤ d j) (k a i j : ℕ) :
    sliceUpdate k a i c j ≤ sliceUpdate k a i d j := by
  unfold sliceUpdate
  split_ifs
  · have hs : precedingHeight i j c ≤ precedingHeight i j d :=
      Finset.sup_le_iff.mpr (fun l hl => (hcd l).trans (Finset.le_sup hl))
    have hj := hcd j
    omega
  · exact hcd j

theorem sliceUpdate_shift_succ (k a i j : ℕ) (c : ℕ → ℕ) :
    sliceUpdate (k + 1) a (i + 1) c (j + 1) = sliceUpdate k a i (fun l => c (l + 1)) j := by
  have hprefix : precedingHeight (i + 1) (j + 1) c = precedingHeight i j (fun l => c (l + 1)) := by
    apply le_antisymm
    · apply Finset.sup_le_iff.mpr
      intro l hl
      obtain ⟨hlo, hhi⟩ := Finset.mem_Ico.mp hl
      have hl' : l - 1 ∈ Finset.Ico i j := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
      have heq : l - 1 + 1 = l := by omega
      rw [← heq]
      exact Finset.le_sup (f := fun l => c (l + 1)) hl'
    · apply Finset.sup_le_iff.mpr
      intro l hl
      obtain ⟨hlo, hhi⟩ := Finset.mem_Ico.mp hl
      exact Finset.le_sup (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
  have hb : sliceWidth (k + 1) (i + 1 + a) = sliceWidth k (i + a) := by
    unfold sliceWidth
    omega
  have htest : (i + 1 ≤ j + 1 ∧ j + 1 ≤ i + 1 + a) ↔ (i ≤ j ∧ j ≤ i + a) := by omega
  simp only [sliceUpdate, htest, hb, hprefix]

theorem sliceUpdates_shadow_bound (k a : ℕ) (u l : ℕ → ℕ)
    (hbound : ∀ j, u (j + 1) ≤ l j) (n j : ℕ) :
    sliceUpdates (k + 1) a u (n + 1) (j + 1) ≤ sliceUpdates k a l n j := by
  induction n generalizing j with
  | zero => exact (sliceUpdate_le (k + 1) a 0 u (j + 1)).trans (hbound j)
  | succ n ih =>
    change sliceUpdate (k + 1) a (n + 1) (sliceUpdates (k + 1) a u (n + 1)) (j + 1) ≤
      sliceUpdate k a n (sliceUpdates k a l n) j
    rw [sliceUpdate_shift_succ]
    exact sliceUpdate_mono ih k a n j

/-- The degree-to-degree shadow comparison for the greedy construction.
Where a target column has a surviving monomial to its left, the update
leaves all the monomials permitted by the lower-degree shadow. -/
theorem SliceProfile.updates_shadow_agreement {k a m : ℕ} {u l : ℕ → ℕ}
    (hu : SliceProfile (k + 1) m u) (hm : m ≤ a) (ha : a ≤ k + 1)
    (hbound : ∀ j, u (j + 1) ≤ l j) (hmatch : ∀ j, 0 < u j → u (j + 1) = l j)
    (j : ℕ) (hpos : 0 < sliceUpdates (k + 1) a u (k + 2 - a) j) :
    sliceUpdates (k + 1) a u (k + 2 - a) (j + 1) = sliceUpdates k a l (k + 1 - a) j := by
  have hstage : k + 2 - a = (k + 1 - a) + 1 := by omega
  have hstageAgree (n : ℕ) (hn : n ≤ k + 1 - a) :
      sliceUpdates (k + 1) a u (n + 1) (j + 1) = sliceUpdates k a l n j := by
    induction n with
    | zero =>
      rw [hu.update_right_of_survivor hm (n := 0) (by omega) (by omega) hpos]
      exact hmatch j (hpos.trans_le (sliceUpdates_antitone (k + 1) a u j (Nat.zero_le _)))
    | succ n ih =>
      have heq := ih (by omega)
      by_cases hlt : n < j
      · have hsame := hu.update_right_of_survivor hm (n := n + 1) (by omega) (by omega) hpos
        have hle := sliceUpdates_shadow_bound k a u l hbound (n + 1) j
        rw [hsame] at hle ⊢
        refine le_antisymm hle ?_
        rw [heq]
        exact sliceUpdates_antitone k a l j (Nat.le_succ n)
      by_cases hsame : n = j
      · subst n
        change sliceUpdate (k + 1) a (j + 1) (sliceUpdates (k + 1) a u (j + 1)) (j + 1) =
          sliceUpdate k a j (sliceUpdates k a l j) j
        rw [sliceUpdate_shift_succ, sliceUpdate_first, sliceUpdate_first, heq]
      · have hgt : j < n := by omega
        change sliceUpdate (k + 1) a (n + 1) (sliceUpdates (k + 1) a u (n + 1)) (j + 1) =
          sliceUpdate k a n (sliceUpdates k a l n) j
        simp [sliceUpdate, show ¬n + 1 ≤ j + 1 by omega, show ¬n ≤ j by omega, heq]
  rw [hstage]
  exact hstageAgree _ le_rfl

end FrobergFour.Mixed.Ternary

module

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Data.Finsupp.MonomialOrder
public import Mathlib.Data.Finsupp.Weight
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Greedy monomial matchings and generic minors

In the determinant step of Nenashev's proof of ternary Fröberg, rows are
processed in decreasing order and each row takes the largest available label.
An order condition on labels of earlier rows then forces the diagonal product
to appear exactly once in the determinant. The statements below isolate this
step from the combinatorics of constructing the matching.
-/

public section

open scoped BigOperators

namespace FrobergFour.Mixed.Ternary

variable {ι κ : Type*} [Fintype ι] [LinearOrder ι] [LinearOrder κ]

/-- If an alternative matching has the same multiset of labels, then its use
of a given label at a changed row has a corresponding changed diagonal row. -/
private theorem exists_changed_diagonal
    (diagonal alternative : ι → κ) (σ : Equiv.Perm ι)
    (hcount : ∀ a : κ, (Finset.univ.filter fun i => diagonal i = a).card =
      (Finset.univ.filter fun i => alternative i = a).card)
    (hfixed : ∀ i, σ i = i → alternative i = diagonal i)
    {i : ι} (hi : alternative i ≠ diagonal i) :
    ∃ j, diagonal j = alternative i ∧ σ j ≠ j := by
  by_contra! h
  have hsubset : (Finset.univ.filter fun j => diagonal j = alternative i) ⊆
      (Finset.univ.filter fun j => alternative j = alternative i) := by
    intro j hj
    have hd := (Finset.mem_filter.mp hj).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ j, (hfixed j (h j hd)).trans hd⟩
  have hstrict : (Finset.univ.filter fun j => diagonal j = alternative i) ⊂
      (Finset.univ.filter fun j => alternative j = alternative i) := by
    refine Finset.ssubset_iff_subset_ne.mpr ⟨hsubset, ?_⟩
    intro heq
    have hm : i ∈ (Finset.univ.filter fun j => alternative j = alternative i) := by simp
    rw [← heq] at hm
    exact hi ((Finset.mem_filter.mp hm).2.symm)
  exact (Nat.ne_of_lt (Finset.card_lt_card hstrict)) (hcount (alternative i))

/-- The decreasing greedy matching is the only admissible permutation with
its label multiset, provided that an edge to an earlier row's matched column
forces that earlier row's diagonal label to be at most the present one. -/
theorem greedyPermutation_eq_one
    (diagonal alternative : ι → κ) (σ : Equiv.Perm ι)
    (hcount : ∀ a : κ, (Finset.univ.filter fun i => diagonal i = a).card =
      (Finset.univ.filter fun i => alternative i = a).card)
    (hfixed : ∀ i, σ i = i ↔ alternative i = diagonal i)
    (hgreedy : ∀ i, diagonal i < alternative i → i < σ i)
    (hmono : ∀ i, i < σ i → diagonal (σ i) ≤ diagonal i) :
    σ = 1 := by
  classical
  by_contra hσ
  let changed := Finset.univ.filter fun i => σ i ≠ i
  have hchanged : changed.Nonempty := by
    by_contra! hempty
    apply hσ
    ext i
    by_contra hi
    exact (Finset.not_nonempty_iff_eq_empty.mpr hempty) ⟨i, by simpa [changed] using hi⟩
  let least := (changed.image diagonal).min' (hchanged.image diagonal)
  have hleast_mem : least ∈ changed.image diagonal := Finset.min'_mem _ _
  have hleast_le {j : ι} (hj : σ j ≠ j) : least ≤ diagonal j :=
    Finset.min'_le _ _ (Finset.mem_image.mpr ⟨j, by simp [changed, hj], rfl⟩)
  let leastRows := changed.filter fun i => diagonal i = least
  have hleastRows : leastRows.Nonempty := by
    obtain ⟨j, hj, hd⟩ := Finset.mem_image.mp hleast_mem
    exact ⟨j, Finset.mem_filter.mpr ⟨hj, hd⟩⟩
  let i := leastRows.max' hleastRows
  have hi : i ∈ leastRows := Finset.max'_mem _ _
  have hdi : diagonal i = least := (Finset.mem_filter.mp hi).2
  have hmove : σ i ≠ i := (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2
  have hneq : alternative i ≠ diagonal i := fun h => hmove ((hfixed i).mpr h)
  obtain ⟨j, hd, hj⟩ := exists_changed_diagonal diagonal alternative σ
    hcount (fun j => (hfixed j).mp) hneq
  have hlt : diagonal i < alternative i := by
    apply lt_of_le_of_ne _ hneq.symm
    rw [hdi, ← hd]
    exact hleast_le hj
  have hgt : i < σ i := hgreedy i hlt
  have hmove' : σ (σ i) ≠ σ i := fun h => hmove (σ.injective h)
  have hdiag' : diagonal (σ i) = least :=
    le_antisymm (hdi ▸ hmono i hgt) (hleast_le hmove')
  have hmem : σ i ∈ leastRows := by simp [leastRows, changed, hmove', hdiag']
  exact (not_lt_of_ge (Finset.le_max' _ _ hmem)) hgt

omit [Fintype ι] [LinearOrder ι] [LinearOrder κ] in
private theorem prod_X_eq_monomial {R : Type*} [CommSemiring R]
    (s : Finset ι) (f : ι → κ) :
    (∏ i ∈ s, MvPolynomial.X (f i) : MvPolynomial κ R) =
      MvPolynomial.monomial (∑ i ∈ s, Finsupp.single (f i) 1) 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
      rw [Finset.prod_insert hi, Finset.sum_insert hi, ih, MvPolynomial.X,
        MvPolynomial.monomial_mul_monomial, one_mul]

/-- A minor indexed by a greedy monomial matching has nonzero generic
determinant. `labels i j` is the coefficient variable on the edge from
source row `i` to target `j`, or `none` if the edge is absent. Targets are
indexed by their matched rows, so a permutation acts on the first matrix
index in the determinant formula. -/
theorem det_ne_zero_of_greedy_labels
    {R : Type*} [CommRing R] [Nontrivial R]
    (labels : ι → ι → Option κ) (diagonal : ι → κ)
    (hdiag : ∀ i, labels i i = some (diagonal i))
    (hfixed : ∀ i j, labels i j = some (diagonal i) → j = i)
    (hgreedy : ∀ i j a, labels i j = some a → diagonal i < a → i < j)
    (hmono : ∀ i j a, labels i j = some a → i < j → diagonal j ≤ diagonal i) :
    Matrix.det (fun j i => (labels i j).elim 0 MvPolynomial.X :
      Matrix ι ι (MvPolynomial κ R)) ≠ 0 := by
  classical
  let M : Matrix ι ι (MvPolynomial κ R) := fun j i => (labels i j).elim 0 MvPolynomial.X
  let e : κ →₀ ℕ := ∑ i, Finsupp.single (diagonal i) 1
  have hother (σ : Equiv.Perm ι) (hσ : σ ≠ 1) :
      (Equiv.Perm.sign σ • ∏ i, M (σ i) i).coeff e = 0 := by
    by_cases he : ∀ i, ∃ a, labels i (σ i) = some a
    · choose alternative ha using he
      have hp : (∏ i, M (σ i) i) = MvPolynomial.monomial
          (∑ i, Finsupp.single (alternative i) 1) (1 : R) := by
        simpa [M, ha] using (prod_X_eq_monomial (R := R) Finset.univ alternative)
      have hne : (∑ i, Finsupp.single (alternative i) 1) ≠ e := by
        intro h
        apply hσ
        apply greedyPermutation_eq_one diagonal alternative σ
        · intro a
          have hc := congrArg (fun x : κ →₀ ℕ => x a) h.symm
          simpa [e, Finsupp.single_apply, Finset.sum_ite] using hc
        · intro i
          constructor
          · intro hsi
            have hh := ha i
            rw [hsi, hdiag i] at hh
            exact (Option.some.inj hh).symm
          · intro hsi
            exact hfixed i (σ i) ((ha i).trans (congrArg some hsi))
        · intro i
          exact hgreedy i (σ i) (alternative i) (ha i)
        · intro i
          exact hmono i (σ i) (alternative i) (ha i)
      rw [hp]
      simp only [MvPolynomial.coeff_smul, MvPolynomial.coeff_monomial, ite_eq_right hne, smul_zero]
    · push Not at he
      obtain ⟨i, hi⟩ := he
      have hz : labels i (σ i) = none := by
        cases h : labels i (σ i) with
        | none => rfl
        | some a => exact (hi a h).elim
      have hp : (∏ j, M (σ j) j) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) (by simp [M, hz])
      simp [hp]
  have hdiagProd : (∏ i, M i i) = MvPolynomial.monomial e (1 : R) := by
    simpa [M, hdiag, e] using (prod_X_eq_monomial (R := R) Finset.univ diagonal)
  have hcoeff : M.det.coeff e = 1 := by
    rw [Matrix.det_apply, MvPolynomial.coeff_sum, Finset.sum_eq_single (1 : Equiv.Perm ι)]
    · simp [hdiagProd]
    · intro σ _ hσ
      exact hother σ hσ
    · simp
  change M.det ≠ 0
  intro hz
  exact one_ne_zero (by simpa [hz] using hcoeff.symm : (1 : R) = 0)

open scoped Classical in
private theorem genericMultiple_coeff {V R : Type*} [CommRing R]
    (order : MonomialOrder V) (terms : Finset (V →₀ ℕ)) (source target : V →₀ ℕ) :
    (MvPolynomial.monomial source (1 : MvPolynomial order.syn R) *
      ∑ e ∈ terms, MvPolynomial.monomial e (MvPolynomial.X (order.toSyn e))).coeff target =
      if source ≤ target ∧ target - source ∈ terms then
        MvPolynomial.X (order.toSyn (target - source)) else 0 := by
  classical
  rw [Finset.mul_sum, MvPolynomial.coeff_sum]
  simp only [MvPolynomial.monomial_mul_monomial, one_mul, MvPolynomial.coeff_monomial]
  by_cases h : source ≤ target
  · have hiff (e : V →₀ ℕ) : source + e = target ↔ e = target - source := by
      rw [← add_tsub_cancel_of_le h, add_right_inj]
      simp
    simp_rw [hiff]
    by_cases hm : target - source ∈ terms
    · rw [ite_eq_left ⟨h, hm⟩, Finset.sum_eq_single_of_mem _ hm]
      · simp
      · intro e _ he
        exact ite_eq_right he
    · rw [ite_eq_right (fun hs => hm hs.2)]
      apply Finset.sum_eq_zero
      intro e he
      have hne : e ≠ target - source := by
        intro heq
        exact hm (heq ▸ he)
      simp [hne]
  · rw [ite_eq_right (fun hs => h hs.1)]
    apply Finset.sum_eq_zero
    intro e _
    have hne : source + e ≠ target := by
      intro heq
      apply h
      rw [← heq]
      exact le_self_add
    simp [hne]

/-- In a Macaulay block for multiplication by a generic form, a greedy
matching satisfying the label monotonicity condition gives a nonsingular
square submatrix. For a homogeneous form, `terms` is its set of possible
exponents, all of the same total degree. -/
theorem macaulayMinor_det_ne_zero_of_greedy
    {V R : Type*} [CommRing R] [Nontrivial R]
    (order : MonomialOrder V) (terms : Finset (V →₀ ℕ))
    (source target : ι → V →₀ ℕ) (htarget : Function.Injective target)
    (hdiag : ∀ i, source i ≤ target i ∧ target i - source i ∈ terms)
    (hgreedy : ∀ i j, source i ≤ target j → target j - source i ∈ terms →
      order.toSyn (target i - source i) < order.toSyn (target j - source i) → i < j)
    (hmono : ∀ i j, source i ≤ target j → target j - source i ∈ terms → i < j →
      order.toSyn (target j - source j) ≤ order.toSyn (target i - source i)) :
    Matrix.det (fun j i =>
      (MvPolynomial.monomial (source i) (1 : MvPolynomial order.syn R) *
        ∑ e ∈ terms, MvPolynomial.monomial e (MvPolynomial.X (order.toSyn e))).coeff (target j) :
      Matrix ι ι (MvPolynomial order.syn R)) ≠ 0 := by
  classical
  let labels (i j : ι) : Option order.syn :=
    if source i ≤ target j ∧ target j - source i ∈ terms then
      some (order.toSyn (target j - source i)) else none
  let diagonal (i : ι) := order.toSyn (target i - source i)
  have hlabel {i j : ι} {a : order.syn} (ha : labels i j = some a) :
      (source i ≤ target j ∧ target j - source i ∈ terms) ∧
        order.toSyn (target j - source i) = a := by
    by_cases h : source i ≤ target j ∧ target j - source i ∈ terms
    · exact ⟨h, by simpa [labels, h] using ha⟩
    · simp [labels, h] at ha
  suffices h : Matrix.det (fun j i => (labels i j).elim 0 MvPolynomial.X :
      Matrix ι ι (MvPolynomial order.syn R)) ≠ 0 by
    convert h using 2
    apply congrArg Matrix.det
    funext j i
    rw [genericMultiple_coeff]
    by_cases h : source i ≤ target j ∧ target j - source i ∈ terms <;> simp [labels, h]
  apply det_ne_zero_of_greedy_labels labels diagonal
  · intro i
    simp [labels, diagonal, hdiag i]
  · intro i j h
    obtain ⟨hj, he⟩ := hlabel h
    have hd := order.toSyn.injective he
    apply htarget
    rw [← add_tsub_cancel_of_le (hdiag i).1, ← add_tsub_cancel_of_le hj.1, hd]
  · intro i j a h hlt
    obtain ⟨hj, he⟩ := hlabel h
    exact hgreedy i j hj.1 hj.2 (he ▸ hlt)
  · intro i j a h hij
    have hj := (hlabel h).1
    exact hmono i j hj.1 hj.2 hij

/-- In the pure-power specialization, an overlap between the old initial
ideal and a shifted standard monomial forces complete coverage of the target
degree. The ordering property required of a minimal generator is the
first-coordinate implication of being almost reverse lexicographic. -/
theorem monomialShift_covers_after_overlap {V : Type*}
    (I : Set (V →₀ ℕ)) (x : V) (d : ℕ) (b : V →₀ ℕ)
    (hup : ∀ {u v}, u ≤ v → u ∈ I → v ∈ I)
    (hlex : ∀ {u v : V →₀ ℕ}, u ∈ I →
      (∀ w ≤ u, w.degree < u.degree → w ∉ I) →
      v.degree = u.degree → v x < u x → v ∈ I)
    (hstandard : b ∉ I) (hoverlap : b + Finsupp.single x d ∈ I)
    (v : V →₀ ℕ) (hv : v.degree = b.degree + d) :
    v ∈ I ∨ Finsupp.single x d ≤ v := by
  classical
  by_cases hpower : Finsupp.single x d ≤ v
  · exact Or.inr hpower
  left
  have hvx : v x < d := lt_of_not_ge (fun h => hpower (Finsupp.single_le_iff.mpr h))
  let hasDivisor (n : ℕ) : Prop :=
    ∃ g : V →₀ ℕ, g ≤ b + Finsupp.single x d ∧ g ∈ I ∧ g.degree = n
  have hex : ∃ n, hasDivisor n :=
    ⟨_, _, le_rfl, hoverlap, rfl⟩
  obtain ⟨g, hgle, hgI, hgdeg⟩ := Nat.find_spec hex
  have hminimal (w : V →₀ ℕ) (hwg : w ≤ g) (hwdeg : w.degree < g.degree) : w ∉ I := by
    intro hwI
    have hn := Nat.find_min' hex (show hasDivisor w.degree from
      ⟨w, hwg.trans hgle, hwI, rfl⟩)
    omega
  have hgx : 0 < g x := by
    by_contra! h
    apply hstandard
    apply hup _ hgI
    intro y
    by_cases hy : y = x
    · subst y
      omega
    · simpa [Finsupp.single_eq_of_ne hy] using hgle y
  have hdegreeErase (u : V →₀ ℕ) : (u.erase x).degree + u x = u.degree := by
    simpa only [map_add, Finsupp.degree_single] using
      congrArg Finsupp.degree (Finsupp.erase_add_single x u)
  have hgOutside : (g.erase x).degree ≤ b.degree := by
    apply Finsupp.degree_mono
    intro y
    by_cases hy : y = x
    · simp [hy]
    · simpa [Finsupp.erase_ne hy, Finsupp.single_eq_of_ne hy] using hgle y
  have hgtot : g.degree ≤ b.degree + d := by
    simpa only [map_add, Finsupp.degree_single] using Finsupp.degree_mono hgle
  let cap := v.erase x + Finsupp.single x (min (v x) (g x - 1))
  have hcaple : cap ≤ v := by
    calc
      cap ≤ v.erase x + Finsupp.single x (v x) := by
        apply add_le_add_right
        intro y
        by_cases hy : y = x <;> simp [hy, Finsupp.single_eq_of_ne]
      _ = v := Finsupp.erase_add_single x v
  have hgcap : g.degree ≤ cap.degree := by
    simp only [cap, map_add, Finsupp.degree_single]
    have hgErase := hdegreeErase g
    have hvErase := hdegreeErase v
    omega
  obtain ⟨w, hwcap, hwdeg⟩ := Finsupp.exists_le_degree_eq cap g.degree hgcap
  have hwx : w x < g x := by
    have h := hwcap x
    simp [cap] at h
    omega
  exact hup (hwcap.trans hcaple) (hlex hgI hminimal hwdeg hwx)

end FrobergFour.Mixed.Ternary

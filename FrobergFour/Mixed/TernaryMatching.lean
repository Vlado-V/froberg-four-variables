module

public import FrobergFour.Mixed.Ternary
public import FrobergFour.Mixed.TernarySlices
public import Mathlib.Data.Prod.Lex

/-! Finite ternary monomial frames in degree reverse lexicographic order. -/

@[expose] public section

noncomputable section

open scoped BigOperators

namespace FrobergFour.Mixed.Ternary

/-- The two ordered coordinates are `k - i` and `v`, where `i` and `v` are
the first and third exponents of a degree-`k` monomial. -/
abbrev MonomialCell (k : ℕ) := {p : Fin (k + 1) ×ₗ Fin (k + 1) // (ofLex p).2 ≤ (ofLex p).1}

def MonomialCell.column {k : ℕ} (p : MonomialCell k) : ℕ := k - (ofLex p.val).1.val

def MonomialCell.third {k : ℕ} (p : MonomialCell k) : ℕ := (ofLex p.val).2.val

theorem MonomialCell.valid {k : ℕ} (p : MonomialCell k) : p.column + p.third ≤ k := by
  have h := Fin.le_def.mp p.property
  have ht := (ofLex p.val).1.isLt
  unfold MonomialCell.column MonomialCell.third
  omega

def MonomialCell.ofCoords {k : ℕ} (i v : ℕ) (h : i + v ≤ k) : MonomialCell k :=
  ⟨toLex (⟨k - i, by omega⟩, ⟨v, by omega⟩), Fin.le_def.mpr (by change v ≤ k - i; omega)⟩

@[simp] theorem MonomialCell.ofCoords_column {k i v : ℕ} (h : i + v ≤ k) :
    (ofCoords i v h).column = i := by
  change k - (k - i) = i
  omega

@[simp] theorem MonomialCell.ofCoords_third {k i v : ℕ} (h : i + v ≤ k) :
    (ofCoords i v h).third = v := rfl

theorem MonomialCell.ext {k : ℕ} {p q : MonomialCell k}
    (hi : p.column = q.column) (hv : p.third = q.third) : p = q := by
  have hp := (ofLex p.val).1.isLt
  have hq := (ofLex q.val).1.isLt
  apply Subtype.ext
  apply ofLex.injective
  apply Prod.ext <;> apply Fin.ext
  · unfold column at hi
    omega
  · exact hv

theorem MonomialCell.lt_iff {k : ℕ} {p q : MonomialCell k} :
    p < q ↔ q.column < p.column ∨ p.column = q.column ∧ p.third < q.third := by
  change p.val < q.val ↔ _
  rw [Prod.Lex.lt_iff]
  simp only [column, third, Fin.lt_def]
  have hp := (ofLex p.val).1.isLt
  have hq := (ofLex q.val).1.isLt
  omega

theorem MonomialCell.le_iff {k : ℕ} {p q : MonomialCell k} :
    p ≤ q ↔ q.column < p.column ∨ p.column = q.column ∧ p.third ≤ q.third := by
  change p.val ≤ q.val ↔ _
  rw [Prod.Lex.le_iff]
  simp only [column, third, Fin.lt_def, Fin.le_def]
  have hp := (ofLex p.val).1.isLt
  have hq := (ofLex q.val).1.isLt
  omega

def MonomialCell.exponent {k : ℕ} (p : MonomialCell k) : Fin 3 →₀ ℕ :=
  sliceMonomial k p.column p.third

@[simp] theorem MonomialCell.exponent_first {k : ℕ} (p : MonomialCell k) :
    p.exponent 0 = p.column := by simp [exponent, sliceMonomial]

@[simp] theorem MonomialCell.exponent_second {k : ℕ} (p : MonomialCell k) :
    p.exponent 1 = k - p.column - p.third := by simp [exponent, sliceMonomial]

@[simp] theorem MonomialCell.exponent_third {k : ℕ} (p : MonomialCell k) :
    p.exponent 2 = p.third := by simp [exponent, sliceMonomial]

theorem MonomialCell.exponent_degree {k : ℕ} (p : MonomialCell k) :
    p.exponent.degree = k := sliceMonomial_degree p.valid

theorem MonomialCell.exponent_injective {k : ℕ} :
    Function.Injective (MonomialCell.exponent (k := k)) := by
  intro p q h
  apply MonomialCell.ext
  · simpa using congrArg (fun e : Fin 3 →₀ ℕ => e 0) h
  · simpa using congrArg (fun e : Fin 3 →₀ ℕ => e 2) h

theorem coords_add_iff {k a : ℕ} (source : MonomialCell k) (label : MonomialCell a)
    (target : MonomialCell (k + a)) : source.exponent + label.exponent = target.exponent ↔
      source.column + label.column = target.column ∧ source.third + label.third = target.third := by
  constructor
  · intro h
    exact ⟨by simpa using congrArg (fun e : Fin 3 →₀ ℕ => e 0) h,
      by simpa using congrArg (fun e : Fin 3 →₀ ℕ => e 2) h⟩
  · rintro ⟨hcol, hthird⟩
    have hs := source.valid
    have hl := label.valid
    have ht := target.valid
    ext j
    have hj : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    rcases hj with rfl | rfl | rfl <;> simp <;> omega

/-- A coefficient variable of the universal degree-`a` form labels an edge
when multiplication by its monomial sends the source to the target. -/
def coefficientLabel {k a : ℕ} (source : MonomialCell k) (target : MonomialCell (k + a)) :
    Option (MonomialCell a) :=
  if h : ∃ p : MonomialCell a, source.exponent + p.exponent = target.exponent then
    some (Classical.choose h) else none

theorem coefficientLabel_eq_some {k a : ℕ} {s : MonomialCell k} {t : MonomialCell (k + a)}
    {l : MonomialCell a} : coefficientLabel s t = some l ↔ s.exponent + l.exponent = t.exponent := by
  classical
  unfold coefficientLabel
  split
  · rename_i h
    have hp := Classical.choose_spec h
    constructor
    · intro heq
      rw [Option.some.inj heq] at hp
      exact hp
    · intro hl
      exact congrArg some (MonomialCell.exponent_injective (add_left_cancel (hp.trans hl.symm)))
  · aesop

def genericTernaryPolynomial (a : ℕ) (R : Type*) [CommRing R] :
    MvPolynomial (Fin 3) (MvPolynomial (MonomialCell a) R) :=
  ∑ p : MonomialCell a, MvPolynomial.monomial p.exponent (MvPolynomial.X p)

theorem genericTernaryPolynomial_coeff {k a : ℕ} (R : Type*) [CommRing R]
    (s : MonomialCell k) (t : MonomialCell (k + a)) :
    (MvPolynomial.monomial s.exponent 1 * genericTernaryPolynomial a R).coeff t.exponent =
      (coefficientLabel s t).elim 0 MvPolynomial.X := by
  classical
  unfold genericTernaryPolynomial
  rw [Finset.mul_sum, MvPolynomial.coeff_sum]
  simp only [MvPolynomial.monomial_mul_monomial, one_mul, MvPolynomial.coeff_monomial]
  cases hlabel : coefficientLabel s t with
  | none =>
    apply Finset.sum_eq_zero
    intro p _
    have hne : s.exponent + p.exponent ≠ t.exponent := by
      intro he
      have h := coefficientLabel_eq_some.mpr he
      rw [hlabel] at h
      contradiction
    simp [hne]
  | some l =>
    rw [Finset.sum_eq_single l]
    · simp [coefficientLabel_eq_some.mp hlabel]
    · intro p _ hp
      have hne : s.exponent + p.exponent ≠ t.exponent := by
        intro he
        exact hp (Option.some.inj ((coefficientLabel_eq_some.mpr he).symm.trans hlabel))
      simp [hne]
    · simp

/-- For any finite set of standard source monomials whose pure-power shifts
are initially available, the greedy target assignment produces a square
nonzero minor of multiplication by the generic form. -/
theorem exists_greedyMacaulayMinor_exact {ι R : Type*} [Fintype ι] [LinearOrder ι]
    [CommRing R] [Nontrivial R] {k a m : ℕ} {c : ℕ → ℕ}
    (hc : SliceProfile (k + a) m c) (hm : m ≤ a)
    (source : ι → MonomialCell k) (hsource : StrictMono source)
    (hpure : ∀ r, (source r).third < c ((source r).column + a)) :
    ∃ target : ι → MonomialCell (k + a), Function.Injective target ∧
      (∀ r, (target r).third < c (target r).column) ∧
      Matrix.det (fun q r => (MvPolynomial.monomial (source r).exponent 1 *
        genericTernaryPolynomial a R).coeff (target q).exponent :
        Matrix ι ι (MvPolynomial (MonomialCell a) R)) ≠ 0 ∧
      ((∀ (i v : ℕ) (h : i + v ≤ k), (∃ j : Fin (a + 1), v < c (i + j.val)) →
        ∃ r, source r = MonomialCell.ofCoords i v h) →
        ∀ t : MonomialCell (k + a), t ∈ Set.range target ↔
          t.third < c t.column ∧ sliceUpdates (k + a) a c (k + 1) t.column ≤ t.third) := by
  classical
  let i (r : ι) := (source r).column
  let v (r : ι) := (source r).third
  let b (r : ι) := sliceWidth (k + a) (i r + a)
  let heights (r : ι) := sliceUpdates (k + a) a c (i r)
  let profile (r : ι) (j : Fin (a + 1)) := heights r (i r + j.val)
  have hsourceDeg (r : ι) : i r + v r ≤ k := (source r).valid
  have hrow (r : ι) : v r < b r := by
    have h := hsourceDeg r
    unfold b sliceWidth
    omega
  have hprofile (r : ι) : SliceProfile (k + a) m (heights r) :=
    hc.updates hm _ (by have h := hsourceDeg r; omega)
  have hExists (r : ι) : ∃ j, assignedColumn (profile r) j (v r) :=
    (existsUnique_assignedColumn_of_purePower (k + a) a (i r) (v r) c (hpure r)).exists
  choose j hj using hExists
  let d (r : ι) := thirdExponentShift (b r) (profile r (j r))
  have hcap (r : ι) : profile r (j r) ≤ b r + (a - (j r).val) := by
    have h : profile r (j r) ≤ sliceWidth (k + a) (i r + (j r).val) :=
      (hprofile r).bounded _
    have hle := (j r).isLt
    have hs := hsourceDeg r
    unfold b sliceWidth at *
    omega
  have hstep (r : ι) := assignedTarget_is_greedy (hrow r) (hj r) (hcap r)
  have hLabelDeg (r : ι) : (j r).val + d r ≤ a := by
    have hr : v r + d r ≤ v r + (a - (j r).val) := (hstep r).1.2.1
    have hj' := (j r).isLt
    omega
  have hTargetDeg (r : ι) : i r + (j r).val + (v r + d r) ≤ k + a := by
    have h1 := hsourceDeg r
    have h2 := hLabelDeg r
    omega
  let target (r : ι) := MonomialCell.ofCoords _ _ (hTargetDeg r)
  let label (r : ι) := MonomialCell.ofCoords _ _ (hLabelDeg r)
  have htcol (r : ι) : (target r).column = i r + (j r).val := by simp [target]
  have htval (r : ι) : (target r).third = v r + d r := by simp [target]
  have hlcol (r : ι) : (label r).column = (j r).val := by simp [label]
  have hlval (r : ι) : (label r).third = d r := by simp [label]
  have hdiagonal (r : ι) : coefficientLabel (source r) (target r) = some (label r) := by
    apply coefficientLabel_eq_some.mpr
    exact (coords_add_iff _ _ _).mpr ⟨by rw [htcol, hlcol], by rw [htval, hlval]⟩
  have hfree (r : ι) : (target r).third < heights r (target r).column := by
    rw [htcol, htval]
    have hj' := (hj r).2
    change v r < profile r (j r) at hj'
    change v r + d r < profile r (j r)
    have hb := hrow r
    unfold d thirdExponentShift
    omega
  have hremoved (r : ι) :
      sliceUpdates (k + a) a c (i r + 1) (target r).column ≤ (target r).third := by
    rw [htcol, htval]
    change sliceUpdate (k + a) a (i r) (heights r) (i r + (j r).val) ≤ v r + d r
    rw [sliceUpdate_eq_remainingHeight]
    by_contra! hlt
    change v r + d r < remainingHeight (b r) (profile r) (j r) 0 at hlt
    have hbad := (available_iff_lt_remainingHeight (b r) (profile r) (j r) 0 _).mpr hlt
    exact hbad.2 ⟨v r, Nat.zero_le _, hrow r, hj r, rfl⟩
  have htne (r q : ι) (h : i r < i q) : target r ≠ target q := by
    intro heq
    have hle := hremoved r
    rw [heq] at hle
    have hu := sliceUpdates_antitone (k + a) a c (target q).column (show i r + 1 ≤ i q by omega)
    exact (not_lt_of_ge (hu.trans hle)) (hfree q)
  have htinj : Function.Injective target := by
    intro r q heq
    rcases lt_trichotomy (i r) (i q) with hlt | hieq | hlt
    · exact (htne r q hlt heq).elim
    · have hcol := congrArg MonomialCell.column heq
      rw [htcol, htcol] at hcol
      have hjEq : j r = j q := by apply Fin.ext; omega
      have hdEq : d r = d q := by simp [d, b, profile, heights, hieq, hjEq]
      have hz := congrArg MonomialCell.third heq
      rw [htval, htval] at hz
      apply hsource.injective
      exact MonomialCell.ext hieq (show v r = v q by omega)
    · exact (htne q r hlt heq.symm).elim
  have havailable (r q : ι) (hqr : q ≤ r) (l : Fin (a + 1))
      (hcol : (target q).column = i r + l.val) :
      (target q).third < remainingHeight (b r) (profile r) l (v r + 1) := by
    have hOrder : source q ≤ source r := hsource.monotone hqr
    rcases MonomialCell.le_iff.mp hOrder with hlt | ⟨heq, hz⟩
    · change i r < i q at hlt
      have hle := sliceUpdates_antitone (k + a) a c (target q).column (show i r + 1 ≤ i q by omega)
      have hltFree := (hfree q).trans_le hle
      rw [hcol] at hltFree
      change (target q).third < sliceUpdate (k + a) a (i r) (heights r) (i r + l.val) at hltFree
      rw [sliceUpdate_eq_remainingHeight] at hltFree
      change (target q).third < remainingHeight (b r) (profile r) l 0 at hltFree
      unfold remainingHeight at *
      omega
    · change i q = i r at heq
      change v q ≤ v r at hz
      have hcol' := htcol q
      have hlEq : l = j q := by apply Fin.ext; omega
      have hbEq : b q = b r := by simp [b, heq]
      have hcEq : profile q (j q) = profile r l := by simp [profile, heights, heq, hlEq]
      have hqrow := hrow q
      have hqfit := (hj q).2
      change v q < profile q (j q) at hqfit
      rw [htval]
      unfold d thirdExponentShift remainingHeight
      rw [hbEq] at hqrow
      rw [hcEq] at hqfit
      rw [hbEq, hcEq]
      omega
  have hgreedy (r q : ι) (p : MonomialCell a)
      (hp : coefficientLabel (source r) (target q) = some p) (hlarge : label r < p) : r < q := by
    by_contra! hqr
    obtain ⟨hcol, hz⟩ := (coords_add_iff _ _ _).mp (coefficientLabel_eq_some.mp hp)
    change i r + p.column = (target q).column at hcol
    change v r + p.third = (target q).third at hz
    let l : Fin (a + 1) := ⟨p.column, by have h := p.valid; omega⟩
    have havail := havailable r q hqr l hcol.symm
    rcases MonomialCell.lt_iff.mp hlarge with hlt | ⟨heq, hmore⟩
    · rw [hlcol] at hlt
      have hjlt : l < j r := hlt
      exact (not_lt_of_ge ((hstep r).2.1 l hjlt _ (by omega))) havail
    · rw [hlcol] at heq
      rw [hlval] at hmore
      have hlEq : l = j r := Fin.ext heq.symm
      rw [hlEq] at havail
      have hMax : (target q).third ≤ v r + d r := (hstep r).2.2 _ havail
      omega
  have hmono (r q : ι) (p : MonomialCell a)
      (hp : coefficientLabel (source r) (target q) = some p) (hrq : r < q) : label q ≤ label r := by
    have hsrc := MonomialCell.lt_iff.mp (hsource hrq)
    change i q < i r ∨ i r = i q ∧ v r < v q at hsrc
    have hi : i q ≤ i r := by rcases hsrc with hlt | ⟨heq, _⟩ <;> omega
    have hs := hsourceDeg r
    have hV := ((coords_add_iff _ _ _).mp (coefficientLabel_eq_some.mp hp)).2
    rw [htval] at hV
    change v r + p.third = v q + d q at hV
    have hV' : v r ≤ v q + d q := by omega
    obtain ⟨hJ, hD⟩ := hc.assignedMultiplier_mono hm hi (by omega) (hrow q) (hrow r) (hj q) (hj r) hV'
    apply MonomialCell.le_iff.mpr
    rw [hlcol, hlcol, hlval, hlval]
    by_cases hEq : j r = j q
    · exact Or.inr ⟨congrArg Fin.val hEq.symm, hD hEq⟩
    · exact Or.inl (Fin.lt_def.mp (lt_of_le_of_ne hJ hEq))
  have hinitial (r : ι) : (target r).third < c (target r).column :=
    (hfree r).trans_le (sliceUpdates_antitone (k + a) a c (target r).column (Nat.zero_le _))
  refine ⟨target, htinj, hinitial, ?_, ?_⟩
  · simp only [genericTernaryPolynomial_coeff]
    apply det_ne_zero_of_greedy_labels (fun r q => coefficientLabel (source r) (target q)) label hdiagonal
    · intro r q hq
      apply htinj
      exact MonomialCell.exponent_injective
        ((coefficientLabel_eq_some.mp hq).symm.trans (coefficientLabel_eq_some.mp (hdiagonal r)))
    · exact hgreedy
    · exact hmono
  · intro hcomplete t
    constructor
    · rintro ⟨r, rfl⟩
      refine ⟨hinitial r, ?_⟩
      have hs := hsourceDeg r
      exact (sliceUpdates_antitone (k + a) a c (target r).column (show i r + 1 ≤ k + 1 by omega)).trans (hremoved r)
    · rintro ⟨hstart, hfinish⟩
      let counts (n : ℕ) := sliceUpdates (k + a) a c n t.column
      have hfirst (n : ℕ) (h : counts n ≤ t.third) :
          ∃ x < n, t.third < counts x ∧ counts (x + 1) ≤ t.third := by
        induction n with
        | zero =>
          change c t.column ≤ t.third at h
          omega
        | succ n ih =>
          by_cases hn : counts n ≤ t.third
          · obtain ⟨x, hxn, hbefore, hafter⟩ := ih hn
            exact ⟨x, by omega, hbefore, hafter⟩
          · exact ⟨n, by omega, by omega, h⟩
      obtain ⟨x, hxk, hbefore, hafter⟩ := hfirst (k + 1) hfinish
      have hxcol : x ≤ t.column ∧ t.column ≤ x + a := by
        by_contra hn
        have heq : counts (x + 1) = counts x := by
          change sliceUpdate (k + a) a x (sliceUpdates (k + a) a c x) t.column = _
          simp [sliceUpdate, hn, counts]
        omega
      let l : Fin (a + 1) := ⟨t.column - x, by omega⟩
      have hl : x + l.val = t.column := by dsimp [l]; omega
      let cp (p : Fin (a + 1)) := sliceUpdates (k + a) a c x (x + p.val)
      let q := sliceWidth (k + a) (x + a)
      have hbefore' : t.third < cp l := by simpa [cp, hl, counts] using hbefore
      have hafter' : remainingHeight q cp l 0 ≤ t.third := by
        change sliceUpdate (k + a) a x (sliceUpdates (k + a) a c x) t.column ≤ t.third at hafter
        rw [← hl, sliceUpdate_eq_remainingHeight] at hafter
        exact hafter
      have hHit : ∃ w, 0 ≤ w ∧ w < q ∧ assignedColumn cp l w ∧
          t.third = w + thirdExponentShift q (cp l) := by
        by_contra hmiss
        have havail := (available_iff_lt_remainingHeight q cp l 0 t.third).mp ⟨hbefore', hmiss⟩
        omega
      obtain ⟨w, _, hwq, hassign, ht⟩ := hHit
      have hdegree : x + w ≤ k := by unfold q sliceWidth at hwq; omega
      have havail : w < c (x + l.val) :=
        hassign.2.trans_le (sliceUpdates_antitone (k + a) a c (x + l.val) (Nat.zero_le x))
      obtain ⟨r, hr⟩ := hcomplete x w hdegree ⟨l, havail⟩
      have hir : i r = x := by simp [i, hr]
      have hvr : v r = w := by simp [v, hr]
      have heqProfile : profile r = cp := by funext p; simp [profile, heights, cp, hir]
      have hassign' := hj r
      rw [heqProfile, hvr] at hassign'
      have hjr : j r = l := (existsUnique_assignedColumn ⟨l, hassign.2⟩).unique hassign' hassign
      refine ⟨r, MonomialCell.ext ?_ ?_⟩
      · rw [htcol, hir, hjr, hl]
      · rw [htval, hvr]
        unfold d
        rw [heqProfile, hjr, ht]
        unfold b q
        rw [hir]

/-- The nonzero minor, without the extra characterization of its targets. -/
theorem exists_greedyMacaulayMinor {ι R : Type*} [Fintype ι] [LinearOrder ι]
    [CommRing R] [Nontrivial R] {k a m : ℕ} {c : ℕ → ℕ}
    (hc : SliceProfile (k + a) m c) (hm : m ≤ a)
    (source : ι → MonomialCell k) (hsource : StrictMono source)
    (hpure : ∀ r, (source r).third < c ((source r).column + a)) :
    ∃ target : ι → MonomialCell (k + a), Function.Injective target ∧
      (∀ r, (target r).third < c (target r).column) ∧
      Matrix.det (fun q r => (MvPolynomial.monomial (source r).exponent 1 *
        genericTernaryPolynomial a R).coeff (target q).exponent :
        Matrix ι ι (MvPolynomial (MonomialCell a) R)) ≠ 0 := by
  obtain ⟨target, hinj, htarget, hdet, _⟩ :=
    exists_greedyMacaulayMinor_exact (R := R) hc hm source hsource hpure
  exact ⟨target, hinj, htarget, hdet⟩

end FrobergFour.Mixed.Ternary

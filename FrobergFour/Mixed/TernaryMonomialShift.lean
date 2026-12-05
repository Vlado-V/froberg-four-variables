module

public import FrobergFour.Mixed.TernaryIdealLeading
public import FrobergFour.Mixed.TernaryProfiles

/-! The pure-power specialization and the leading exponent of a principal ideal. -/

@[expose] public section

noncomputable section

namespace FrobergFour.Mixed.Ternary

open FrobergFourMixed MvPolynomial

variable {K : Type*} [Field K]

theorem homogeneousLeadingExponents_mono {I J : Ideal (Poly K 3)} (hIJ : I ≤ J) :
    homogeneousLeadingExponents I ⊆ homogeneousLeadingExponents J := by
  rintro e ⟨f, hf, hf0, hfH, hlead⟩
  exact ⟨f, hIJ hf, hf0, hfH, hlead⟩

theorem idealCoefficientSpace_mono {I J : Ideal (Poly K 3)} (hIJ : I ≤ J) (k : ℕ) :
    idealCoefficientSpace I k ≤ idealCoefficientSpace J k := by
  intro f hf
  exact mem_idealCoefficientSpace_iff.mpr (hIJ (mem_idealCoefficientSpace_iff.mp hf))

/-- A pure power used as the newly adjoined homogeneous generator. -/
def ternaryPurePower (K : Type*) [Field K] (x : Fin 3) (d : ℕ) : Forms K 3 d :=
  ⟨monomial (Finsupp.single x d) 1, isHomogeneous_monomial 1 (Finsupp.degree_single _ _)⟩

theorem purePower_leadingExponent (K : Type*) [Field K] (x : Fin 3) (d : ℕ) :
    ternaryRevLex.degree (ternaryPurePower K x d).val = Finsupp.single x d := by
  classical
  change ternaryRevLex.degree (monomial (Finsupp.single x d) (1 : K)) = _
  rw [ternaryRevLex.degree_monomial, ite_eq_right one_ne_zero]

/-- Old leading monomials and every multiple of the newly adjoined monomial
are witnessed by elements of the actual adjoined ideal. -/
theorem mem_homogeneousLeadingExponents_adjoin_monomial (I : Ideal (Poly K 3))
    {u v : Fin 3 →₀ ℕ} (hv : v ∈ homogeneousLeadingExponents I ∨ u ≤ v) :
    v ∈ homogeneousLeadingExponents (I ⊔ Ideal.span {monomial u (1 : K)}) := by
  classical
  rcases hv with h | h
  · exact homogeneousLeadingExponents_mono le_sup_left h
  · apply homogeneousLeadingExponents_isUpperSet _ h
    have hle : Ideal.span {monomial u (1 : K)} ≤ I ⊔ Ideal.span {monomial u (1 : K)} :=
      le_sup_right
    refine ⟨monomial u 1, hle (Ideal.subset_span (Set.mem_singleton _)),
      fun h0 => one_ne_zero (monomial_eq_zero.mp h0), isHomogeneous_monomial 1 rfl, ?_⟩
    rw [ternaryRevLex.degree_monomial, ite_eq_right one_ne_zero]

/-- Any set of these witnessed leading cells gives a lower bound on each upper
tail of the projected rank after adjoining the pure power. -/
theorem purePower_adjoin_projected_rank_ge (I : Ideal (Poly K 3)) (x : Fin 3) (a k : ℕ)
    (candidate tail : Finset (MonomialCell k)) (htail : IsUpperSet (tail : Set (MonomialCell k)))
    (hcover : ∀ p ∈ candidate, p.exponent ∈ homogeneousLeadingExponents I ∨
      Finsupp.single x a ≤ p.exponent) :
    (candidate ∩ tail).card ≤ Module.finrank K
      ((idealCoefficientSpace (I ⊔ Ideal.span {(ternaryPurePower K x a).val}) k).map
        (coordinateProjection tail)) := by
  classical
  rw [finrank_projected_upper _ _ htail]
  refine Finset.card_le_card ?_
  intro p hp
  rcases Finset.mem_inter.mp hp with ⟨hc, ht⟩
  simp only [Finset.mem_inter]
  exact ⟨(mem_leadingCoordinates_ideal_iff p).mpr
    (mem_homogeneousLeadingExponents_adjoin_monomial I (hcover p hc)), ht⟩

/-- The slice exchange property implies the pointwise exchange condition on
minimal exponents required by the pure-power overlap argument. -/
theorem SliceRepresents.minimalExponent_exchange {I : Set (Fin 3 →₀ ℕ)}
    {c : ℕ → ℕ → ℕ} {m : ℕ} (hc : SliceRepresents I c)
    (hprofile : ∀ k, SliceProfile k m (c k))
    (hmatch : ∀ k j, 0 < c (k + 1) j → c (k + 1) (j + 1) = c k j)
    {u v : Fin 3 →₀ ℕ} (hu : u ∈ I)
    (hmin : ∀ w ≤ u, w.degree < u.degree → w ∉ I)
    (hdegree : v.degree = u.degree) (hfirst : v 0 < u 0) : v ∈ I := by
  classical
  cases he : u.degree with
  | zero =>
    let p := MonomialCell.ofExponent u he
    have hp : p.column = u 0 := by rw [← MonomialCell.exponent_first, MonomialCell.exponent_ofExponent]
    have hval := p.valid
    omega
  | succ k =>
    let p := MonomialCell.ofExponent u he
    let q := MonomialCell.ofExponent v (hdegree.trans he)
    have hp : p.exponent = u := MonomialCell.exponent_ofExponent u he
    have hq : q.exponent = v := MonomialCell.exponent_ofExponent v (hdegree.trans he)
    have hpI : p.exponent ∈ I := hp ▸ hu
    have hpOcc : p ∈ occupiedCells (k + 1) (c (k + 1)) :=
      mem_occupiedCells.mpr (not_lt.mp fun h => ((hc (k + 1) p).mpr h) hpI)
    have hcellMin (s : MonomialCell k) (hs : s.exponent ≤ p.exponent) :
        s.third < c k s.column := by
      apply (hc k s).mp
      apply hmin s.exponent (hp ▸ hs)
      rw [s.exponent_degree, he]
      exact Nat.lt_succ_self k
    have hcol : q.column < p.column := by
      rw [← MonomialCell.exponent_first, ← MonomialCell.exponent_first, hp, hq]
      exact hfirst
    have hqOcc := minimalCell_exchange (hprofile (k + 1)) (hmatch k) hpOcc hcellMin hcol
    rw [← hq]
    by_contra hn
    exact (not_lt_of_ge (mem_occupiedCells.mp hqOcc)) ((hc (k + 1) q).mp hn)

/-- In the overlap case, adjoining the pure power fills the whole target degree. -/
theorem hilbertFunction_adjoinPurePower_eq_zero_of_overlap (I : Ideal (Poly K 3))
    (x : Fin 3) (d : ℕ) (b : Fin 3 →₀ ℕ)
    (hlex : ∀ {u v : Fin 3 →₀ ℕ}, u ∈ homogeneousLeadingExponents I →
      (∀ w ≤ u, w.degree < u.degree → w ∉ homogeneousLeadingExponents I) →
      v.degree = u.degree → v x < u x → v ∈ homogeneousLeadingExponents I)
    (hstandard : b ∉ homogeneousLeadingExponents I)
    (hoverlap : b + Finsupp.single x d ∈ homogeneousLeadingExponents I) :
    hilbertFunction K 3 (I ⊔ Ideal.span {(ternaryPurePower K x d).val}) (b.degree + d) = 0 := by
  classical
  rw [hilbertFunction_eq_card_standardCells]
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro p hp
  apply Finset.mem_compl.mp hp
  apply (mem_leadingCoordinates_ideal_iff p).mpr
  apply mem_homogeneousLeadingExponents_adjoin_monomial I
  exact monomialShift_covers_after_overlap _ x d b
    (fun hpq hpI => homogeneousLeadingExponents_isUpperSet I hpq hpI)
    hlex hstandard hoverlap p.exponent p.exponent_degree

theorem MonomialCell.exponent_ofCoords_zero_third (d : ℕ) :
    (MonomialCell.ofCoords 0 d (show 0 + d ≤ d by simp)).exponent = Finsupp.single 2 d := by
  ext i
  have hi : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases hi with rfl | rfl | rfl <;> simp

/-- The third pure power is the largest cell in its homogeneous degree. -/
theorem ternaryRevLex_degree_eq_single_two {d : ℕ} (f : Forms K 3 d)
    (hf : f.val.coeff (Finsupp.single 2 d) ≠ 0) :
    ternaryRevLex.degree f.val = Finsupp.single 2 d := by
  let p := MonomialCell.ofCoords 0 d (show 0 + d ≤ d by simp)
  have hp : p.exponent = Finsupp.single 2 d := MonomialCell.exponent_ofCoords_zero_third d
  rw [← hp]
  apply ((coefficientLeading_iff f p).mp ⟨?_, ?_⟩).2
  · simpa [hp] using hf
  · intro q hq
    have hv := q.valid
    have h := MonomialCell.lt_iff.mp hq
    simp [p] at h
    omega

/-- With a nonzero third-power coefficient, the principal ideal has exactly
the leading exponents divisible by that power. -/
theorem homogeneousLeadingExponents_span_singleton_form {d : ℕ} (f : Forms K 3 d)
    (hf : f.val.coeff (Finsupp.single 2 d) ≠ 0) :
    homogeneousLeadingExponents (Ideal.span {f.val}) = {v | Finsupp.single 2 d ≤ v} := by
  have hlead := ternaryRevLex_degree_eq_single_two f hf
  have hf0 : f.val ≠ 0 := by intro h; simp [h] at hf
  ext e
  constructor
  · rintro ⟨g, hgI, hg0, _, hglead⟩
    obtain ⟨h, rfl⟩ := Ideal.mem_span_singleton.mp hgI
    have hh0 : h ≠ 0 := right_ne_zero_of_mul hg0
    change Finsupp.single 2 d ≤ e
    rw [← hglead, ternaryRevLex.degree_mul hf0 hh0, hlead]
    exact le_self_add
  · intro he
    apply homogeneousLeadingExponents_isUpperSet _ he
    refine ⟨f.val, Ideal.mem_span_singleton_self _, hf0, ?_, hlead⟩
    simpa only [Finsupp.degree_single] using (show f.val.IsHomogeneous d from f.property)

end FrobergFour.Mixed.Ternary

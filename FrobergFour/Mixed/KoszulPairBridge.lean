module

public import FrobergFour.Mixed.KoszulSpecialization

/-! The alternating tensor convention for pair boundaries agrees, up to
an overall sign, with the subset-indexed Koszul complex. -/

@[expose] public section

noncomputable section

open scoped BigOperators

namespace FrobergFourMixed

open MvPolynomial Module

variable {K : Type*} [Field K] {n r : ℕ} {d : Fin r → ℕ}

private theorem pair_match {a b i j : Fin r} (hab : a ≠ b) (hij : i ≠ j) :
    ({a, b} : Finset (Fin r)) = {i, j} ↔
      (a = i ∧ b = j) ∨ (a = j ∧ b = i) := by
  constructor
  · intro h
    have ha : a = i ∨ a = j := by
      have hm : a ∈ ({a, b} : Finset (Fin r)) := by simp
      simpa [h] using hm
    have hb : b = i ∨ b = j := by
      have hm : b ∈ ({a, b} : Finset (Fin r)) := by simp
      simpa [h] using hm
    rcases ha with hi | hj <;> rcases hb with hi' | hj'
    · exact (hab (hi.trans hi'.symm)).elim
    · exact Or.inl ⟨hi, hj'⟩
    · exact Or.inr ⟨hj, hi'⟩
    · exact (hab (hj.trans hj'.symm)).elim
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rfl
    · exact Finset.pair_comm _ _

def koszulPairIndex (p : KoszulPair r) : KoszulIndex r 2 :=
  ⟨{p.val.1, p.val.2}, Finset.mem_powersetCard.mpr
    ⟨Finset.subset_univ _, Finset.card_pair (ne_of_lt p.property)⟩⟩

def koszulPairEquiv (r : ℕ) : KoszulPair r ≃ KoszulIndex r 2 :=
  Equiv.ofBijective koszulPairIndex (by
    constructor
    · rintro ⟨⟨a,b⟩,hab⟩ ⟨⟨i,j⟩,hij⟩ h
      have hset : ({a, b} : Finset (Fin r)) = {i, j} := congrArg Subtype.val h
      rcases (pair_match (ne_of_lt hab) (ne_of_lt hij)).mp hset with hmatch | hmatch
      · exact Subtype.ext (Prod.ext hmatch.1 hmatch.2)
      · exact (not_lt_of_ge (hmatch.2 ▸ hmatch.1 ▸ hij.le) hab).elim
    · intro s
      obtain ⟨a, b, hab, hs⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp s.property).2
      rcases lt_or_gt_of_ne hab with hlt | hgt
      · exact ⟨⟨(a, b), hlt⟩, Subtype.ext hs.symm⟩
      · exact ⟨⟨(b, a), hgt⟩, Subtype.ext ((Finset.pair_comm b a).trans hs.symm)⟩)

@[simp]
theorem koszulPairEquiv_apply_val (p : KoszulPair r) :
    (koszulPairEquiv r p).val = {p.val.1, p.val.2} := rfl

def koszulStrandTwoEquiv (d : Fin r → ℕ) (t : ℕ) :
    KoszulStrand K n d 2 t ≃ₗ[K]
      ((p : KoszulPair r) → Multipliers K n (d p.val.1 + d p.val.2) t) :=
  (LinearEquiv.piCongrLeft' K (fun s : KoszulIndex r 2 =>
    ↥(Multipliers K n (∑ i ∈ s.val, d i) t)) (koszulPairEquiv r).symm).trans
    (LinearEquiv.piCongrRight fun p => LinearEquiv.ofEq _ _ (by
      change Multipliers K n (∑ i ∈ (koszulPairEquiv r p).val, d i) t = _
      rw [koszulPairEquiv_apply_val, Finset.sum_pair (ne_of_lt p.property)]))

private theorem koszulStrandTwoEquiv_symm_apply_val
    (a : (p : KoszulPair r) → Multipliers K n (d p.val.1 + d p.val.2) t)
    (s : KoszulIndex r 2) :
    (((koszulStrandTwoEquiv d t).symm a) s).val =
      (a ((koszulPairEquiv r).symm s)).val := by
  obtain ⟨p, rfl⟩ := (koszulPairEquiv r).surjective s
  rw [Equiv.symm_apply_apply, koszulStrandTwoEquiv, LinearEquiv.trans_symm,
    LinearEquiv.trans_apply, LinearEquiv.piCongrLeft'_symm_apply]
  erw [Equiv.piCongrLeft'_symm_apply_apply _ (koszulPairEquiv r).symm _ p]
  rw [LinearEquiv.piCongrRight_symm,
    LinearEquiv.piCongrRight_apply, LinearEquiv.ofEq_symm, LinearEquiv.coe_ofEq_apply]

private theorem strandValue_koszulStrandTwo_single (p : KoszulPair r)
    (x : Multipliers K n (d p.val.1 + d p.val.2) t) (s : Finset (Fin r)) :
    strandValue ((koszulStrandTwoEquiv d t).symm (Pi.single p x)) s =
      if s = {p.val.1, p.val.2} then x.val else 0 := by
  classical
  by_cases he : s = {p.val.1, p.val.2}
  · subst s
    rw [ite_eq_left rfl]
    change strandValue ((koszulStrandTwoEquiv d t).symm (Pi.single p x))
      (koszulPairEquiv r p).val = _
    rw [strandValue_eq, koszulStrandTwoEquiv_symm_apply_val, Equiv.symm_apply_apply,
      Pi.single_eq_same]
  · rw [ite_eq_right he]
    by_cases hs : s ∈ (Finset.univ : Finset (Fin r)).powersetCard 2
    · rw [strandValue, dite_eq_left hs, koszulStrandTwoEquiv_symm_apply_val]
      have hn : (koszulPairEquiv r).symm ⟨s, hs⟩ ≠ p := by
        intro hp
        have h := congrArg (fun pp => (koszulPairEquiv r pp).val) hp
        rw [Equiv.apply_symm_apply, koszulPairEquiv_apply_val] at h
        exact he h
      simp [Pi.single_eq_of_ne hn]
    · rw [strandValue, dite_eq_right hs]

/-- After identifying pair and subset cofactors, the actual incoming
differential is the negative of the alternating tensor boundary. -/
theorem koszulDifferential_one_eq_neg_koszulBoundary
    (f : (i : Fin r) → Forms K n (d i)) (t : ℕ) :
    (koszulStrandOneEquiv d t).toLinearMap.comp
      ((koszulDifferential f 1 t).comp (koszulStrandTwoEquiv d t).symm.toLinearMap) =
      -koszulBoundary f t := by
  classical
  apply LinearMap.pi_ext
  intro p x
  funext i
  apply Subtype.ext
  change (koszulStrandOneEquiv d t
    (koszulDifferential f 1 t ((koszulStrandTwoEquiv d t).symm (Pi.single p x))) i).val =
      - (koszulBoundary f t (Pi.single p x) i).val
  rw [koszulStrandOneEquiv_apply_val, strandValue_differential, koszulBoundary_val,
    Finset.sum_eq_single p]
  · simp only [Pi.single_eq_same, strandValue_koszulStrandTwo_single]
    by_cases h₁ : i = p.val.1
    · subst i
      rw [Finset.sum_eq_single p.val.2]
      · simp [ne_of_lt p.property, ne_of_gt p.property, Finset.pair_comm, koszulSign,
          Finset.filter_singleton, p.property]
      · intro j _ hj
        by_cases hji : j = p.val.1
        · simp [hji]
        · have hn : insert j {p.val.1} ≠ ({p.val.1, p.val.2} : Finset (Fin r)) := by
            intro h
            rcases (pair_match hji (ne_of_lt p.property)).mp h with hh | hh
            · exact hji hh.1
            · exact hj hh.1
          simp [hn]
      · simp
    · by_cases h₂ : i = p.val.2
      · subst i
        rw [Finset.sum_eq_single p.val.1]
        · simp [ne_of_lt p.property, ne_of_gt p.property, koszulSign,
            Finset.filter_singleton, not_lt_of_ge p.property.le]
        · intro j _ hj
          by_cases hji : j = p.val.2
          · simp [hji]
          · have hn : insert j {p.val.2} ≠ ({p.val.1, p.val.2} : Finset (Fin r)) := by
              intro h
              rcases (pair_match hji (ne_of_lt p.property)).mp h with hh | hh
              · exact hj hh.1
              · exact hji hh.1
            simp [hn]
        · simp
      · simp only [ite_eq_right h₁, ite_eq_right h₂, sub_self, neg_zero]
        apply Finset.sum_eq_zero
        intro j _
        by_cases hj : j = i
        · simp [hj]
        · have hn : insert j {i} ≠ ({p.val.1, p.val.2} : Finset (Fin r)) := by
            intro h
            rcases (pair_match hj (ne_of_lt p.property)).mp h with hh | hh
            · exact h₂ hh.2
            · exact h₁ hh.2
          simp [hn]
  · intro q _ hq
    simp [Pi.single_eq_of_ne hq]
  · simp

theorem koszulDifferential_one_range_map (f : (i : Fin r) → Forms K n (d i)) (t : ℕ) :
    (koszulDifferential f 1 t).range.map (koszulStrandOneEquiv d t).toLinearMap =
      (koszulBoundary f t).range := by
  let e₂ := koszulStrandTwoEquiv (K := K) (n := n) d t
  have hr := congrArg LinearMap.range (koszulDifferential_one_eq_neg_koszulBoundary f t)
  rw [LinearMap.range_comp, LinearMap.range_comp_of_range_eq_top _
    (LinearEquiv.range e₂.symm), LinearMap.range_neg] at hr
  exact hr

theorem koszulDifferential_one_mem_range_iff_pair
    (f : (i : Fin r) → Forms K n (d i)) (t : ℕ) (a : KoszulStrand K n d 1 t) :
    a ∈ (koszulDifferential f 1 t).range ↔
      koszulStrandOneEquiv d t a ∈ (koszulBoundary f t).range := by
  rw [← koszulDifferential_one_range_map]
  constructor
  · intro ha
    exact ⟨a, ha, rfl⟩
  · rintro ⟨b, hb, he⟩
    exact ((koszulStrandOneEquiv d t).injective he) ▸ hb

theorem koszulDifferential_one_finrank_range (f : (i : Fin r) → Forms K n (d i)) (t : ℕ) :
    finrank K (koszulDifferential f 1 t).range = finrank K (koszulBoundary f t).range := by
  rw [← koszulDifferential_one_range_map]
  exact ((koszulStrandOneEquiv d t).finrank_map_eq _).symm

theorem firstKoszulHomology_finrank_eq_full [CharZero K]
    (f : (i : Fin r) → Forms K n (d i)) (t : ℕ) :
    finrank K (FirstKoszulHomology f t) = finrank K ((koszulComplex f t).homology 1) := by
  have hf := finrank_firstKoszulHomology_add_boundary_ranks f t
  have hg := koszulComplex_homology_rank_identity f t 1
  rw [(koszulStrandOneEquiv (K := K) (n := n) d t).finrank_eq,
    koszulBoundaryRank_succ, koszulBoundaryRank_succ, koszulDifferential_zero_finrank_range,
    koszulDifferential_one_finrank_range] at hg
  rw [finrank_multiplication_source (K := K)] at hg
  omega

theorem genericFirstKoszulHomology_zero_of_pair_homology [CharZero K]
    (f : (i : Fin r) → Forms K n (d i)) (t : ℕ)
    (h : finrank K (FirstKoszulHomology f t) = 0) :
    genericFirstKoszulHomology n d t = 0 :=
  genericFirstKoszulHomology_zero_of_tuple f t ((firstKoszulHomology_finrank_eq_full f t).symm.trans h)

/-- The injective alternative in the first variation argument. If every
relation killed to first order is a Koszul boundary, generic first homology
vanishes. The hypothesis can be checked in the alternating pair convention. -/
theorem genericFirstKoszulHomology_zero_of_firstOrder_ker_le_pair [CharZero K]
    (f g : (i : Fin r) → Forms K n (d i)) (t : ℕ)
    (hker : (FrobergFour.Mixed.firstOrderMap (multiplication f t) (multiplication g t)).ker ≤
      (koszulBoundary f t).range.comap (multiplication f t).ker.subtype) :
    genericFirstKoszulHomology n d t = 0 := by
  apply genericFirstKoszulHomology_zero_of_firstOrder_rank f g t
  rw [← firstKoszulHomology_finrank_eq_full]
  let U := (koszulBoundary f t).range.comap (multiplication f t).ker.subtype
  have hhom := finrank_firstKoszulHomology_add_boundary_ranks f t
  have hm := (multiplication f t).finrank_range_add_finrank_ker
  rw [finrank_multiplication_source (K := K)] at hm
  have hU : finrank K U = finrank K (koszulBoundary f t).range :=
    (Submodule.comapSubtypeEquivOfLe (LinearMap.range_le_ker_iff.mpr
      (multiplication_comp_koszulBoundary_zero f t))).finrank_eq
  have hs := LinearMap.finrank_range_add_finrank_ker
    (K := K) (V := ↥(multiplication f t).ker) (V₂ := Forms K n t ⧸ (multiplication f t).range)
    (FrobergFour.Mixed.firstOrderMap (multiplication f t) (multiplication g t))
  have hdim : finrank K (FrobergFour.Mixed.firstOrderMap (multiplication f t)
      (multiplication g t)).ker ≤ finrank K U :=
    Submodule.finrank_mono (R := K) (M := ↥(multiplication f t).ker) hker
  omega

end FrobergFourMixed

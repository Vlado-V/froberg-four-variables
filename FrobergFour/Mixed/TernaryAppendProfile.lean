module

public import FrobergFour.Mixed.AdjoinForm
public import FrobergFour.Mixed.TernaryAdjoin
public import FrobergFour.Mixed.TernaryMonomialShift

/-! The profile of an ideal after adjoining a general form. -/

@[expose] public section

noncomputable section

namespace FrobergFour.Mixed.Ternary

open FrobergFourMixed MvPolynomial

variable {K : Type*} [Field K]

structure SliceFamily (I : Ideal (Poly K 3)) (m : ℕ) (c : ℕ → ℕ → ℕ) : Prop where
  represents : SliceRepresents (homogeneousLeadingExponents I) c
  profile : ∀ k, SliceProfile k m (c k)
  agreement : ∀ k j, 0 < c (k + 1) j → c (k + 1) (j + 1) = c k j

def adjoinedProfile (J : Ideal (Poly K 3)) (a : ℕ) (c : ℕ → ℕ → ℕ) (t : ℕ) : ℕ → ℕ :=
  if t < a then c t
  else if hilbertFunction K 3 J t = 0 then fun _ => 0
  else sliceUpdates t a (c t) (t + 1 - a)

theorem adjoinedProfile_eq_sliceUpdates_of_nonzero {J : Ideal (Poly K 3)}
    (a : ℕ) (c : ℕ → ℕ → ℕ) (t : ℕ) (hz : hilbertFunction K 3 J t ≠ 0) :
    adjoinedProfile J a c t = sliceUpdates t a (c t) (t + 1 - a) := by
  by_cases ht : t < a
  · rw [adjoinedProfile, ite_eq_left ht, show t + 1 - a = 0 by omega]
    rfl
  · rw [adjoinedProfile, ite_eq_right ht, ite_eq_right hz]

theorem leadingCard_eq_projected_univ (I : Ideal (Poly K 3)) (t : ℕ) :
    (leadingCoordinates (idealCoefficientSpace I t)).card =
      Module.finrank K ((idealCoefficientSpace I t).map (coordinateProjection Finset.univ)) := by
  symm
  simpa using finrank_projected_upper (idealCoefficientSpace I t) Finset.univ
    (by intro _ _ _ _; simp)

theorem leadingCount_full_of_hilbert_zero {I : Ideal (Poly K 3)} {t : ℕ}
    (h : hilbertFunction K 3 I t = 0) : leadingCoordinates (idealCoefficientSpace I t) = Finset.univ := by
  apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
  have hcard := leadingCoordinates_card_add_hilbertFunction I t
  rw [h, Nat.add_zero] at hcard
  simpa using hcard.ge

theorem adjoin_homogeneous_ker_eq_of_lt {r : ℕ} {d : Fin r → ℕ}
    (f : (i : Fin r) → Forms K 3 (d i)) {a t : ℕ} (g : Forms K 3 a) (ht : t < a) :
    (formToRingQuotient K 3 (degreeIdeal K 3 d f ⊔ Ideal.span {g.val}) t).ker =
      (formToRingQuotient K 3 (degreeIdeal K 3 d f) t).ker := by
  rw [sup_comm, ker_adjoin_eq_sup f g t]
  have hm : multiplyForm (t := t) g = 0 := by
    apply LinearMap.ext
    intro u
    apply Subtype.ext
    have hu : u.val = 0 := by simpa [Multipliers, ht.not_ge] using u.property
    change g.val * u.val = (0 : Poly K 3)
    rw [hu, mul_zero]
  rw [hm, LinearMap.range_zero, bot_sup_eq]

theorem adjoin_coefficientSpace_eq_of_lt {r : ℕ} {d : Fin r → ℕ}
    (f : (i : Fin r) → Forms K 3 (d i)) {a t : ℕ} (g : Forms K 3 a) (ht : t < a) :
    idealCoefficientSpace (degreeIdeal K 3 d f ⊔ Ideal.span {g.val}) t =
      idealCoefficientSpace (degreeIdeal K 3 d f) t := by
  unfold idealCoefficientSpace
  rw [← ker_formToRingQuotient_eq_idealPiece, ← ker_formToRingQuotient_eq_idealPiece,
    adjoin_homogeneous_ker_eq_of_lt f g ht]

private theorem adjoinedProfile_shape {I J : Ideal (Poly K 3)} {m a : ℕ} {c : ℕ → ℕ → ℕ}
    (hc : SliceFamily I m c) (hm : m ≤ a) (t : ℕ) : SliceProfile t m (adjoinedProfile J a c t) := by
  by_cases ht : t < a
  · simpa [adjoinedProfile, ht] using hc.profile t
  by_cases hz : hilbertFunction K 3 J t = 0
  · rw [adjoinedProfile, ite_eq_right ht, ite_eq_left hz]
    refine ⟨fun _ => Nat.zero_le _, fun _ => Nat.zero_le _, ?_, ?_⟩
    · intro j l hjl h
      unfold sliceWidth at *
      omega
    · intro _ _
      exact ⟨le_rfl, fun _ => Or.inl rfl⟩
  rw [adjoinedProfile_eq_sliceUpdates_of_nonzero a c t hz]
  exact (hc.profile t).updates hm _ le_rfl

private theorem adjoinedProfile_shadow_agreement {I J : Ideal (Poly K 3)} {m a : ℕ}
    {c : ℕ → ℕ → ℕ} (hc : SliceFamily I m c) (hm : m ≤ a) (t j : ℕ) :
    let out := adjoinedProfile J a c
    out (t + 1) (j + 1) ≤ out t j ∧
      (0 < out (t + 1) j → out (t + 1) (j + 1) = out t j) := by
  have hb := hc.represents.shadow_bound (homogeneousLeadingExponents_isUpperSet I)
      (fun n p => (hc.profile n).bounded p) t
  dsimp only
  by_cases ht : t + 1 < a
  · simpa [adjoinedProfile, ht, show t < a by omega] using ⟨hb j, hc.agreement t j⟩
  by_cases hz : hilbertFunction K 3 J (t + 1) = 0
  · rw [adjoinedProfile, ite_eq_right ht, ite_eq_left hz]
    exact ⟨Nat.zero_le _, fun h => (Nat.lt_irrefl _ h).elim⟩
  have hPrev : hilbertFunction K 3 J t ≠ 0 := fun h => hz (hilbertFunction_zero_of_le _ (by omega) h)
  rw [adjoinedProfile_eq_sliceUpdates_of_nonzero a c (t + 1) hz,
    adjoinedProfile_eq_sliceUpdates_of_nonzero a c t hPrev]
  refine ⟨?_, ?_⟩
  · rw [show t + 1 + 1 - a = (t + 1 - a) + 1 by omega]
    exact sliceUpdates_shadow_bound t a (c (t + 1)) (c t) hb _ j
  · exact (hc.profile (t + 1)).updates_shadow_agreement hm (by omega) hb (hc.agreement t) j

/-- The ranks of a tuple maximal on every coordinate projection retain
the strict ternary slice profile and give the maximal-rank Hilbert
recurrence for adjoining the new form. -/
theorem append_sliceFamily_and_recurrence [Infinite K] {r : ℕ} {d : Fin r → ℕ}
    (f : (i : Fin r) → Forms K 3 (d i)) {a m : ℕ} (g : Forms K 3 a)
    (ha : 0 < a) (hm : m ≤ a) {c : ℕ → ℕ → ℕ}
    (hc : SliceFamily (degreeIdeal K 3 d f) m c)
    (hmax : ∀ (f' : (i : Fin r) → Forms K 3 (d i)) (g' : Forms K 3 a)
      (t : ℕ) (s : Finset (MonomialCell t)),
      Module.finrank K ((idealCoefficientSpace (degreeIdeal K 3 d f' ⊔ Ideal.span {g'.val}) t).map
        (coordinateProjection s)) ≤
      Module.finrank K ((idealCoefficientSpace (degreeIdeal K 3 d f ⊔ Ideal.span {g.val}) t).map
        (coordinateProjection s))) :
    let I := degreeIdeal K 3 d f
    let J := I ⊔ Ideal.span {g.val}
    SliceFamily J m (adjoinedProfile J a c) ∧ ∀ t,
      hilbertFunction K 3 J t = hilbertFunction K 3 I t -
        if a ≤ t then hilbertFunction K 3 I (t - a) else 0 := by
  classical
  dsimp only
  let I := degreeIdeal K 3 d f
  let J := I ⊔ Ideal.span {g.val}
  let out := adjoinedProfile J a c
  have hshape (t : ℕ) : SliceProfile t m (out t) := adjoinedProfile_shape hc hm t
  have hshadow (t j : ℕ) : out (t + 1) (j + 1) ≤ out t j ∧
      (0 < out (t + 1) j → out (t + 1) (j + 1) = out t j) :=
    adjoinedProfile_shadow_agreement hc hm t j
  have hsmall {t : ℕ} (ht : t < a) : idealCoefficientSpace J t = idealCoefficientSpace I t :=
    adjoin_coefficientSpace_eq_of_lt f g ht
  have hsub (t : ℕ) : hilbertFunction K 3 I t -
      (if a ≤ t then hilbertFunction K 3 I (t - a) else 0) ≤ hilbertFunction K 3 J t := by
    simpa only [J, I, sup_comm] using hilbertFunction_adjoin_ge_sub f g t
  have hpositive (k : ℕ) (hJ : hilbertFunction K 3 J (k + a) ≠ 0) :
      ∀ p : MonomialCell k, p.third < c k p.column → p.third < c (k + a) (p.column + a) := by
    intro p hp
    by_contra! h
    have hs := p.valid
    let q : MonomialCell (k + a) := MonomialCell.ofCoords (p.column + a) p.third (by omega)
    have hq : q.exponent ∈ homogeneousLeadingExponents I := by
      by_contra hn
      have hlt := (hc.represents (k + a) q).mp hn
      simp [q] at hlt
      omega
    have he : p.exponent + Finsupp.single 0 a = q.exponent := by
      ext j
      have hj : j = 0 ∨ j = 1 ∨ j = 2 := by omega
      rcases hj with rfl | rfl | rfl
      · simp [q]
      · simp [q]; omega
      · simp [q]
    have h0 := hilbertFunction_adjoinPurePower_eq_zero_of_overlap I 0 a p.exponent
      (hc.represents.minimalExponent_exchange hc.profile hc.agreement) ((hc.represents k p).mpr hp)
      (he.symm ▸ hq)
    have hle := hmax f (ternaryPurePower K 0 a) (k + a) Finset.univ
    rw [← leadingCard_eq_projected_univ, ← leadingCard_eq_projected_univ] at hle
    rw [p.exponent_degree] at h0
    have hA := leadingCoordinates_card_add_hilbertFunction
      (I ⊔ Ideal.span {(ternaryPurePower K 0 a).val}) (k + a)
    have hB := leadingCoordinates_card_add_hilbertFunction J (k + a)
    change (leadingCoordinates (idealCoefficientSpace (I ⊔ Ideal.span {(ternaryPurePower K 0 a).val})
      (k + a))).card ≤ (leadingCoordinates (idealCoefficientSpace J (k + a))).card at hle
    omega
  have hmatch (k : ℕ) (hz : hilbertFunction K 3 J (k + a) ≠ 0) :
      (occupiedCells (k + a) (out (k + a))).card =
        (leadingCoordinates (idealCoefficientSpace I (k + a))).card + hilbertFunction K 3 I k ∧
      ∀ s : Finset (MonomialCell (k + a)), (occupiedCells (k + a) (out (k + a)) ∩ s).card ≤
        Module.finrank K ((idealCoefficientSpace J (k + a)).map (coordinateProjection s)) := by
    obtain ⟨u, g', hu, hCard, hProj⟩ := exists_adjoin_greedy_rank_witness I (hc.profile (k + a)) hm
      (hc.represents (k + a)) (hc.represents k) (hpositive k hz)
    unfold out
    rw [adjoinedProfile_eq_sliceUpdates_of_nonzero a c (k + a) hz,
      show k + a + 1 - a = k + 1 by omega]
    refine ⟨hCard, fun s => (hProj s).trans ?_⟩
    rw [ternaryScale_degreeIdeal]
    exact hmax (fun i => ternaryScaleForm (k + a) (u⁻¹) (f i)) g' (k + a) s
  have hCard_eq (k : ℕ) (hz : hilbertFunction K 3 J (k + a) ≠ 0) :
      (occupiedCells (k + a) (out (k + a))).card = (leadingCoordinates (idealCoefficientSpace J (k + a))).card := by
    obtain ⟨hC, hP⟩ := hmatch k hz
    have hh := hP Finset.univ
    rw [← leadingCard_eq_projected_univ, Finset.inter_univ] at hh
    have hA := leadingCoordinates_card_add_hilbertFunction I (k + a)
    have hB := leadingCoordinates_card_add_hilbertFunction J (k + a)
    have hS := hsub (k + a)
    rw [ite_eq_left (show a ≤ k + a by omega), Nat.add_sub_cancel] at hS
    omega
  refine ⟨⟨?_, hshape, fun t j => (hshadow t j).2⟩, ?_⟩
  · intro t
    induction t using Nat.strong_induction_on with
    | h t ih =>
      intro p
      change p.exponent ∉ homogeneousLeadingExponents J ↔ p.third < out t p.column
      by_cases ht : t < a
      · rw [← mem_leadingCoordinates_ideal_iff p, hsmall ht, mem_leadingCoordinates_ideal_iff p]
        simpa [out, adjoinedProfile, ht] using hc.represents t p
      by_cases hz : hilbertFunction K 3 J t = 0
      · rw [← mem_leadingCoordinates_ideal_iff p, leadingCount_full_of_hilbert_zero hz]
        simp [out, adjoinedProfile, ht, hz]
      obtain ⟨k, hk⟩ : ∃ k, t = k + a := ⟨t - a, by omega⟩
      let candidate := occupiedCells t (out t)
      let actual := leadingCoordinates (idealCoefficientSpace J t)
      let forced : Finset (MonomialCell t) := Finset.univ.filter fun u =>
        ∃ j, u.column = j + 1 ∧ out (t - 1) j ≤ u.third
      have hT : t - 1 + 1 = t := by omega
      have hforceCandidate : forced ⊆ candidate := by
        intro u hu
        obtain ⟨j, hj, hn⟩ := (Finset.mem_filter.mp hu).2
        apply mem_occupiedCells.mpr
        have hle := (hshadow (t - 1) j).1
        rw [hT] at hle
        rw [hj]
        exact hle.trans hn
      have hforceActual : forced ⊆ actual := by
        intro u hu
        obtain ⟨j, hj, hn⟩ := (Finset.mem_filter.mp hu).2
        have hvalid := u.valid
        have hd : j + u.third ≤ t - 1 := by omega
        let v : MonomialCell (t - 1) := MonomialCell.ofCoords j u.third hd
        have hv : v.exponent ∈ homogeneousLeadingExponents J := by
          by_contra hv
          have h := (ih (t - 1) (by omega) v).mp hv
          change v.third < out (t - 1) v.column at h
          simp [v] at h
          omega
        apply (mem_leadingCoordinates_ideal_iff u).mpr
        apply homogeneousLeadingExponents_isUpperSet J _ hv
        intro j'
        have h : j' = 0 ∨ j' = 1 ∨ j' = 2 := by omega
        rcases h with rfl | rfl | rfl
        · simp [v, hj]
        · simp [v, hj]; omega
        · simp [v]
      have hTail (u : MonomialCell t) : (candidate.filter fun v => u ≤ v).card ≤
          (actual.filter fun v => u ≤ v).card := by
        let s : Finset (MonomialCell t) := Finset.univ.filter fun v => u ≤ v
        have hs : IsUpperSet (s : Set (MonomialCell t)) := by
          intro x y hxy hx
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2.trans hxy⟩
        have heC : candidate ∩ s = candidate.filter fun v => u ≤ v := by ext; simp [s]
        have heA : actual ∩ s = actual.filter fun v => u ≤ v := by ext; simp [s]
        rw [← heC, ← heA]
        change (candidate ∩ s).card ≤ (leadingCoordinates (idealCoefficientSpace J t) ∩ s).card
        subst t
        refine ((hmatch k hz).2 s).trans_eq ?_
        convert finrank_projected_upper (idealCoefficientSpace J (k + a)) s hs using 1
        apply congrArg Finset.card
        ext p'
        simp
      have hCard : candidate.card = actual.card := by subst t; exact hCard_eq k hz
      have hRel {u v : MonomialCell t} (hu : u ∈ candidate) (hun : u ∉ forced)
          (huv : u < v) (_ : v ∉ forced) : v ∈ candidate := by
        have hAgree (j : ℕ) : 0 < out t j → out t (j + 1) = out (t - 1) j := by
          have h := (hshadow (t - 1) j).2
          rwa [hT] at h
        exact occupied_relatively_upper (hshape t) hAgree forced
          (fun _ j h₁ h₂ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, j, h₁, h₂⟩) hu hun huv
      have hEq : actual = candidate :=
        finset_eq_of_upperTail_domination forced candidate actual hforceCandidate hforceActual hCard hRel hTail
      rw [← mem_leadingCoordinates_ideal_iff p]
      change p ∉ actual ↔ _
      rw [hEq, mem_occupiedCells, not_le]
  · intro t
    change hilbertFunction K 3 J t = hilbertFunction K 3 I t -
      (if a ≤ t then hilbertFunction K 3 I (t - a) else 0)
    by_cases ht : t < a
    · rw [ite_eq_right ht.not_ge, Nat.sub_zero, hilbertFunction_eq_card_standardCells,
        hilbertFunction_eq_card_standardCells, hsmall ht]
    by_cases hz : hilbertFunction K 3 J t = 0
    · exact hz.trans (Nat.eq_zero_of_le_zero (hz ▸ hsub t)).symm
    obtain ⟨k, rfl⟩ : ∃ k, t = k + a := ⟨t - a, by omega⟩
    have hA := leadingCoordinates_card_add_hilbertFunction I (k + a)
    have hB := leadingCoordinates_card_add_hilbertFunction J (k + a)
    have hC := (hmatch k hz).1
    have hM := hCard_eq k hz
    rw [ite_eq_left (show a ≤ k + a by omega), Nat.add_sub_cancel]
    omega

end FrobergFour.Mixed.Ternary

module

public import FrobergFour.Mixed.TernaryDegeneration
public import FrobergFour.Mixed.TernaryIdealLeading
public import FrobergFour.Mixed.TernaryProfiles
public import FrobergFour.Mixed.TernaryScaling
public import Mathlib.Algebra.MvPolynomial.Funext

/-! Specialization of the ternary greedy minor to actual homogeneous forms. -/

@[expose] public section

noncomputable section

namespace FrobergFour.Mixed.Ternary

open FrobergFourMixed MvPolynomial

variable {K : Type*} [Field K] [Infinite K]

/-- Evaluate the independent coefficients of the universal minor at a
point where it stays nonzero, retaining the selected target set. -/
theorem exists_greedyMacaulayMinor_field_exact {ι : Type*} [Fintype ι] [LinearOrder ι]
    {k a m : ℕ} {c : ℕ → ℕ} (hc : SliceProfile (k + a) m c) (hm : m ≤ a)
    (source : ι → MonomialCell k) (hsource : StrictMono source)
    (hpure : ∀ r, (source r).third < c ((source r).column + a)) :
    ∃ (target : ι → MonomialCell (k + a)) (g : Forms K 3 a), Function.Injective target ∧
      (∀ r, (target r).third < c (target r).column) ∧
      Matrix.det (fun q r => (MvPolynomial.monomial (source r).exponent (1 : K) *
        g.val).coeff (target q).exponent : Matrix ι ι K) ≠ 0 ∧
      ((∀ (i v : ℕ) (h : i + v ≤ k), (∃ j : Fin (a + 1), v < c (i + j.val)) →
        ∃ r, source r = MonomialCell.ofCoords i v h) →
        ∀ t : MonomialCell (k + a), t ∈ Set.range target ↔
          t.third < c t.column ∧ sliceUpdates (k + a) a c (k + 1) t.column ≤ t.third) := by
  classical
  obtain ⟨target, htinj, htavail, hdet, hteq⟩ :=
    exists_greedyMacaulayMinor_exact (R := K) hc hm source hsource hpure
  let G := genericTernaryPolynomial a K
  let M : Matrix ι ι (MvPolynomial (MonomialCell a) K) := fun q r =>
    (MvPolynomial.monomial (source r).exponent 1 * G).coeff (target q).exponent
  have hM : M.det ≠ 0 := hdet
  have hex : ∃ b : MonomialCell a → K, MvPolynomial.eval b M.det ≠ 0 := by
    by_contra! h
    apply hM
    apply MvPolynomial.funext
    intro b
    simp [h b]
  obtain ⟨b, hb⟩ := hex
  let ev : MvPolynomial (MonomialCell a) K →+* K := MvPolynomial.eval b
  have hhom : G.IsHomogeneous a := by
    unfold G genericTernaryPolynomial
    exact Submodule.sum_mem (homogeneousSubmodule (Fin 3) (MvPolynomial (MonomialCell a) K) a)
      fun (p : MonomialCell a) _ =>
      isHomogeneous_monomial (MvPolynomial.X p) p.exponent_degree
  let g : Forms K 3 a := ⟨MvPolynomial.map ev G, hhom.map ev⟩
  refine ⟨target, g, htinj, htavail, ?_, hteq⟩
  have hmat : M.map ev = (fun q r => (MvPolynomial.monomial (source r).exponent (1 : K) *
      g.val).coeff (target q).exponent : Matrix ι ι K) := by
    ext q r
    change ev ((MvPolynomial.monomial (source r).exponent 1 * G).coeff (target q).exponent) = _
    rw [← MvPolynomial.coeff_map, map_mul, MvPolynomial.map_monomial, map_one]
  rw [← hmat, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
  exact hb

/-- When the pure-power shifts of the standard source cells do not overlap
the old leading cells, the complete greedy profile is attained as a
lower bound on all the projected ranks of an actual adjoined ideal. -/
theorem exists_adjoin_greedy_rank_witness (I : Ideal (Poly K 3)) {k a m : ℕ}
    {c l : ℕ → ℕ} (hc : SliceProfile (k + a) m c) (hm : m ≤ a)
    (hTarget : ∀ p : MonomialCell (k + a), p.exponent ∉ homogeneousLeadingExponents I ↔
      p.third < c p.column)
    (hSource : ∀ p : MonomialCell k, p.exponent ∉ homogeneousLeadingExponents I ↔
      p.third < l p.column)
    (hpure : ∀ p : MonomialCell k, p.third < l p.column → p.third < c (p.column + a)) :
    ∃ (t : K) (g : Forms K 3 a), t ≠ 0 ∧
      let next := sliceUpdates (k + a) a c (k + 1)
      let J := (I.map (ternaryScale (k + a) (t⁻¹)).toRingHom) ⊔ Ideal.span {g.val}
      (occupiedCells (k + a) next).card =
        (leadingCoordinates (idealCoefficientSpace I (k + a))).card + hilbertFunction K 3 I k ∧
      ∀ s : Finset (MonomialCell (k + a)), (occupiedCells (k + a) next ∩ s).card ≤
        Module.finrank K ((idealCoefficientSpace J (k + a)).map (coordinateProjection s)) := by
  classical
  let old := leadingCoordinates (idealCoefficientSpace I (k + a))
  let standard := (leadingCoordinates (idealCoefficientSpace I k))ᶜ
  let source : standard → MonomialCell k := Subtype.val
  have hsourcePure (r : standard) : (source r).third < c ((source r).column + a) := by
    apply hpure
    apply (hSource _).mp
    intro h
    have hx := (mem_leadingCoordinates_ideal_iff (I := I) (source r)).mpr h
    exact (Finset.mem_compl.mp r.property) hx
  obtain ⟨target, g, htinj, htavail, hdet, htarget⟩ :=
    exists_greedyMacaulayMinor_field_exact (K := K) hc hm source (fun _ _ h => h) hsourcePure
  have hcomplete (i v : ℕ) (h : i + v ≤ k) (hcol : ∃ j : Fin (a + 1), v < c (i + j.val)) :
      ∃ r : standard, source r = MonomialCell.ofCoords i v h := by
    let p : MonomialCell k := MonomialCell.ofCoords i v h
    obtain ⟨j, hj⟩ := hcol
    have hcap := hc.bounded (i + j.val)
    unfold sliceWidth at hcap
    have hd : i + j.val + v ≤ k + a := by omega
    let q := MonomialCell.ofCoords (i + j.val) v hd
    have hq : q.exponent ∉ homogeneousLeadingExponents I :=
      (hTarget q).mpr (by simpa [q] using hj)
    have hp : p.exponent ∉ homogeneousLeadingExponents I := fun hp =>
      hq (homogeneousLeadingExponents_isUpperSet I (exponent_divides_shift j h hd) hp)
    exact ⟨⟨p, Finset.mem_compl.mpr (fun h => hp ((mem_leadingCoordinates_ideal_iff p).mp h))⟩, rfl⟩
  have htar : ∀ p : MonomialCell (k + a), p ∈ Set.range target ↔
      p.third < c p.column ∧ sliceUpdates (k + a) a c (k + 1) p.column ≤ p.third := htarget hcomplete
  have hold (p : MonomialCell (k + a)) : p ∈ old ↔ c p.column ≤ p.third := by
    change p ∈ leadingCoordinates (idealCoefficientSpace I (k + a)) ↔ _
    rw [mem_leadingCoordinates_ideal_iff, ← not_lt, ← hTarget, not_not]
  have hdisj (i : old) (j : standard) : target j ≠ i.val := by
    intro he
    have hj := htavail j
    rw [he] at hj
    exact (not_lt_of_ge ((hold _).mp i.property)) hj
  have hmonic (i : old) : ∃ f ∈ idealCoefficientSpace I (k + a), f i.val = 1 ∧
      ∀ l > i.val, f l = 0 := by
    obtain ⟨f, hf, hf0, hup⟩ := mem_leadingCoordinates.mp (show i.val ∈ old from i.property)
    refine ⟨(f i.val)⁻¹ • f, Submodule.smul_mem _ _ hf, ?_, ?_⟩
    · simp [hf0]
    · intro l hl
      simp [hup l hl]
  choose f hf hmonic' hupper using hmonic
  let gy (r : standard) (p : MonomialCell (k + a)) : K :=
    (MvPolynomial.monomial (source r).exponent 1 * g.val).coeff p.exponent
  let _ : DecidableEq standard := fun i j => LinearOrder.toDecidableEq i j
  obtain ⟨t, ht, hblock⟩ := exists_degenerateBlock_det_ne_zero (α := old) (β := standard)
    (ternaryCellWeight (k + a))
    (ternaryCellWeight_strictMono _) Subtype.val target Subtype.val_injective hdisj f hmonic' hupper gy hdet
  refine ⟨t, g, ht, ?_⟩
  let J := (I.map (ternaryScale (k + a) (t⁻¹)).toRingHom) ⊔ Ideal.span {g.val}
  let q : old ⊕ standard → MonomialCell (k + a) := Sum.elim Subtype.val target
  let v : old ⊕ standard → MonomialCell (k + a) → K := Sum.elim
    (fun i p => t ^ ternaryCellWeight (k + a) i.val * (t⁻¹) ^ ternaryCellWeight (k + a) p * f i p) gy
  have hv (i : old ⊕ standard) : v i ∈ idealCoefficientSpace J (k + a) := by
    cases i with
    | inl i =>
      have hf' := ternaryScale_coefficientSpace (t⁻¹) (hf i)
      have hscale : v (.inl i) = t ^ ternaryCellWeight (k + a) i.val •
          (fun p => (t⁻¹) ^ ternaryCellWeight (k + a) p * f i p) := by
        funext p
        simp [v, mul_assoc]
      rw [hscale]
      apply Submodule.smul_mem
      exact mem_idealCoefficientSpace_iff.mpr (Submodule.mem_sup_left (mem_idealCoefficientSpace_iff.mp hf'))
    | inr i =>
      let h : Forms K 3 (k + a) :=
        ⟨monomial (source i).exponent (1 : K) * g.val,
          (isHomogeneous_monomial 1 (source i).exponent_degree).mul g.property⟩
      change ternaryFormsCoefficients K (k + a) h ∈ idealCoefficientSpace J (k + a)
      rw [mem_idealCoefficientSpace_iff, LinearEquiv.symm_apply_apply]
      exact Submodule.mem_sup_right (Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_singleton _)))
  have hvdet : Matrix.det (fun j i => v i (q j) : Matrix (old ⊕ standard) (old ⊕ standard) K) ≠ 0 := by
    convert hblock using 1
    apply congrArg Matrix.det
    ext j i
    cases j <;> cases i <;> rfl
  have hq : Finset.univ.image q = occupiedCells (k + a) (sliceUpdates (k + a) a c (k + 1)) := by
    ext p
    rw [mem_occupiedCells]
    constructor
    · intro h
      obtain ⟨r, _, hr⟩ := Finset.mem_image.mp h
      cases r with
      | inl i =>
        change i.val = p at hr
        rw [← hr]
        exact (sliceUpdates_antitone (k + a) a c i.val.column (Nat.zero_le _)).trans ((hold _).mp i.property)
      | inr i =>
        change target i = p at hr
        exact ((htar p).mp ⟨i, hr⟩).2
    · intro h
      by_cases hOld : c p.column ≤ p.third
      · exact Finset.mem_image.mpr ⟨Sum.inl ⟨p, (hold p).mpr hOld⟩, Finset.mem_univ _, rfl⟩
      · obtain ⟨r, hr⟩ := (htar p).mpr ⟨lt_of_not_ge hOld, h⟩
        exact Finset.mem_image.mpr ⟨Sum.inr r, Finset.mem_univ _, hr⟩
  dsimp only
  constructor
  · have hqinj : Function.Injective q := by
      intro i j heq
      cases i with
      | inl i =>
        cases j with
        | inl j => exact congrArg Sum.inl (Subtype.val_injective heq)
        | inr j => exact (hdisj i j heq.symm).elim
      | inr i =>
        cases j with
        | inl j => exact (hdisj j i heq).elim
        | inr j => exact congrArg Sum.inr (htinj heq)
    rw [← hq, Finset.card_image_of_injective _ hqinj, Finset.card_univ, Fintype.card_sum]
    simp only [Fintype.card_coe, old, standard, hilbertFunction_eq_card_standardCells]
  intro s
  rw [← hq]
  convert card_inter_le_finrank_projection_of_det_ne_zero (idealCoefficientSpace J (k + a)) q v hv hvdet s using 1
  apply congrArg Finset.card
  ext p
  simp

end FrobergFour.Mixed.Ternary

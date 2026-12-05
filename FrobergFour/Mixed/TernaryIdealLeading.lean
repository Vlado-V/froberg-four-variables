module

public import FrobergFour.Mixed.Statement
public import FrobergFour.Mixed.TernaryLeading
public import FrobergFour.Mixed.TernaryOrder
public import Mathlib.RingTheory.MvPolynomial.MonomialOrder

/-! Leading coordinates of homogeneous pieces of actual ternary ideals. -/

@[expose] public section

noncomputable section

namespace FrobergFour.Mixed.Ternary

open FrobergFourMixed MvPolynomial
open scoped BigOperators MonomialOrder

variable {K : Type*} [Field K]

/-- Coefficient expansion in a homogeneous degree, indexed by the matching cells. -/
def ternaryFormsCoefficients (K : Type*) [Field K] (k : ℕ) :
    Forms K 3 k ≃ₗ[K] (MonomialCell k → K) := by
  classical
  let f : Forms K 3 k →ₗ[K] (MonomialCell k → K) :=
    { toFun := fun g p => g.val.coeff p.exponent
      map_add' := by intro g h; funext p; simp
      map_smul' := by intro s g; funext p; simp }
  apply LinearEquiv.ofBijective f
  constructor
  · intro g h heq
    apply Subtype.ext
    apply MvPolynomial.ext
    intro d
    by_cases hd : d.degree = k
    · simpa [f] using congrFun heq (MonomialCell.ofExponent d hd)
    · exact (IsHomogeneous.coeff_eq_zero g.property hd).trans
        (IsHomogeneous.coeff_eq_zero h.property hd).symm
  · intro a
    refine ⟨⟨∑ p : MonomialCell k, monomial p.exponent (a p), ?_⟩, ?_⟩
    · exact Submodule.sum_mem _ fun p _ => isHomogeneous_monomial (a p) p.exponent_degree
    · funext p
      change (∑ q : MonomialCell k, monomial q.exponent (a q)).coeff p.exponent = a p
      rw [coeff_sum, Finset.sum_eq_single_of_mem p (Finset.mem_univ _)]
      · simp
      · intro q _ hqp
        rw [coeff_monomial, ite_eq_right (fun h => hqp (MonomialCell.exponent_injective h))]

@[simp] theorem ternaryFormsCoefficients_apply {k : ℕ} (f : Forms K 3 k)
    (p : MonomialCell k) : ternaryFormsCoefficients K k f p = f.val.coeff p.exponent := rfl

@[simp] theorem ternaryFormsCoefficients_symm_coeff {k : ℕ} (a : MonomialCell k → K)
    (p : MonomialCell k) : ((ternaryFormsCoefficients K k).symm a).val.coeff p.exponent = a p := by
  simpa only [ternaryFormsCoefficients_apply] using
    congrFun ((ternaryFormsCoefficients K k).apply_symm_apply a) p

/-- The homogeneous part of an ideal, in the coefficient coordinates of its degree. -/
def idealCoefficientSpace (I : Ideal (Poly K 3)) (k : ℕ) : Submodule K (MonomialCell k → K) :=
  ((I.restrictScalars K).comap (Forms K 3 k).subtype).map (ternaryFormsCoefficients K k).toLinearMap

@[simp] theorem mem_idealCoefficientSpace_iff {I : Ideal (Poly K 3)} {k : ℕ}
    {a : MonomialCell k → K} : a ∈ idealCoefficientSpace I k ↔
      ((ternaryFormsCoefficients K k).symm a).val ∈ I := by
  constructor
  · rintro ⟨g, hg, rfl⟩
    simpa using hg
  · intro ha
    exact ⟨(ternaryFormsCoefficients K k).symm a, ha,
      (ternaryFormsCoefficients K k).apply_symm_apply a⟩

theorem degree_leadingExponent_of_homogeneous {k : ℕ} (f : Poly K 3)
    (hf : f.IsHomogeneous k) (h0 : f ≠ 0) : (ternaryRevLex.degree f).degree = k :=
  (hf.degree_eq_sum_deg_support (MonomialOrder.degree_mem_support (m := ternaryRevLex) h0)).symm

/-- A leading cell in coefficient coordinates is exactly the polynomial's
actual leading monomial for the global ternary order. -/
theorem coefficientLeading_iff {k : ℕ} (f : Forms K 3 k) (p : MonomialCell k) :
    (ternaryFormsCoefficients K k f p ≠ 0 ∧
      ∀ q > p, ternaryFormsCoefficients K k f q = 0) ↔
      f.val ≠ 0 ∧ ternaryRevLex.degree f.val = p.exponent := by
  simp only [ternaryFormsCoefficients_apply]
  constructor
  · rintro ⟨hp, hgreater⟩
    have h0 : f.val ≠ 0 := by intro h; simp [h] at hp
    refine ⟨h0, ternaryRevLex.toSyn.injective (le_antisymm ?_ ?_)⟩
    · apply le_of_not_gt
      intro h
      let q := MonomialCell.ofExponent (ternaryRevLex.degree f.val)
        (degree_leadingExponent_of_homogeneous f.val f.property h0)
      have hq : q.exponent = ternaryRevLex.degree f.val := by simp [q]
      have hpq : p < q := MonomialCell.ternaryRevLex_lt_iff.mp (by rw [hq]; exact h)
      exact (MonomialOrder.coeff_degree_ne_zero_iff (m := ternaryRevLex)).mpr h0
        (hq ▸ hgreater q hpq)
    · exact MonomialOrder.le_degree (MvPolynomial.mem_support_iff.mpr hp)
  · rintro ⟨h0, hlead⟩
    constructor
    · rw [← hlead]
      exact (MonomialOrder.coeff_degree_ne_zero_iff (m := ternaryRevLex)).mpr h0
    · intro q hpq
      apply ternaryRevLex.coeff_eq_zero_of_lt
      rw [hlead]
      exact MonomialCell.ternaryRevLex_lt_iff.mpr hpq

/-- Leading exponents witnessed by nonzero homogeneous elements of an ideal. -/
def homogeneousLeadingExponents (I : Ideal (Poly K 3)) : Set (Fin 3 →₀ ℕ) :=
  {e | ∃ f : Poly K 3, f ∈ I ∧ f ≠ 0 ∧ f.IsHomogeneous e.degree ∧ ternaryRevLex.degree f = e}

/-- A leading exponent stays a leading exponent when multiplied by a monomial. -/
theorem homogeneousLeadingExponents_isUpperSet (I : Ideal (Poly K 3)) :
    IsUpperSet (homogeneousLeadingExponents I) := by
  classical
  intro p q hpq hp
  obtain ⟨f, hfI, hf0, hfH, hfLead⟩ := hp
  let g := monomial (q - p) (1 : K)
  have hg0 : g ≠ 0 := fun h => one_ne_zero (monomial_eq_zero.mp h)
  have hgH : g.IsHomogeneous (q - p).degree := isHomogeneous_monomial 1 rfl
  refine ⟨f * g, I.mul_mem_right _ hfI, mul_ne_zero hf0 hg0, ?_, ?_⟩
  · have h := hfH.mul hgH
    rwa [← map_add, add_tsub_cancel_of_le hpq] at h
  · rw [ternaryRevLex.degree_mul hf0 hg0, hfLead]
    unfold g
    rw [ternaryRevLex.degree_monomial, ite_eq_right one_ne_zero, add_tsub_cancel_of_le hpq]

/-- The degreewise leading indices can be tested in the coefficient subspace. -/
theorem mem_homogeneousLeadingExponents_iff {I : Ideal (Poly K 3)} {k : ℕ}
    (p : MonomialCell k) : p.exponent ∈ homogeneousLeadingExponents I ↔
      ∃ f ∈ idealCoefficientSpace I k, f p ≠ 0 ∧ ∀ q > p, f q = 0 := by
  constructor
  · rintro ⟨f, hfI, hf0, hfH, hfLead⟩
    rw [p.exponent_degree] at hfH
    let g : Forms K 3 k := ⟨f, hfH⟩
    refine ⟨ternaryFormsCoefficients K k g, ?_, (coefficientLeading_iff g p).mpr ⟨hf0, hfLead⟩⟩
    simpa [g] using hfI
  · rintro ⟨f, hf, hfLead⟩
    let g := (ternaryFormsCoefficients K k).symm f
    have hlead : g.val ≠ 0 ∧ ternaryRevLex.degree g.val = p.exponent :=
      (coefficientLeading_iff g p).mp (by simpa [g] using hfLead)
    refine ⟨g.val, mem_idealCoefficientSpace_iff.mp hf, hlead.1, ?_, hlead.2⟩
    simpa only [p.exponent_degree] using (show g.val.IsHomogeneous k from g.property)

@[simp] theorem mem_leadingCoordinates_ideal_iff {I : Ideal (Poly K 3)} {k : ℕ}
    (p : MonomialCell k) : p ∈ leadingCoordinates (idealCoefficientSpace I k) ↔
      p.exponent ∈ homogeneousLeadingExponents I := by
  rw [mem_leadingCoordinates, mem_homogeneousLeadingExponents_iff]

theorem ker_formToRingQuotient_eq_idealPiece (I : Ideal (Poly K 3)) (k : ℕ) :
    (formToRingQuotient K 3 I k).ker = (I.restrictScalars K).comap (Forms K 3 k).subtype := by
  ext p
  change Ideal.Quotient.mk I p.val = 0 ↔ p.val ∈ I
  exact Ideal.Quotient.eq_zero_iff_mem

/-- Leading and standard monomials partition the dimension in each degree. -/
theorem leadingCoordinates_card_add_hilbertFunction (I : Ideal (Poly K 3)) (k : ℕ) :
    (leadingCoordinates (idealCoefficientSpace I k)).card + hilbertFunction K 3 I k =
      Fintype.card (MonomialCell k) := by
  let : FiniteDimensional K (Forms K 3 k) := FiniteDimensional.of_injective
    (ternaryFormsCoefficients K k).toLinearMap (ternaryFormsCoefficients K k).injective
  have hdim := (ternaryFormsCoefficients K k).finrank_eq
  rw [Module.finrank_pi] at hdim
  have h := (formToRingQuotient K 3 I k).finrank_range_add_finrank_ker
  unfold hilbertFunction
  rw [leadingCoordinates_card_eq_finrank, idealCoefficientSpace, LinearEquiv.finrank_map_eq,
    ← ker_formToRingQuotient_eq_idealPiece]
  omega

/-- The number of the standard cells is the dimension of the quotient piece. -/
theorem hilbertFunction_eq_card_standardCells (I : Ideal (Poly K 3)) (k : ℕ) :
    hilbertFunction K 3 I k = (leadingCoordinates (idealCoefficientSpace I k))ᶜ.card := by
  classical
  have h := leadingCoordinates_card_add_hilbertFunction I k
  rw [Finset.card_compl]
  omega

end FrobergFour.Mixed.Ternary

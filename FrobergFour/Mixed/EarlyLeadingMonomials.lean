module

public import FrobergFour.Mixed.EarlyMonomialGrowth
public import FrobergFour.Mixed.Multiplication
public import Mathlib.RingTheory.MvPolynomial.MonomialOrder
import Mathlib.Tactic

/-!
Leading monomials of actual homogeneous polynomial subspaces.

The number of distinct leading monomials equals the vector-space dimension.
The proof uses independence of polynomials with distinct leading exponents
and injectivity of projection onto all leading coordinates. No assumption
that the original subspace is monomial is made.
-/

@[expose] public section

noncomputable section

namespace FrobergFourMixed.Early

open MvPolynomial Module
open scoped MonomialOrder

variable {K : Type*} [Field K] {n d e : ℕ}

/-- Distinct leading exponents make actual nonzero polynomials independent. -/
theorem linearIndependent_of_distinct_leading_exponents {ι : Type*}
    (m : _root_.MonomialOrder (Fin n)) (p : ι → Poly K n)
    (hp : ∀ i, p i ≠ 0) (hd : Function.Injective (fun i => m.degree (p i))) :
    LinearIndependent K p := by
  classical
  rw [linearIndependent_iff']
  intro s c hsum i hi
  by_contra hc
  let T := s.filter (fun j => c j ≠ 0)
  have hT : T.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨hi, hc⟩⟩
  obtain ⟨j, hj, hmax⟩ := T.exists_max_image (fun k => m.toSyn (m.degree (p k))) hT
  have hjs : j ∈ s := (Finset.mem_filter.mp hj).1
  have hcj : c j ≠ 0 := (Finset.mem_filter.mp hj).2
  have he : (∑ k ∈ s, c k • p k).coeff (m.degree (p j)) = 0 := by rw [hsum]; simp
  rw [MvPolynomial.coeff_sum] at he
  have hsingle : ∑ k ∈ s, (c k • p k).coeff (m.degree (p j)) =
      (c j • p j).coeff (m.degree (p j)) := by
    apply Finset.sum_eq_single j
    · intro k hk hkj
      by_cases hck : c k = 0
      · simp [hck]
      have hle := hmax k (Finset.mem_filter.mpr ⟨hk, hck⟩)
      have hne : m.toSyn (m.degree (p k)) ≠ m.toSyn (m.degree (p j)) := by
        intro h
        exact hkj (hd (m.toSyn.injective h))
      have hlt : m.degree (p k) ≺[m] m.degree (p j) := lt_of_le_of_ne hle hne
      simp only [MvPolynomial.coeff_smul, m.coeff_eq_zero_of_lt hlt, smul_zero]
    · intro hjn
      exact (hjn hjs).elim
  rw [hsingle, MvPolynomial.coeff_smul] at he
  exact (mul_ne_zero hcj (m.leadingCoeff_ne_zero_iff.mpr (hp j))) he

/-- Leading exponents of the nonzero actual elements of a polynomial subspace. -/
def leadingExponents (m : _root_.MonomialOrder (Fin n))
    (U : Submodule K (Poly K n)) : Set (Fin n →₀ ℕ) :=
  {a | ∃ p : Poly K n, p ∈ U ∧ p ≠ 0 ∧ m.degree p = a}

theorem homogeneous_leading_exponent_degree (m : _root_.MonomialOrder (Fin n))
    {p : Poly K n} (hp : p.IsHomogeneous d) (hp0 : p ≠ 0) :
    (m.degree p).degree = d := by
  exact (hp.degree_eq_sum_deg_support (m.degree_mem_support hp0)).symm

theorem homogeneousSubspace_finite (U : Submodule K (Poly K n))
    (hU : U ≤ Forms K n d) : Module.Finite K U :=
  Module.Finite.of_injective (Submodule.inclusion hU) (Submodule.inclusion_injective hU)

/-- Restricting to all possible leading coordinates is a genuine linear map. -/
def leadingExponentProjection (m : _root_.MonomialOrder (Fin n))
    (U : Submodule K (Poly K n)) (d : ℕ) :
    U →ₗ[K] (↥(monomialSlice (leadingExponents m U) d) → K) where
  toFun p a := p.val.coeff (Multiset.toFinsupp (a.val : Multiset (Fin n)))
  map_add' p q := by ext a; simp
  map_smul' c p := by ext a; exact MvPolynomial.coeff_smul _ _ _

/-- A nonzero homogeneous polynomial has a nonzero coefficient at its own
leading exponent, which is among the retained coordinates. -/
theorem leadingExponentProjection_injective (m : _root_.MonomialOrder (Fin n))
    (U : Submodule K (Poly K n)) (hU : U ≤ Forms K n d) :
    Function.Injective (leadingExponentProjection m U d) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro p hp
  apply Subtype.ext
  by_contra hp0
  have hdeg := homogeneous_leading_exponent_degree m (hU p.property) hp0
  let a : Sym (Fin n) d := (exponentEquiv n d).symm ⟨m.degree p.val, hdeg⟩
  have hae : Multiset.toFinsupp (a : Multiset (Fin n)) = m.degree p.val :=
    congrArg Subtype.val ((exponentEquiv n d).apply_symm_apply ⟨m.degree p.val, hdeg⟩)
  have ha : a ∈ monomialSlice (leadingExponents m U) d := by
    apply (mem_monomialSlice (leadingExponents m U) d a).mpr
    rw [hae]
    exact ⟨p.val, p.property, hp0, rfl⟩
  have hz := congrFun hp ⟨a, ha⟩
  change p.val.coeff (Multiset.toFinsupp (a : Multiset (Fin n))) = 0 at hz
  rw [hae] at hz
  exact (m.leadingCoeff_ne_zero_iff.mpr hp0) hz

/-- Cardinality of the actual leading monomials equals the dimension of an
arbitrary homogeneous subspace. -/
theorem leadingMonomial_count_eq_finrank (m : _root_.MonomialOrder (Fin n))
    (U : Submodule K (Poly K n)) (hU : U ≤ Forms K n d) :
    monomialHilbertCount (leadingExponents m U) d = finrank K U := by
  classical
  have : Module.Finite K U := homogeneousSubspace_finite U hU
  let S := monomialSlice (leadingExponents m U) d
  have hexp (a : S) : ∃ p : U, p.val ≠ 0 ∧
      m.degree p.val = Multiset.toFinsupp (a.val : Multiset (Fin n)) := by
    obtain ⟨p, hpU, hp0, hpdeg⟩ :=
      (mem_monomialSlice (leadingExponents m U) d a.val).mp a.property
    exact ⟨⟨p, hpU⟩, hp0, hpdeg⟩
  choose p hp0 hpdeg using hexp
  have hind : LinearIndependent K (fun a : S => (p a).val) := by
    apply linearIndependent_of_distinct_leading_exponents m _ hp0
    intro a b hab
    apply Subtype.ext
    apply Sym.coe_injective
    apply Multiset.toFinsupp.injective
    rw [← hpdeg a, ← hpdeg b]
    exact hab
  have hind' : LinearIndependent K p := LinearIndependent.of_comp U.subtype hind
  have hlo := hind'.fintype_card_le_finrank
  have hhi := LinearMap.finrank_le_finrank_of_injective
    (leadingExponentProjection_injective m U hU)
  have hcard : Fintype.card S = monomialHilbertCount (leadingExponents m U) d := by
    simp only [S, Fintype.card_coe, monomialHilbertCount]
  rw [hcard] at hlo
  have hhi' : finrank K U ≤ monomialHilbertCount (leadingExponents m U) d := by
    simpa only [Module.finrank_pi_fintype, finrank_self, Finset.sum_const,
      Finset.card_univ, smul_eq_mul, mul_one, Fintype.card_coe,
      monomialHilbertCount] using hhi
  exact le_antisymm hlo hhi'

/-- The leading shadow of a product comes from an actual product of witnesses. -/
theorem leadingExponents_add_mem (m : _root_.MonomialOrder (Fin n))
    (U V : Submodule K (Poly K n)) {a b : Fin n →₀ ℕ}
    (ha : a ∈ leadingExponents m U) (hb : b ∈ leadingExponents m V) :
    a + b ∈ leadingExponents m (U * V) := by
  obtain ⟨p, hpU, hp0, hpa⟩ := ha
  obtain ⟨q, hqV, hq0, hqb⟩ := hb
  refine ⟨p * q, Submodule.mul_mem_mul hpU hqV, mul_ne_zero hp0 hq0, ?_⟩
  rw [m.degree_mul hp0 hq0, hpa, hqb]

/-- Homogeneous elements of an actual polynomial ideal, viewed in the ambient
polynomial vector space. -/
def homogeneousIdealPiece (I : Ideal (Poly K n)) (d : ℕ) : Submodule K (Poly K n) :=
  I.restrictScalars K ⊓ Forms K n d

@[simp] theorem mem_homogeneousIdealPiece (I : Ideal (Poly K n)) (d : ℕ)
    (p : Poly K n) : p ∈ homogeneousIdealPiece I d ↔ p ∈ I ∧ p.IsHomogeneous d :=
  Iff.rfl

/-- Leading exponents of nonzero homogeneous elements of an actual ideal.
This supplies the degreewise initial monomials without requiring a global
Gröbner-basis construction. -/
def homogeneousInitialExponents (m : _root_.MonomialOrder (Fin n))
    (I : Ideal (Poly K n)) : Set (Fin n →₀ ℕ) :=
  {a | ∃ d : ℕ, ∃ p : Poly K n,
    p ∈ I ∧ p.IsHomogeneous d ∧ p ≠ 0 ∧ m.degree p = a}

/-- The initial exponent set is upward closed because multiplication by a
monomial preserves ideal membership and adds its exponent to the leading one. -/
theorem homogeneousInitialExponents_isUpperSet (m : _root_.MonomialOrder (Fin n))
    (I : Ideal (Poly K n)) : IsUpperSet (homogeneousInitialExponents m I) := by
  classical
  intro a b hab ha
  obtain ⟨d, p, hpI, hpH, hp0, hpa⟩ := ha
  have hmon0 : (monomial (b - a) (1 : K) : Poly K n) ≠ 0 := by
    simp only [ne_eq, monomial_eq_zero, one_ne_zero, not_false_eq_true]
  refine ⟨d + (b - a).degree, p * monomial (b - a) 1,
    I.mul_mem_right _ hpI, hpH.mul (isHomogeneous_monomial 1 rfl),
    mul_ne_zero hp0 hmon0, ?_⟩
  rw [m.degree_mul hp0 hmon0, hpa, m.degree_monomial, ite_eq_right one_ne_zero]
  exact add_tsub_cancel_of_le hab

/-- In a fixed degree the homogeneous initial set consists exactly of the
leading monomials of that actual homogeneous ideal piece. -/
theorem monomialSlice_homogeneousInitialExponents
    (m : _root_.MonomialOrder (Fin n)) (I : Ideal (Poly K n)) (d : ℕ) :
    monomialSlice (homogeneousInitialExponents m I) d =
      monomialSlice (leadingExponents m (homogeneousIdealPiece I d)) d := by
  classical
  ext a
  simp only [mem_monomialSlice]
  have ha : (Multiset.toFinsupp (a : Multiset (Fin n))).degree = d :=
    (exponentEquiv n d a).property
  constructor
  · rintro ⟨e, p, hpI, hpH, hp0, hpa⟩
    have he := homogeneous_leading_exponent_degree m hpH hp0
    rw [hpa, ha] at he
    subst e
    exact ⟨p, ⟨hpI, hpH⟩, hp0, hpa⟩
  · rintro ⟨p, ⟨hpI, hpH⟩, hp0, hpa⟩
    exact ⟨d, p, hpI, hpH, hp0, hpa⟩

/-- Degreewise preservation of dimension for the leading monomial set of
an arbitrary actual polynomial ideal. -/
theorem homogeneousInitialExponents_count_eq_finrank
    (m : _root_.MonomialOrder (Fin n)) (I : Ideal (Poly K n)) (d : ℕ) :
    monomialHilbertCount (homogeneousInitialExponents m I) d =
      finrank K (homogeneousIdealPiece I d) := by
  unfold monomialHilbertCount
  rw [monomialSlice_homogeneousInitialExponents]
  exact leadingMonomial_count_eq_finrank m (homogeneousIdealPiece I d) inf_le_right

/-- The sum of initial exponents belongs to the initial set of the actual
ideal product, using the product of the two homogeneous witnesses. -/
theorem homogeneousInitialExponents_add_mem (m : _root_.MonomialOrder (Fin n))
    (I J : Ideal (Poly K n)) {a b : Fin n →₀ ℕ}
    (ha : a ∈ homogeneousInitialExponents m I)
    (hb : b ∈ homogeneousInitialExponents m J) :
    a + b ∈ homogeneousInitialExponents m (I * J) := by
  obtain ⟨d, p, hpI, hpH, hp0, hpa⟩ := ha
  obtain ⟨e, q, hqJ, hqH, hq0, hqb⟩ := hb
  refine ⟨d + e, p * q, Ideal.mul_mem_mul hpI hqJ,
    hpH.mul hqH, mul_ne_zero hp0 hq0, ?_⟩
  rw [m.degree_mul hp0 hq0, hpa, hqb]

end FrobergFourMixed.Early

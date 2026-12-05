module

public import FrobergFour.Mixed.EarlyLeadingMonomials
public import Mathlib.RingTheory.MvPolynomial.MonomialOrder.DegLex

/-!
The leading-monomial bridge for actual homogeneous quotient dimensions.

Leading homogeneous exponents of an ideal form an upper set, and their
degreewise cardinality equals the dimension of the actual ideal piece.
The complementary finite monomial count therefore equals the actual image
of homogeneous forms in the quotient ring. This transfers normalized
monomial growth to arbitrary polynomial subspaces and their product shadows.
-/

@[expose] public section

noncomputable section

namespace FrobergFourMixed.Early

open MvPolynomial Module

variable {K : Type*} [Field K] {n d : ℕ}

theorem monomialHilbertCount_add_compl (D : Set (Fin n →₀ ℕ)) (t : ℕ) :
    monomialHilbertCount D t + monomialHilbertCount Dᶜ t =
      (n + t - 1).choose t := by
  classical
  have h := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Sym (Fin n) t)))
    (fun a => Multiset.toFinsupp (a : Multiset (Fin n)) ∈ D)
  simpa only [monomialHilbertCount, monomialSlice, Set.mem_compl_iff,
    Finset.card_univ, Sym.card_sym_eq_choose, Fintype.card_fin] using h

/-- The kernel maps precisely to the homogeneous piece of the ideal. -/
theorem formToRingQuotient_kernel_map (I : Ideal (Poly K n)) (t : ℕ) :
    ((formToRingQuotient K n I t).ker).map (Forms K n t).subtype =
      homogeneousIdealPiece I t := by
  have hk : (formToRingQuotient K n I t).ker =
      (I.restrictScalars K).comap (Forms K n t).subtype := by
    ext p
    change Ideal.Quotient.mk I p.val = 0 ↔ p.val ∈ I
    exact Ideal.Quotient.eq_zero_iff_mem
  rw [hk, Submodule.map_comap_subtype]
  exact inf_comm _ _

theorem hilbertFunction_add_finrank_idealPiece (I : Ideal (Poly K n)) (t : ℕ) :
    hilbertFunction K n I t + finrank K (homogeneousIdealPiece I t) =
        (n + t - 1).choose t := by
  have h := (formToRingQuotient K n I t).finrank_range_add_finrank_ker
  have hk := Submodule.finrank_map_subtype_eq (Forms K n t) (formToRingQuotient K n I t).ker
  rw [formToRingQuotient_kernel_map] at hk
  rw [← hk, finrank_forms] at h
  exact h

theorem hilbertFunction_eq_standardMonomialCount
    (m : _root_.MonomialOrder (Fin n)) (I : Ideal (Poly K n)) (t : ℕ) :
    hilbertFunction K n I t =
      monomialHilbertCount (homogeneousInitialExponents m I)ᶜ t := by
  have hi := homogeneousInitialExponents_count_eq_finrank m I t
  have hc := monomialHilbertCount_add_compl (homogeneousInitialExponents m I) t
  have hh := hilbertFunction_add_finrank_idealPiece I t
  omega

/-- Lemma A.1 in cross-multiplied form for any homogeneous quotient. -/
theorem hilbertFunction_normalized_growth (I : Ideal (Poly K n))
    (hn : 0 < n) {a b : ℕ} (hab : a ≤ b) :
    hilbertFunction K n I b * (n + a - 1).choose a ≤
      hilbertFunction K n I a * (n + b - 1).choose b := by
  let m : _root_.MonomialOrder (Fin n) := _root_.MonomialOrder.degLex
  rw [hilbertFunction_eq_standardMonomialCount m I b,
    hilbertFunction_eq_standardMonomialCount m I a]
  exact standardMonomialCount_normalized_le _
    (homogeneousInitialExponents_isUpperSet m _) hn hab

/-- Projection of a product with a homogeneous generator keeps only the matching cofactor. -/
theorem homogeneousComponent_mem_products (e : ℕ) (U : Submodule K (Poly K n))
    (hU : U ≤ Forms K n d) {p : Poly K n} (hp : p ∈ Ideal.span (U : Set (Poly K n))) :
    homogeneousComponent (d + e) p ∈ U * Forms K n e := by
  have h : ∀ c : Poly K n, homogeneousComponent (d + e) (c * p) ∈ U * Forms K n e := by
    induction hp using Submodule.span_induction with
    | mem f hf =>
        intro c
        rw [mul_comm c f]
        have hproj := homogeneousComponent_mul_project (d := d) (t := d + e) ⟨f, hU hf⟩ c
        rw [hproj]
        apply Submodule.mul_mem_mul hf
        simpa [Multipliers, Nat.le_add_right, Nat.add_sub_cancel_left] using
          (projectMultiplier d (d + e) c).property
    | zero => intro c; simp
    | add p q hp hq ihp ihq =>
        intro c
        rw [mul_add, map_add]
        exact Submodule.add_mem _ (ihp c) (ihq c)
    | smul b p hp ih =>
        intro c
        exact (mul_assoc c b p) ▸ ih (c * b)
  simpa using h 1

theorem form_mem_ideal_iff (e : ℕ) (U : Submodule K (Poly K n))
    (hU : U ≤ Forms K n d) (p : Forms K n (d + e)) :
    p.val ∈ Ideal.span (U : Set (Poly K n)) ↔ p.val ∈ U * Forms K n e := by
  constructor
  · intro hp
    have h := homogeneousComponent_mem_products e U hU hp
    rwa [homogeneousComponent_eq_self p.property] at h
  · intro hp
    refine Submodule.mul_induction_on hp ?_ ?_
    · intro f hf a _
      exact Ideal.mul_mem_right _ _ (Ideal.subset_span hf)
    · intro f g hf hg
      exact Ideal.add_mem _ hf hg

/-- A subspace of generators all in degree d contributes its degree e product. -/
theorem homogeneousIdealPiece_span_eq_products (U : Submodule K (Poly K n))
    (hU : U ≤ Forms K n d) (e : ℕ) :
    homogeneousIdealPiece (Ideal.span (U : Set (Poly K n))) (d + e) =
      U * Forms K n e := by
  ext p
  constructor
  · rintro ⟨hpI, hpH⟩
    exact (form_mem_ideal_iff e U hU ⟨p, hpH⟩).mp hpI
  · intro hp
    have hh : p ∈ Forms K n (d + e) :=
      ((mul_le_mul_left hU (Forms K n e)).trans (homogeneousSubmodule_mul d e)) hp
    exact ⟨(form_mem_ideal_iff e U hU ⟨p, hh⟩).mpr hp, hh⟩

end FrobergFourMixed.Early

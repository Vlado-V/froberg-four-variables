module

public import FrobergFour.Mixed.FilteredChartResidue
public import FrobergFour.Mixed.PfaffianHilbertSymmetry

/-! The Hilbert profile and complementary degrees of the rank-three
section construction. The shifts record both split bundles in the kernel
presentation, including those summands which do not occur among the given
equations. -/

@[expose] public section

noncomputable section

namespace FrobergFour.Mixed.RankThree

open FrobergFourMixed MvPolynomial Module
open scoped BigOperators

variable {I J : Type*} [Fintype I] [Fintype J]

/-- The first generator shifts in the self-dual resolution of the point
ideal: the coordinates of the section, and the duals of the rows. -/
def pointShifts (θ : ℤ) (e : I → ℤ) (s : J → ℤ) : I ⊕ J → ℤ :=
  Sum.elim e (fun j => θ - s j)

/-- Six times the signed Hilbert function computed from the kernel
presentation with determinant twist `θ`. -/
def sixPointHilbert (θ : ℤ) (e : I → ℤ) (s : J → ℤ) (v : ℤ) : ℤ :=
  sixPfaffianPointHilbert θ (pointShifts θ e s) v

theorem sixPointHilbert_eq (θ : ℤ) (e : I → ℤ) (s : J → ℤ) (v : ℤ) :
    sixPointHilbert θ e s v =
      sixQuaternaryHilbert v - sixQuaternaryHilbert (v - θ) -
        (∑ i, (sixQuaternaryHilbert (v - e i) -
          sixQuaternaryHilbert (v - (θ - e i)))) +
        ∑ j, (sixQuaternaryHilbert (v - s j) -
          sixQuaternaryHilbert (v - (θ - s j))) := by
  classical
  rw [sixPointHilbert, sixPfaffianPointHilbert, Fintype.sum_sum_type]
  simp only [pointShifts, Sum.elim_inl, Sum.elim_inr]
  have hrow (j : J) : θ - (θ - s j) = s j := by omega
  simp only [hrow, Finset.sum_sub_distrib]
  omega

/-- The bundle rank and determinant identity imply the balance of the
first two sets of free twists. -/
theorem pointShifts_balance (θ : ℤ) (e : I → ℤ) (s : J → ℤ)
    (hrank : Fintype.card I = Fintype.card J + 3)
    (hdet : (∑ i, e i) - (∑ j, s j) = θ) :
    (∑ i, (θ - 2 * pointShifts θ e s i)) = θ := by
  classical
  rw [Fintype.sum_sum_type]
  simp only [pointShifts, Sum.elim_inl, Sum.elim_inr]
  have hrow (j : J) : θ - 2 * (θ - s j) = 2 * s j - θ := by ring
  simp only [hrow, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]
  have hcard : (Fintype.card I : ℤ) = (Fintype.card J : ℤ) + 3 := by exact_mod_cast hrank
  rw [hcard]
  linarith

omit [Fintype I] [Fintype J] in
theorem pointShifts_nonneg (θ : ℤ) (e : I → ℤ) (s : J → ℤ)
    (he : ∀ i, 0 ≤ e i) (hs : ∀ j, s j ≤ θ) :
    ∀ i, 0 ≤ pointShifts θ e s i := by
  intro i
  cases i with
  | inl i => exact he i
  | inr j => exact sub_nonneg.mpr (hs j)

omit [Fintype I] [Fintype J] in
theorem pointShifts_le_det (θ : ℤ) (e : I → ℤ) (s : J → ℤ)
    (he : ∀ i, e i ≤ θ) (hs : ∀ j, 0 ≤ s j) :
    ∀ i, pointShifts θ e s i ≤ θ := by
  intro i
  cases i with
  | inl i => exact he i
  | inr j => exact sub_le_self θ (hs j)

/-- The two complementary evaluation spaces have dimensions adding to the
stable value, with negative degrees interpreted as zero. -/
theorem sixPointHilbert_complement (θ : ℤ) (e : I → ℤ) (s : J → ℤ)
    (hrank : Fintype.card I = Fintype.card J + 3)
    (hdet : (∑ i, e i) - (∑ j, s j) = θ)
    (hθ : 0 ≤ θ) (he : ∀ i, 0 ≤ e i ∧ e i ≤ θ)
    (hs : ∀ j, 0 ≤ s j ∧ s j ≤ θ) (v : ℤ) :
    sixPointHilbert θ e s v + sixPointHilbert θ e s (θ - 4 - v) =
      sixPointHilbert θ e s (θ - 3) :=
  sixPfaffianPointHilbert_complement θ _ (pointShifts_balance θ e s hrank hdet)
    (pointShifts_nonneg θ e s (fun i => (he i).1) (fun j => (hs j).2))
    (pointShifts_le_det θ e s (fun i => (he i).2) (fun j => (hs j).1)) hθ v

/-- An affine chart whose degree dimensions come from the self-dual
rank-three resolution has the complementary pairings used to lift
conormal relations. -/
theorem affineGrade_field_residue_of_pointHilbert
    {K E : Type*} [Field K] [Field E] [Algebra K E]
    (A : Poly K 4 →ₐ[K] E) (hA : Function.Surjective A)
    (l : Forms K 4 1) (hl : A l.val = 1)
    (θ : ℕ) (e : I → ℤ) (s : J → ℤ)
    (hrank : Fintype.card I = Fintype.card J + 3)
    (hdet : (∑ i, e i) - (∑ j, s j) = θ)
    (hθ : 4 ≤ θ) (he : ∀ i, 0 ≤ e i ∧ e i ≤ θ)
    (hs : ∀ j, 0 ≤ s j ∧ s j ≤ θ)
    (hprofile : ∀ v : ℕ,
      6 * (finrank K (affineGrade A v) : ℤ) = sixPointHilbert θ e s v) :
    (∀ t : ℕ, θ - 4 < t → Function.Surjective (chartFormEvaluation A t)) ∧
      ∃ ρ : E →ₗ[K] K, ρ ≠ 0 ∧ ∀ d : ℕ,
        residueOrthogonal ρ (chartFormEvaluation A d).range =
          (A.toLinearMap.comp (Multipliers K 4 d (θ - 4)).subtype).range := by
  have hprofileInt (v : ℤ) :
      6 * (finrank K (affineGrade A v) : ℤ) = sixPointHilbert θ e s v := by
    by_cases hv : 0 ≤ v
    · have h := hprofile v.toNat
      rwa [show (v.toNat : ℤ) = v from Int.toNat_of_nonneg hv] at h
    · have hneg := sixPfaffianPointHilbert_neg (pointShifts (θ : ℤ) e s)
        (lt_of_not_ge hv)
        (pointShifts_nonneg (θ : ℤ) e s (fun i => (he i).1) (fun j => (hs j).2))
        (pointShifts_le_det (θ : ℤ) e s (fun i => (he i).2) (fun j => (hs j).1))
        (Int.natCast_nonneg θ)
      rwa [affineGrade, ite_eq_right hv, finrank_bot, Nat.cast_zero, mul_zero,
        sixPointHilbert, eq_comm]
  apply affineGrade_field_residue A hA l hl (θ - 4) (affineGrade_finrank_zero A)
  intro v
  have hsocle : ((θ - 4 : ℕ) : ℤ) = (θ : ℤ) - 4 := by omega
  have hstable : ((θ - 4 + 1 : ℕ) : ℤ) = (θ : ℤ) - 3 := by omega
  have h := sixPointHilbert_complement (θ : ℤ) e s hrank hdet
    (Int.natCast_nonneg θ) he hs v
  rw [← hsocle, ← hstable, ← hprofileInt, ← hprofileInt, ← hprofileInt] at h
  omega

section SaturationDefect

variable {K U V W Z : Type*} [Field K]
  [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] [AddCommGroup Z] [Module K Z]

open LinearMap

/-- In a split presentation, the quotient of the degree piece of the
full ideal by the section coordinates is the cokernel of the projected
relation matrix. Applied to the rank-three resolution, the first block
consists of the coordinates of the section and the second of the
generators added by saturation. -/
def saturationDefectEquiv (f : U × V →ₗ[K] W) (d : Z →ₗ[K] U × V)
    (hex : Function.Exact d f) :
    (V ⧸ ((snd K U V).comp d).range) ≃ₗ[K]
      (f.range ⧸ (f.rangeRestrict.comp (inl K U V)).range) := by
  let P : Submodule K f.range := (f.rangeRestrict.comp (inl K U V)).range
  let g : V →ₗ[K] f.range ⧸ P := P.mkQ.comp (f.rangeRestrict.comp (inr K U V))
  have hker : g.ker = ((snd K U V).comp d).range := by
    ext v
    change P.mkQ (f.rangeRestrict (0, v)) = 0 ↔
      v ∈ ((snd K U V).comp d).range
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    constructor
    · rintro ⟨u, hu⟩
      have hu' : f (u, 0) = f (0, v) := congrArg Subtype.val hu
      have h : f (-u, v) = 0 := by
        rw [show (-u, v) = (0, v) - (u, 0) by simp, map_sub, hu', sub_self]
      obtain ⟨z, hz⟩ := (hex (-u, v)).mp h
      exact ⟨z, congrArg Prod.snd hz⟩
    · rintro ⟨z, hz⟩
      change (d z).2 = v at hz
      have h : f (d z) = 0 := (hex (d z)).mpr ⟨z, rfl⟩
      have hsplit : ((d z).1, v) = d z := by rw [← hz]
      have hf : f ((d z).1, 0) + f (0, v) = 0 := by
        rw [← map_add, show ((d z).1, (0 : V)) + ((0 : U), v) = d z by simpa using hsplit, h]
      refine ⟨-(d z).1, Subtype.ext ?_⟩
      change f (-(d z).1, 0) = f (0, v)
      rw [show (-(d z).1, (0 : V)) = -((d z).1, (0 : V)) by simp, map_neg]
      exact neg_eq_of_add_eq_zero_right hf
  have hsur : Function.Surjective g := by
    intro y
    obtain ⟨⟨w, hw⟩, rfl⟩ := P.mkQ_surjective y
    obtain ⟨⟨u, v⟩, huv⟩ := hw
    refine ⟨v, ?_⟩
    have hP : P.mkQ (f.rangeRestrict (u, 0)) = 0 := by
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact ⟨u, rfl⟩
    have h :
        f.rangeRestrict (u, 0) + f.rangeRestrict (0, v) = (⟨w, ⟨(u, v), huv⟩⟩ : f.range) := by
      apply Subtype.ext
      change f (u, 0) + f (0, v) = w
      rw [← map_add, show (u, (0 : V)) + ((0 : U), v) = (u, v) by simp, huv]
    change P.mkQ (f.rangeRestrict (0, v)) = P.mkQ _
    rw [← h, map_add, hP, zero_add]
  exact (Submodule.quotEquivOfEq _ _ hker.symm).trans (g.quotKerEquivOfSurjective hsur)

end SaturationDefect

end FrobergFour.Mixed.RankThree

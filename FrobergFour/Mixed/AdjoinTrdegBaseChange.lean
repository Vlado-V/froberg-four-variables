module

public import Mathlib.FieldTheory.FinTrdeg
public import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure

/-! Enlarging the coefficient field can only decrease the transcendence degree
of a fixed family of coordinates. -/

@[expose] public section

namespace FrobergFour.Mixed

open scoped IntermediateField.algebraAdjoinAdjoin

set_option backward.isDefEq.respectTransparency false in
/-- In a field tower, adjoining the same coordinates over the larger base
cannot increase their transcendence degree. -/
theorem trdeg_adjoin_le_of_tower {H K E : Type*} [Field H] [Field K] [Field E]
    [Algebra H K] [Algebra H E] [Algebra K E] [IsScalarTower H K E] (S : Set E) :
    Algebra.trdeg K (IntermediateField.adjoin K S) ≤
      Algebra.trdeg H (IntermediateField.adjoin H S) := by
  let A := IntermediateField.adjoin K S
  let B := IntermediateField.adjoin H S
  let T : Set A := Subtype.val ⁻¹' S
  have htop : IntermediateField.adjoin K T = ⊤ := by
    apply IntermediateField.lift_injective A
    rw [IntermediateField.lift_adjoin K A T, IntermediateField.lift_top K A]
    have himage : Subtype.val '' T = S := by
      ext z
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact hx
      · intro hz
        exact ⟨⟨z, IntermediateField.subset_adjoin K S hz⟩, hz, rfl⟩
    rw [himage]
  have : Algebra.IsAlgebraic (Algebra.adjoin K T) A := by
    rw [← IntermediateField.isAlgebraic_adjoin_iff_top, htop, Algebra.isAlgebraic_iff_isIntegral]
    exact Algebra.isIntegral_of_surjective IntermediateField.topEquiv.surjective
  obtain ⟨s, hs, hb⟩ := exists_isTranscendenceBasis_subset (R := K) T
  let y : s → B := fun i => ⟨i.val.val, IntermediateField.subset_adjoin H S (hs i.property)⟩
  have hi : AlgebraicIndependent K (fun i : s => i.val.val) :=
    hb.1.map' (f := A.val) A.val.injective
  have hi' : AlgebraicIndependent H y :=
    AlgebraicIndependent.of_comp B.val (hi.restrictScalars (algebraMap H K).injective)
  rw [← hb.cardinalMk_eq_trdeg]
  exact hi'.cardinalMk_le_trdeg

/-- If the retained coordinates already lie in the image of the coefficient
field, they can serve as the smaller base for a bound on the remaining point. -/
theorem trdeg_adjoin_le_of_retained_in_fieldRange {H K E ι : Type*}
    [Field H] [Field K] [Field E] [Algebra H K] [Algebra H E] [Algebra K E]
    [IsScalarTower H K E] (u : ι → E)
    (hu : ∀ i, u i ∈ (IsScalarTower.toAlgHom H K E).fieldRange) (S : Set E) :
    Algebra.trdeg K (IntermediateField.adjoin K S) ≤
      Algebra.trdeg (IntermediateField.adjoin H (Set.range u))
        (IntermediateField.adjoin (IntermediateField.adjoin H (Set.range u)) S) := by
  let L := IntermediateField.adjoin H (Set.range u)
  let f : K →ₐ[H] E := IsScalarTower.toAlgHom H K E
  have hL : L ≤ f.fieldRange :=
    IntermediateField.adjoin_le_iff.mpr (Set.range_subset_iff.mpr hu)
  let g : L →ₐ[H] K := f.equivFieldRange.symm.toAlgHom.comp (IntermediateField.inclusion hL)
  let _ : Algebra L K := g.toRingHom.toAlgebra
  have : IsScalarTower L K E := IsScalarTower.of_algebraMap_eq fun x => by
    change (x : E) = f (f.equivFieldRange.symm (IntermediateField.inclusion hL x))
    exact (congrArg Subtype.val
      (f.equivFieldRange.apply_symm_apply (IntermediateField.inclusion hL x))).symm
  exact trdeg_adjoin_le_of_tower (H := L) (K := K) S

end FrobergFour.Mixed

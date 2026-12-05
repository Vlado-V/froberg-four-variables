module

public import FrobergFour.Mixed.BinaryCISocle
public import FrobergFour.Mixed.CoordinateSection
public import FrobergFour.Mixed.QuotientGrading
public import FrobergFour.Mixed.ResidueLocalization
import Lean.Elab.Tactic.Omega

/-! For a plane complete intersection, the Artinian reduction on a regular coordinate
chart is the actual binary complete-intersection quotient. -/

@[expose] public section

noncomputable section

namespace FrobergFourMixed

open MvPolynomial FrobergFour.Mixed HomogeneousLocalization

attribute [local instance] MvPolynomial.gradedAlgebra

variable {K : Type*} [Field K] (n : ℕ)

private theorem coordinateReductionEquiv_reductionMap
    (I : Ideal (Poly K (n + 1))) (i : ℕ) (f : Forms K (n + 1) i) :
    coordinateReductionEquiv n I
      (reductionMap (quotientGrade (Forms K (n + 1)) I) (Ideal.Quotient.mk I (X 0)) i
        (quotientGradeMap (Forms K (n + 1)) I i f)) =
      formToRingQuotient K n (I.map (coordinateSection n).toRingHom) i
        (coordinateSectionForms n i f) := by
  exact coordinateReductionEquiv_apply_mk n I f.val

/-- The coordinate reduction equivalence identifies the actual graded pieces. -/
theorem finrank_coordinateReductionMap (I : Ideal (Poly K (n + 1))) (i : ℕ) :
    Module.finrank K
      (reductionMap (quotientGrade (Forms K (n + 1)) I) (Ideal.Quotient.mk I (X 0)) i).range =
        hilbertFunction K n (I.map (coordinateSection n).toRingHom) i := by
  let G := quotientGrade (Forms K (n + 1)) I
  let L := Ideal.Quotient.mk I (X 0)
  let e := coordinateReductionEquiv n I
  let A := reductionMap G L i
  let B := formToRingQuotient K n (I.map (coordinateSection n).toRingHom) i
  have hrange : (e.toLinearMap.comp A).range = B.range := by
    ext x
    constructor
    · rintro ⟨f, rfl⟩
      obtain ⟨p, rfl⟩ := quotientGradeMap_surjective (Forms K (n + 1)) I i f
      exact ⟨coordinateSectionForms n i p, (coordinateReductionEquiv_reductionMap n I i p).symm⟩
    · rintro ⟨p, rfl⟩
      obtain ⟨f, hf⟩ := coordinateSectionForms_surjective n i p
      exact ⟨quotientGradeMap (Forms K (n + 1)) I i f, by
        simp only [LinearMap.comp_apply, AlgEquiv.toLinearMap_apply]
        rw [← hf]
        exact coordinateReductionEquiv_reductionMap n I i f⟩
  change Module.finrank K A.range = Module.finrank K B.range
  rw [← hrange, LinearMap.range_comp]
  exact (e.toLinearEquiv.finrank_map_eq A.range).symm

section PlaneCI

variable {a b : ℕ} (f : Forms K 3 a) (g : Forms K 3 b)

abbrev planeCIIdeal : Ideal (Poly K 3) := Ideal.span {f.val, g.val}

/-- The projective plane complete intersection before taking the homogeneous chart. -/
abbrev planeCIQuotient := Poly K 3 ⧸ planeCIIdeal f g

abbrev planeCIGrade := quotientGrade (Forms K 3) (planeCIIdeal f g)

abbrev planeCISection : planeCIQuotient f g := Ideal.Quotient.mk (planeCIIdeal f g) (X 0)

theorem planeCIIdeal_homogeneous : (planeCIIdeal f g).IsHomogeneous (Forms K 3) := by
  apply (Ideal.IsHomogeneous.iff_exists _ _).mpr
  exact ⟨{⟨f.val, ⟨a, f.property⟩⟩, ⟨g.val, ⟨b, g.property⟩⟩}, by simp⟩

instance planeCIGradedAlgebra : GradedAlgebra (planeCIGrade f g) :=
  quotientGradedAlgebra _ _ (planeCIIdeal_homogeneous f g)

theorem planeCISection_mem : planeCISection f g ∈ planeCIGrade f g 1 :=
  (quotientGradeMap (Forms K 3) (planeCIIdeal f g) 1 ⟨X 0, isHomogeneous_X K 0⟩).property

instance planeCIGrade_finite (i : ℕ) : Module.Finite K (planeCIGrade f g i) :=
  Module.Finite.of_surjective _ (quotientGradeMap_surjective (Forms K 3) (planeCIIdeal f g) i)

/-- After quotient by the marked plane section, this is the binary complete intersection. -/
def planeCIReductionEquiv :
    (planeCIQuotient f g ⧸ Ideal.span {planeCISection f g}) ≃ₐ[K]
      Poly K 2 ⧸ Ideal.span {coordinateSection 2 f.val, coordinateSection 2 g.val} :=
  (coordinateReductionEquiv 2 (planeCIIdeal f g)).trans
    (Ideal.quotientEquivAlgOfEq K (coordinateSection_map_span_pair 2 f.val g.val))

@[simp] theorem planeCIReductionEquiv_reductionMap (i : ℕ) (p : Forms K 3 i) :
    planeCIReductionEquiv f g
      (reductionMap (planeCIGrade f g) (planeCISection f g) i
        (quotientGradeMap (Forms K 3) (planeCIIdeal f g) i p)) =
      Ideal.Quotient.mk _ (coordinateSection 2 p.val) := by
  rw [planeCIReductionEquiv, AlgEquiv.trans_apply,
    coordinateReductionEquiv_reductionMap 2 (planeCIIdeal f g) i p]
  exact Ideal.quotientEquivAlgOfEq_mk K _ _

/-- The actual Artinian reduction has a one-dimensional top degree, vanishes
above it, and has nondegenerate multiplication into that top degree. -/
theorem planeCIReduction_top (ha : 0 < a) (hb : 0 < b)
    (hg : coordinateSection 2 g.val ≠ 0)
    (hrel : IsRelPrime (coordinateSection 2 f.val) (coordinateSection 2 g.val)) :
    let s := a + b - 2
    let r := reductionMap (planeCIGrade f g) (planeCISection f g)
    Module.finrank K (r s).range = 1 ∧
      (∀ i > s, r i = 0) ∧
      ∀ i ≤ s, ∀ x : planeCIGrade f g i, r i x ≠ 0 →
        ∃ y : planeCIGrade f g (s - i), r i x * r (s - i) y ≠ 0 := by
  let s := a + b - 2
  let I := planeCIIdeal f g
  let J : Ideal (Poly K 2) := Ideal.span {coordinateSection 2 f.val, coordinateSection 2 g.val}
  let r := reductionMap (planeCIGrade f g) (planeCISection f g)
  let F := coordinateSectionForms 2 a f
  let H := coordinateSectionForms 2 b g
  obtain ⟨htop, hv⟩ := binaryCI_hilbert_top F H ha hb hg hrel
  have hdim (i : ℕ) : Module.finrank K (r i).range = hilbertFunction K 2 J i := by
    change Module.finrank K
      (reductionMap (quotientGrade (Forms K 3) I) (Ideal.Quotient.mk I (X 0)) i).range = _
    rw [finrank_coordinateReductionMap 2 I i]
    unfold I J planeCIIdeal
    rw [coordinateSection_map_span_pair]
  change Module.finrank K (r s).range = 1 ∧ (∀ i > s, r i = 0) ∧ _
  refine ⟨(hdim s).trans htop, ?_, ?_⟩
  · intro i hi
    have hfinite : Module.Finite K (r i).range := inferInstance
    have hsub : Subsingleton (r i).range := Module.finrank_zero_iff.mp ((hdim i).trans (hv i hi))
    ext x
    exact congrArg Subtype.val (hsub.elim ⟨r i x, ⟨x, rfl⟩⟩ 0)
  · intro i hi x hx
    obtain ⟨p, rfl⟩ := quotientGradeMap_surjective (Forms K 3) I i x
    have hp : (coordinateSectionForms 2 i p).val ∉ J := by
      intro h
      apply hx
      apply (planeCIReductionEquiv f g).injective
      rw [map_zero]
      exact (planeCIReductionEquiv_reductionMap f g i p).trans
        (Ideal.Quotient.eq_zero_iff_mem.mpr h)
    obtain ⟨q, hq⟩ := binaryCI_exists_top_multiplier F H hg hrel hi
      (coordinateSectionForms 2 i p) hp
    obtain ⟨q', hq'⟩ := coordinateSectionForms_surjective 2 (s - i) q
    refine ⟨quotientGradeMap (Forms K 3) I (s - i) q', fun h => hq ?_⟩
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    have hz := congrArg (planeCIReductionEquiv f g) h
    change planeCIReductionEquiv f g
      (r i (quotientGradeMap (Forms K 3) I i p) *
        r (s - i) (quotientGradeMap (Forms K 3) I (s - i) q')) = _ at hz
    rw [map_mul, map_zero, planeCIReductionEquiv_reductionMap f g i p,
      planeCIReductionEquiv_reductionMap f g (s - i) q', ← map_mul] at hz
    exact (congrArg (fun z => Ideal.Quotient.mk J (coordinateSection 2 p.val * z.val)) hq') ▸ hz

/-- The degree-zero homogeneous chart of the plane complete intersection. -/
abbrev PlaneCIChart := Away (planeCIGrade f g) (planeCISection f g)

attribute [local instance] homogeneousAwayAlgebra

abbrev planeCIPiece (v : ℤ) : Submodule K (PlaneCIChart f g) :=
  dehomogeneousPiece (planeCIGrade f g) (planeCISection_mem f g) v

/-- At and above the binary socle degree, forms evaluate onto the whole chart. -/
theorem planeCIChart_evaluation_surjective (ha : 0 < a) (hb : 0 < b)
    (hg : coordinateSection 2 g.val ≠ 0)
    (hrel : IsRelPrime (coordinateSection 2 f.val) (coordinateSection 2 g.val))
    (t : ℕ) (ht : a + b - 2 ≤ t) :
    Function.Surjective (dehomogenize (planeCIGrade f g) (planeCISection_mem f g) t) := by
  obtain ⟨_, hv, _⟩ := planeCIReduction_top f g ha hb hg hrel
  let s := a + b - 2
  have htop : planeCIPiece f g (s : ℤ) = ⊤ :=
    dehomogeneousPiece_top _ (planeCISection_mem f g) s (fun i hi =>
      gradeStep_surjective_of_reduction_zero _ (planeCISection_mem f g) i (hv _ (by omega)))
  have hle : planeCIPiece f g (s : ℤ) ≤ planeCIPiece f g (t : ℤ) :=
    dehomogeneousPiece_mono _ (planeCISection_mem f g) (by exact_mod_cast ht)
  rw [htop] at hle
  apply LinearMap.range_eq_top.mp
  simpa only [planeCIPiece, dehomogeneousPiece_nat] using (top_unique hle)

/-- The perfect residue pairing on a plane complete-intersection chart. Its orthogonal
complements agree with the complementary levels of the degree filtration. -/
theorem planeCIChart_residue (ha : 0 < a) (hb : 0 < b)
    (hg : coordinateSection 2 g.val ≠ 0)
    (hrel : IsRelPrime (coordinateSection 2 f.val) (coordinateSection 2 g.val)) :
    let s := a + b - 2
    ∃ η : Module.Dual K (PlaneCIChart f g),
      η ≠ 0 ∧ η.ker = planeCIPiece f g ((s : ℤ) - 1) ∧
      Function.Bijective (residuePairing η) ∧
      ∀ v : ℤ, (planeCIPiece f g v).dualAnnihilator.comap (residuePairing η) =
        planeCIPiece f g ((s : ℤ) - 1 - v) := by
  let G := planeCIGrade f g
  let L := planeCISection f g
  let hL := planeCISection_mem f g
  let s := a + b - 2
  have hreg : L ∈ nonZeroDivisors (planeCIQuotient f g) :=
    coordinateSection_regular_on_pair 2 f.val g.val hg hrel
  obtain ⟨hsocle, hvanish, hperfect⟩ := planeCIReduction_top f g ha hb hg hrel
  have hsurj := planeCIChart_evaluation_surjective f g ha hb hg hrel s le_rfl
  have hcodim := (finrank_dehomogeneousPiece_quotient G hL hreg s hsurj).trans hsocle
  obtain ⟨η, hη, hker⟩ := exists_residueFunctional _ hcodim
  have hr := residuePairing_of_artinian_reduction G hL hreg s hvanish hsocle hperfect η hη hker.ge
  exact ⟨η, hη, hker, hr.2.2⟩

end PlaneCI

end FrobergFourMixed

module

public import FrobergFour.Mixed.QuotientSpecialization
public import FrobergFour.Mixed.FourVariableCases

/-! The lowered multiplication map and the retained coordinate-plane equations
are evaluated in one coefficient field. -/

@[expose] public section

noncomputable section

namespace FrobergFourMixed

open FrobergFour.Mixed Module MvPolynomial

variable {K : Type*} [Field K] {n p q s : ℕ}

attribute [local instance] MvPolynomial.gradedAlgebra

def leftFormsBlock {d : Fin p → ℕ} {e : Fin q → ℕ}
    (u : ∀ i, Forms K n (Fin.append d e i)) (i : Fin p) : Forms K n (d i) :=
  formOfDegreeEq (Fin.append_left d e i) (u (i.castAdd q))

def rightFormsBlock {d : Fin p → ℕ} {e : Fin q → ℕ}
    (u : ∀ i, Forms K n (Fin.append d e i)) (j : Fin q) : Forms K n (e j) :=
  formOfDegreeEq (Fin.append_right d e j) (u (j.natAdd p))

theorem concatForms_blocks {d : Fin p → ℕ} {e : Fin q → ℕ}
    (u : ∀ i, Forms K n (Fin.append d e i)) :
    concatForms (leftFormsBlock u) (rightFormsBlock u) = u := by
  funext i
  apply Subtype.ext
  induction i using Fin.addCases with
  | left i => rw [concatForms_val_castAdd]; rfl
  | right i => rw [concatForms_val_natAdd]; rfl

theorem coordinateSectionForms_concat {d : Fin p → ℕ} {e : Fin q → ℕ}
    (f : ∀ i, Forms K (n+1) (d i)) (g : ∀ i, Forms K (n+1) (e i)) :
    concatForms (fun i => coordinateSectionForms n _ (f i))
      (fun i => coordinateSectionForms n _ (g i)) =
    fun k => coordinateSectionForms n _ (concatForms f g k) := by
  funext k
  apply Subtype.ext
  induction k using Fin.addCases with
  | left i => rw [concatForms_val_castAdd, coordinateSectionForms_val,
      coordinateSectionForms_val, concatForms_val_castAdd]
  | right j => rw [concatForms_val_natAdd, coordinateSectionForms_val,
      coordinateSectionForms_val, concatForms_val_natAdd]

/-- Two moving blocks modulo a fixed family give the corresponding ordinary
Hilbert function in every degree, including degrees below a generator. -/
theorem finrank_quotientGrade_three_blocks {d : Fin p → ℕ} {a : Fin q → ℕ} {e : Fin s → ℕ}
    (fixed : ∀ i, Forms K n (d i)) (retained : ∀ i, Forms K n (a i))
    (moving : ∀ j, Forms K n (e j)) (v : ℕ) :
    let I := degreeIdeal K n d fixed
    let G := quotientGrade (Forms K n) I
    finrank K (quotientGrade G
      (gradedFamilyIdeal G (fun i => quotientGradeMap (Forms K n) I _ (retained i)) ⊔
       gradedFamilyIdeal G (fun j => quotientGradeMap (Forms K n) I _ (moving j))) v) =
      hilbertFunction K n (degreeIdeal K n (Fin.append (Fin.append d a) e)
        (concatForms (concatForms fixed retained) moving)) v := by
  intro I G
  let w := concatForms retained moving
  have heq :
      gradedFamilyIdeal G (fun i => quotientGradeMap (Forms K n) I _ (retained i)) ⊔
        gradedFamilyIdeal G (fun j => quotientGradeMap (Forms K n) I _ (moving j)) =
      gradedFamilyIdeal G (fun i => quotientGradeMap (Forms K n) I _ (w i)) := by
    rw [gradedFamilyIdeal_image_of_forms, gradedFamilyIdeal_image_of_forms,
      gradedFamilyIdeal_image_of_forms, degreeIdeal_concatForms, Ideal.map_sup]
  rw [heq, finrank_quotientGrade_forms_adjoin, degreeIdeal_concatForms,
    degreeIdeal_concatForms, degreeIdeal_concatForms, sup_assoc]

/-- The two active degrees of the lowered tuple can be read in the same
rational function field used to construct the plane deformation. -/
theorem finrank_generic_lowered_blocks (d : Fin p → ℕ) (a : Fin q → ℕ) (e : Fin s → ℕ)
    (n v : ℕ) :
    let D := Fin.append (Fin.append d a) e
    let F := GenericField n D
    let U := coefficientForms F n D (genericCoefficients n D)
    let kept := leftFormsBlock U
    let fixed := leftFormsBlock kept
    let retained := rightFormsBlock kept
    let moving := rightFormsBlock U
    let I := degreeIdeal F n d fixed
    let G := quotientGrade (Forms F n) I
    finrank F (quotientGrade G
      (gradedFamilyIdeal G (fun i => quotientGradeMap (Forms F n) I _ (retained i)) ⊔
       gradedFamilyIdeal G (fun j => quotientGradeMap (Forms F n) I _ (moving j))) v) =
      genericHilbertFunction n D v := by
  intro D F U kept fixed retained moving I G
  rw [finrank_quotientGrade_three_blocks fixed retained moving v]
  change hilbertFunction F n (degreeIdeal F n D
    (concatForms (concatForms (leftFormsBlock kept) (rightFormsBlock kept)) (rightFormsBlock U))) v = _
  rw [concatForms_blocks, show kept = leftFormsBlock U from rfl, concatForms_blocks]
  rfl

/-- The concrete quotient by the fixed and retained equations on the plane
has the generic ternary Hilbert function in that very same coefficient field. -/
theorem finrank_generic_retained_plane_blocks (d : Fin p → ℕ) (a : Fin q → ℕ)
    (e : Fin s → ℕ) (n v : ℕ) :
    let D := Fin.append (Fin.append d a) e
    let F := GenericField (n+1) D
    let U := coefficientForms F (n+1) D (genericCoefficients (n+1) D)
    let kept := leftFormsBlock U
    let fixed := leftFormsBlock kept
    let retained := rightFormsBlock kept
    let I := degreeIdeal F (n+1) d fixed
    let G := quotientGrade (Forms F (n+1)) I
    let L : Ideal (Poly F (n+1) ⧸ I) := Ideal.span {Ideal.Quotient.mk I (X 0)}
    let P : ℕ → Submodule F ((Poly F (n+1) ⧸ I) ⧸ L) := quotientGrade G L
    finrank F (quotientGrade (R := F) (A := (Poly F (n+1) ⧸ I) ⧸ L) P
      (coordinateReducedTailIdeal n I retained) v) =
      genericHilbertFunction n (Fin.append d a) v := by
  intro D F U kept fixed retained I G L P
  change finrank F (quotientGrade (R := F) (A := (Poly F (n+1) ⧸ I) ⧸ L)
    (quotientGrade (quotientGrade (Forms F (n+1)) I) L)
    (coordinateReducedTailIdeal n I retained) v) = _
  rw [finrank_coordinateReduction_grade_tail]
  rw [coordinateSection_map_degreeIdeal, ← degreeIdeal_concatForms, coordinateSectionForms_concat]
  change hilbertFunction F n (degreeIdeal F n (Fin.append d a)
    (fun i => coordinateSectionForms n _ (concatForms (leftFormsBlock kept) (rightFormsBlock kept) i))) v = _
  rw [concatForms_blocks]
  exact genericHilbertFunction_coordinateSection_sublist n D (Fin.append d a)
    (Fin.castAddEmb s) (Fin.append_left (Fin.append d a) e) v

end FrobergFourMixed

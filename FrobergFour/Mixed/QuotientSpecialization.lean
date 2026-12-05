module

public import FrobergFour.Mixed.PlaneNoExcess
public import FrobergFour.Mixed.ReflectionGeneric

/-! Lift a graded specialization from the complete-intersection quotient to
a tuple in the original polynomial coefficient space. -/

@[expose] public section

noncomputable section

namespace FrobergFourMixed

open FrobergFour.Mixed Module MvPolynomial

variable {K : Type*} [Field K] {n p q s : ℕ}

attribute [local instance] MvPolynomial.gradedAlgebra

theorem gradedFamilyIdeal_image_of_forms {d : Fin q → ℕ} (I : Ideal (Poly K n))
    (f : (i : Fin q) → Forms K n (d i)) :
    gradedFamilyIdeal (quotientGrade (Forms K n) I)
      (fun i => quotientGradeMap (Forms K n) I (d i) (f i)) =
        (degreeIdeal K n d f).map (Ideal.Quotient.mk I) := by
  rw [gradedFamilyIdeal, degreeIdeal, Ideal.map_span, ← Set.range_comp]
  rfl

/-- Specializing the moving blocks in the quotient by the fixed prefix gives
an upper bound on the polynomial tuple with all three blocks. -/
theorem genericHilbertFunction_le_quotient_specialization [CharZero K]
    {d : Fin p → ℕ} {e : Fin q → ℕ} {b : Fin s → ℕ} (f : (i : Fin p) → Forms K n (d i))
    (g : (i : Fin q) → quotientGrade (Forms K n) (degreeIdeal K n d f) (e i))
    (h : (j : Fin s) → quotientGrade (Forms K n) (degreeIdeal K n d f) (b j)) (t : ℕ) :
    let G := quotientGrade (Forms K n) (degreeIdeal K n d f)
    genericHilbertFunction n (Fin.append d (Fin.append e b)) t ≤
      finrank K (quotientGrade G (gradedFamilyIdeal G g ⊔ gradedFamilyIdeal G h) t) := by
  let I := degreeIdeal K n d f
  let G := quotientGrade (Forms K n) I
  choose u hu using fun i => quotientGradeMap_surjective (Forms K n) I (e i) (g i)
  choose v hv using fun i => quotientGradeMap_surjective (Forms K n) I (b i) (h i)
  let w := concatForms u v
  have hI : gradedFamilyIdeal G g ⊔ gradedFamilyIdeal G h =
      gradedFamilyIdeal G (fun i => quotientGradeMap (Forms K n) I _ (w i)) := by
    rw [gradedFamilyIdeal_image_of_forms, degreeIdeal_concatForms, Ideal.map_sup]
    have hU := gradedFamilyIdeal_image_of_forms I u
    have hV := gradedFamilyIdeal_image_of_forms I v
    simp only [hu, hv] at hU hV
    exact congrArg₂ (fun A B : Ideal (Poly K n ⧸ I) => A ⊔ B) hU hV
  change genericHilbertFunction n (Fin.append d (Fin.append e b)) t ≤
    finrank K (quotientGrade G (gradedFamilyIdeal G g ⊔ gradedFamilyIdeal G h) t)
  rw [hI, finrank_quotientGrade_forms_adjoin]
  have hk := genericHilbertFunction_le_tuple (concatForms f w) t
  rwa [degreeIdeal_concatForms] at hk

end FrobergFourMixed

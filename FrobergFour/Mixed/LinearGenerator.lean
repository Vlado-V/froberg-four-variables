module

public import FrobergFour.Mixed.CoordinateSection
public import FrobergFour.Mixed.GenericFibre
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.CharP.Algebra

/-! Elimination of a linear generator by specializing it to one coordinate. -/

@[expose] public section

noncomputable section

open scoped BigOperators

namespace FrobergFourMixed

open MvPolynomial

variable {K : Type*} [Field K]

/-- If the ideal already contains the coordinate hyperplane equation, its
section has the same Hilbert function in every degree. -/
theorem hilbertFunction_coordinateSection_of_X_mem {n : ℕ} (I : Ideal (Poly K (n + 1)))
    (hX : X 0 ∈ I) (t : ℕ) :
    hilbertFunction K (n + 1) I t =
      hilbertFunction K n (I.map (coordinateSection n).toRingHom) t := by
  let φ := quotientCoordinateSection n I
  have hinj : Function.Injective φ := by
    apply (RingHom.injective_iff_ker_eq_bot φ.toRingHom).mpr
    change RingHom.ker (quotientCoordinateSection n I) = ⊥
    rw [quotientCoordinateSection_ker, Ideal.Quotient.eq_zero_iff_mem.mpr hX]
    simp
  let E := LinearEquiv.ofBijective φ.toLinearMap ⟨hinj, quotientCoordinateSection_surjective n I⟩
  let q := formToRingQuotient K (n + 1) I t
  let p := formToRingQuotient K n (I.map (coordinateSection n).toRingHom) t
  let s := coordinateSectionForms (K := K) n t
  have hcomp : E.toLinearMap.comp q = p.comp s := rfl
  have hrange : (LinearMap.range q).map E.toLinearMap = LinearMap.range p := by
    rw [← LinearMap.range_comp, hcomp, LinearMap.range_comp,
      LinearMap.range_eq_top.mpr (coordinateSectionForms_surjective n t), Submodule.map_top]
  change Module.finrank K (LinearMap.range q) = Module.finrank K (LinearMap.range p)
  rw [← hrange, LinearEquiv.finrank_map_eq]

/-- An explicit tuple with first generator a coordinate and the remaining
equations independent of that coordinate. -/
def liftWithLinearGenerator {n r : ℕ} {d : Fin r → ℕ} (f : (i : Fin r) → Forms K n (d i))
    (i : Fin (r + 1)) : Forms K (n + 1) (Fin.cons (α := fun _ => ℕ) 1 d i) :=
  ⟨Fin.cons (α := fun _ => Poly K (n + 1)) (X 0) (fun j => rename Fin.succ (f j).val) i, by
    induction i using Fin.cases with
    | zero => exact isHomogeneous_X _ _
    | succ j => exact (f j).property.rename_isHomogeneous⟩

theorem liftWithLinearGenerator_hilbertFunction {n r : ℕ} {d : Fin r → ℕ}
    (f : (i : Fin r) → Forms K n (d i)) (t : ℕ) :
    hilbertFunction K (n + 1) (degreeIdeal K (n + 1) (Fin.cons 1 d) (liftWithLinearGenerator f)) t =
      hilbertFunction K n (degreeIdeal K n d f) t := by
  let I := degreeIdeal K (n + 1) (Fin.cons 1 d) (liftWithLinearGenerator f)
  have hx : (X 0 : Poly K (n + 1)) ∈ I := Ideal.subset_span ⟨0, rfl⟩
  have hm : I.map (coordinateSection n).toRingHom = degreeIdeal K n d f := by
    change (Ideal.span _).map _ = Ideal.span _
    rw [Ideal.map_span, ← Set.range_comp]
    apply le_antisymm
    · apply Ideal.span_le.mpr
      rintro _ ⟨i, rfl⟩
      induction i using Fin.cases with
      | zero =>
        change coordinateSection n (X 0) ∈ _
        rw [coordinateSection_X_zero]
        exact zero_mem _
      | succ j =>
        change coordinateSection n (rename Fin.succ (f j).val) ∈ _
        rw [coordinateSection_rename]
        exact Ideal.subset_span ⟨j, rfl⟩
    · apply Ideal.span_le.mpr
      rintro _ ⟨j, rfl⟩
      exact Ideal.subset_span ⟨j.succ, coordinateSection_rename n (f j).val⟩
  rw [hilbertFunction_coordinateSection_of_X_mem I hx t, hm]

theorem genericHilbertFunction_cons_one_le {n r : ℕ} (d : Fin r → ℕ) (t : ℕ) :
    genericHilbertFunction (n + 1) (Fin.cons 1 d) t ≤ genericHilbertFunction n d t := by
  let : CharZero (GenericField n d) := charZero_of_injective_algebraMap (algebraMap ℚ (GenericField n d)).injective
  let f := coefficientForms (GenericField n d) n d (genericCoefficients n d)
  exact (genericHilbertFunction_le_tuple (liftWithLinearGenerator f) t).trans_eq
    (liftWithLinearGenerator_hilbertFunction f t)

theorem predictionSeries_cons_one {n r : ℕ} (d : Fin r → ℕ) :
    predictionSeries (n + 1) (Fin.cons 1 d) = predictionSeries n d := by
  unfold predictionSeries
  rw [Fin.prod_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, pow_one]
  rw [mul_comm (1 - PowerSeries.X) _, mul_assoc]
  congr 1
  simpa only [pow_one] using
    PowerSeries.one_sub_pow_mul_invOneSubPow_val_add_eq_invOneSubPow_val ℤ n 1

/-- A ternary witness for the tail supplies the upper bound in each of the
two four-variable test degrees, and indeed in every degree. -/
theorem genericHilbertFunction_cons_one_le_prediction {n r : ℕ} (d : Fin r → ℕ)
    (t : ℕ) (ht : genericHilbertFunction n d t = predictedHilbertFunction n d t) :
    genericHilbertFunction (n + 1) (Fin.cons 1 d) t ≤
      predictedHilbertFunction (n + 1) (Fin.cons 1 d) t := by
  have hs := predictionSeries_cons_one (n := n) d
  have hc : predictionCoefficient (n + 1) (Fin.cons 1 d) = predictionCoefficient n d := by
    funext v
    rw [predictionCoefficient, hs, predictionCoefficient]
  simpa only [predictedHilbertFunction, hc] using
    (genericHilbertFunction_cons_one_le (n := n) d t).trans_eq ht

end FrobergFourMixed

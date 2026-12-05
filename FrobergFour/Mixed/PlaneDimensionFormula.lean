module

public import FrobergFour.Mixed.GenericLefschetz
public import FrobergFour.Mixed.NoPairRatio
public import FrobergFour.Mixed.SectionNumerics

/-! The numerical dimensions of the two-equation complete-intersection
quotients used in the plane argument. -/

@[expose] public section

noncomputable section

namespace FrobergFour.Mixed

open FrobergFourMixed
open scoped BigOperators

/-- The Hilbert series in two variables is the product of the two
geometric polynomials. Its coefficients count the bounded pairs. -/
theorem predictionCoefficient_two_eq_ciSectionDifference (d : Fin 2 → ℕ)
    (hd : ∀ i, 0 < d i) (u : ℕ) :
    predictionCoefficient 2 d u = (ciSectionDifference (d 0) (d 1) u : ℤ) := by
  unfold predictionCoefficient
  rw [predictionSeries_eq_geometric_product (by decide : 2 ≤ 2), Nat.sub_self,
    PowerSeries.invOneSubPow_zero, Units.val_one, mul_one, Fin.prod_univ_two,
    PowerSeries.coeff_mul, ciSectionDifference_eq_card _ _ _ (hd 0) (hd 1)]
  simp only [geometricPolynomial_coefficient]
  have hfilter :
      (Finset.antidiagonal u).filter (fun uv => uv.1 < d 0 ∧ uv.2 < d 1) =
        ((Finset.range (d 0) ×ˢ Finset.range (d 1)).filter (fun uv => uv.1 + uv.2 = u)) := by
    ext uv
    simp only [Finset.mem_filter, Finset.mem_antidiagonal, Finset.mem_product,
      Finset.mem_range]
    exact and_comm
  calc
    _ = ∑ uv ∈ Finset.antidiagonal u, if uv.1 < d 0 ∧ uv.2 < d 1 then (1 : ℤ) else 0 := by
      apply Finset.sum_congr rfl
      intro uv _
      by_cases h₀ : uv.1 < d 0 <;> by_cases h₁ : uv.2 < d 1 <;> simp [h₀, h₁]
    _ = _ := by rw [← Finset.sum_filter, hfilter, Finset.sum_const, nsmul_eq_mul, mul_one]

private theorem ciSectionDifference_zero (d : Fin 2 → ℕ) (hd : ∀ i, 0 < d i) :
    ciSectionDifference (d 0) (d 1) 0 = 1 := by
  have h := predictionCoefficient_two_eq_ciSectionDifference d hd 0
  rw [predictionCoefficient_zero 2 (by decide) d hd] at h
  exact_mod_cast h.symm

/-- The three-variable Hilbert function is the first partial sum. -/
theorem predictionCoefficient_three_eq_planeSectionHilbert (d : Fin 2 → ℕ)
    (hd : ∀ i, 0 < d i) (u : ℕ) :
    (predictionCoefficient 3 d u : ℚ) =
      planeSectionHilbert (fun i => ciSectionDifference (d 0) (d 1) i) u := by
  induction u with
  | zero =>
    rw [predictionCoefficient_zero 3 (by decide) d hd]
    simp [planeSectionHilbert, ciSectionDifference_zero d hd]
  | succ u ih =>
    rw [show predictionCoefficient 3 d (u + 1) =
      predictionCoefficient 3 d u + predictionCoefficient 2 d (u + 1)
      from predictionCoefficient_succ_var_succ 2 d u, Int.cast_add, ih,
      predictionCoefficient_two_eq_ciSectionDifference d hd]
    simp [planeSectionHilbert, Finset.sum_range_succ (n := u + 1)]

private theorem surfaceCIHilbert_succ (e : ℕ → ℚ) (u : ℕ) :
    surfaceCIHilbert e (u + 1) = surfaceCIHilbert e u + planeSectionHilbert e (u + 1) := by
  unfold surfaceCIHilbert planeSectionHilbert
  rw [Finset.sum_range_succ (n := u + 1), Finset.sum_range_succ (n := u + 1)]
  have hlast : (((u + 1 : ℕ) : ℚ) + 1 - ((u + 1 : ℕ) : ℚ)) = 1 := by ring
  rw [hlast, one_mul, ← add_assoc, ← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  push_cast
  ring

/-- The four-variable Hilbert function is the second partial sum. -/
theorem predictionCoefficient_four_eq_surfaceCIHilbert (d : Fin 2 → ℕ)
    (hd : ∀ i, 0 < d i) (u : ℕ) :
    (predictionCoefficient 4 d u : ℚ) =
      surfaceCIHilbert (fun i => ciSectionDifference (d 0) (d 1) i) u := by
  induction u with
  | zero =>
    rw [predictionCoefficient_zero 4 (by decide) d hd]
    simp [surfaceCIHilbert, ciSectionDifference_zero d hd]
  | succ u ih =>
    rw [show predictionCoefficient 4 d (u + 1) =
      predictionCoefficient 4 d u + predictionCoefficient 3 d (u + 1)
      from predictionCoefficient_succ_var_succ 3 d u, Int.cast_add, ih,
      predictionCoefficient_three_eq_planeSectionHilbert d hd, surfaceCIHilbert_succ]

theorem genericHilbertFunction_two_eq_ciSectionDifference (d : Fin 2 → ℕ)
    (hd : ∀ i, 0 < d i) (u : ℕ) :
    genericHilbertFunction 2 d u = ciSectionDifference (d 0) (d 1) u := by
  exact_mod_cast
    (genericHilbertFunction_eq_coefficient_of_le (by decide : 0 < 2) le_rfl d u).trans
      (predictionCoefficient_two_eq_ciSectionDifference d hd u)

theorem genericHilbertFunction_three_eq_planeSectionHilbert (d : Fin 2 → ℕ)
    (hd : ∀ i, 0 < d i) (u : ℕ) :
    (genericHilbertFunction 3 d u : ℚ) =
      planeSectionHilbert (fun i => ciSectionDifference (d 0) (d 1) i) u := by
  rw [← Int.cast_natCast, genericHilbertFunction_eq_coefficient_of_le
    (by decide : 0 < 3) (by decide : 2 ≤ 3)]
  exact predictionCoefficient_three_eq_planeSectionHilbert d hd u

theorem genericHilbertFunction_four_eq_surfaceCIHilbert (d : Fin 2 → ℕ)
    (hd : ∀ i, 0 < d i) (u : ℕ) :
    (genericHilbertFunction 4 d u : ℚ) =
      surfaceCIHilbert (fun i => ciSectionDifference (d 0) (d 1) i) u := by
  rw [← Int.cast_natCast, genericHilbertFunction_eq_coefficient_of_le
    (by decide : 0 < 4) (by decide : 2 ≤ 4)]
  exact predictionCoefficient_four_eq_surfaceCIHilbert d hd u

end FrobergFour.Mixed

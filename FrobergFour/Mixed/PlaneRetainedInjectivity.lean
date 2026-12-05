module

public import FrobergFour.Mixed.PlaneInductionTuple
public import FrobergFour.Mixed.TernaryTheorem
public import FrobergFour.Mixed.PruningGeneric

/-! The ternary Hilbert function gives injectivity of the retained plane
multiplication in every active degree before the retained section vanishes. -/

@[expose] public section

noncomputable section

namespace FrobergFourMixed.PlaneInductionTuple

open FrobergFourMixed FrobergFour.Mixed Module
open scoped BigOperators

variable {p m k : ℕ}

set_option maxHeartbeats 1000000 in
theorem retainedPlaneMultiplication_injective
    (d : Fin p → ℕ) (a : Fin m → ℕ) (e : Fin k → ℕ) (hp : p ≤ 3)
    (hd : ∀ i, 0 < d i) (ha : ∀ i, 0 < a i)
    {c : Fin m → ℕ} {w : ℕ} (hw : ∀ i, a i + c i = w)
    (hpairs : ∀ i j, i < j → w < a i + a j)
    (hpositive : ∀ v ≤ w, 0 < predictionCoefficient 3 (Fin.append d a) v) :
    Function.Injective (retainedPlaneMultiplication (grade d a e) (H d a e)
      (f d a e) hw) := by
  let M := retainedPlaneMultiplication (grade d a e) (H d a e) (f d a e) hw
  let _ : ∀ w, FiniteDimensional (F d a e) (sectionGrade d a e w) :=
    fun v => Module.Finite.of_surjective _ (quotientGradeMap_surjective _ (sectionIdeal d a e) v)
  have hdegrees (i : Fin (p + m)) : 0 < Fin.append d a i := by
    induction i using Fin.addCases with
    | left i => simpa only [Fin.append_left] using hd i
    | right i => simpa only [Fin.append_right] using ha i
  have hz : (finrank (F d a e) (sectionGrade d a e w ⧸ M.range) : ℤ) =
      predictionCoefficient 3 (Fin.append d a) w := by
    change (finrank (F d a e) (sectionGrade d a e w ⧸
      (retainedPlaneMultiplication (grade d a e) (H d a e) (f d a e) hw).range) : ℤ) = _
    rw [retainedCoker_finrank, Ternary.genericHilbertFunction_ternary _ hdegrees,
      prediction_eq_toNat_of_priorPositive (fun v hv => hpositive v hv.le),
      Int.toNat_of_nonneg (hpositive w le_rfl).le]
  have hc : (finrank (F d a e) (∀ i, sectionGrade d a e (c i)) : ℤ) =
      ∑ i, shiftedSequence (predictionCoefficient 3 d) (a i) w := by
    rw [Module.finrank_pi_fintype]
    push_cast
    apply Finset.sum_congr rfl
    intro i _
    rw [sectionGrade_finrank d a e hp, shiftedSequence,
      ite_eq_left (by have := hw i; omega), show w - a i = c i by have := hw i; omega]
  rw [predictionCoefficient_append_eq_sub_of_no_pairs 3 d a hpairs] at hz
  have hr := congrArg (fun x : ℕ => (x : ℤ)) M.range.finrank_quotient_add_finrank
  have hk := congrArg (fun x : ℕ => (x : ℤ)) M.finrank_range_add_finrank_ker
  rw [Int.natCast_add, hz, sectionGrade_finrank d a e hp] at hr
  rw [Int.natCast_add, hc] at hk
  have hzero : finrank (F d a e) M.ker = 0 := by omega
  exact LinearMap.ker_eq_bot.mp (Submodule.finrank_eq_zero.mp hzero)

end FrobergFourMixed.PlaneInductionTuple

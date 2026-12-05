module

public import FrobergFour.Mixed.Statement
public import Mathlib.Algebra.MvPolynomial.Rename
public import Mathlib.Data.Fin.Tuple.Sort

/-! Sorting the degrees preserves the ideal, the signed prediction, and the
rational open statement. -/

@[expose] public section

noncomputable section

open scoped BigOperators

namespace FrobergFourMixed

universe u

def coefficientIndexReindex (n : ℕ) {r s : ℕ} (d : Fin r → ℕ)
    (e : Fin s ≃ Fin r) : CoefficientIndex n (d ∘ e) ≃ CoefficientIndex n d :=
  Equiv.sigmaCongrLeft (β := fun i : Fin r => Sym (Fin n) (d i)) e

theorem predictionSeries_reindex {n r s : ℕ} (d : Fin r → ℕ) (e : Fin s ≃ Fin r) :
    predictionSeries n (d ∘ e) = predictionSeries n d := by
  unfold predictionSeries
  congr 1
  exact e.prod_comp (fun i => (1 : PowerSeries ℤ) - PowerSeries.X ^ d i)

theorem degreeIdeal_reindex {K : Type*} [Field K] {n r s : ℕ}
    (d : Fin r → ℕ) (e : Fin s ≃ Fin r) (f : (i : Fin r) → Forms K n (d i)) :
    degreeIdeal K n (d ∘ e) (fun i => f (e i)) = degreeIdeal K n d f := by
  unfold degreeIdeal
  congr 1
  ext p
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨e i, rfl⟩
  · rintro ⟨i, rfl⟩
    exact ⟨e.symm i, congrArg (fun i => (f i).val) (e.apply_symm_apply i)⟩

theorem coefficientForms_reindex {K : Type*} [Field K] {n r s : ℕ}
    (d : Fin r → ℕ) (e : Fin s ≃ Fin r) (a : CoefficientIndex n (d ∘ e) → K)
    (i : Fin s) :
    coefficientForms K n (d ∘ e) a i =
      coefficientForms K n d (a ∘ (coefficientIndexReindex n d e).symm) (e i) := by
  unfold coefficientForms
  congr 1
  funext m
  exact congrArg a ((coefficientIndexReindex n d e).symm_apply_apply ⟨i, m⟩).symm

theorem rationalGenericHilbertAll_reindex {n r s : ℕ} (d : Fin r → ℕ)
    (e : Fin s ≃ Fin r) (h : RationalGenericHilbertAll.{u} n d) :
    RationalGenericHilbertAll.{u} n (d ∘ e) := by
  obtain ⟨D, hD, hOpen⟩ := h
  let E := coefficientIndexReindex n d e
  refine ⟨MvPolynomial.rename E.symm D, ?_, ?_⟩
  · exact (map_ne_zero_iff _ (MvPolynomial.rename_injective _ E.symm.injective)).mpr hD
  intro K _ _
  obtain ⟨⟨a, ha⟩, hGeneric⟩ := hOpen K
  constructor
  · refine ⟨a ∘ E, ?_⟩
    rw [MvPolynomial.eval₂_rename]
    have hcomp : (a ∘ E) ∘ E.symm = a := by
      funext i
      exact congrArg a (E.apply_symm_apply i)
    simpa only [hcomp] using ha
  · intro b hb t
    rw [MvPolynomial.eval₂_rename] at hb
    have hforms : coefficientForms K n (d ∘ e) b =
        fun i => coefficientForms K n d (b ∘ E.symm) (e i) :=
      funext (coefficientForms_reindex d e b)
    rw [hforms, degreeIdeal_reindex]
    unfold predictedHilbertFunction predictionCoefficient
    rw [predictionSeries_reindex]
    exact hGeneric (b ∘ E.symm) hb t

/-- It suffices to prove the full statement on nondecreasing degree lists. -/
theorem mainStatement_of_monotone
    (h : ∀ (r : ℕ) (d : Fin r → ℕ), Monotone d → (∀ i, 0 < d i) →
      RationalGenericHilbertAll.{u} 4 d) : MainStatement.{u} := by
  intro r d hd
  classical
  let e := Tuple.sort d
  have hSorted := h r (d ∘ e) (Tuple.monotone_sort d) (fun i => hd (e i))
  have hOriginal := rationalGenericHilbertAll_reindex (d ∘ e) e.symm hSorted
  have he : (d ∘ e) ∘ e.symm = d := by
    funext i
    exact congrArg d (e.apply_symm_apply i)
  rwa [he] at hOriginal

end FrobergFourMixed

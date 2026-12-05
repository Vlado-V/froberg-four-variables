module

public import FrobergFour.Mixed.EarlyPairing
import Mathlib.Tactic.Ring

/-! Differentiating the coefficients of a mixed-degree generator family. -/

@[expose] public section

noncomputable section

open scoped BigOperators

namespace FrobergFourMixed.Early

open Module

variable {k K : Type*} [CommRing k] [Field K] [Algebra k K] {t r : ℕ}

def differentiatedFunctionalMap (Φ : Module.Dual K (Forms K 4 t)) :
    Derivation k K K →ₗ[K] Module.Dual K (Forms K 4 t) where
  toFun δ := differentiatedFunctional δ Φ
  map_add' δ ε := by
    apply (formsBasis K 4 t).ext
    intro i
    simp
  map_smul' a δ := by
    apply (formsBasis K 4 t).ext
    intro i
    simp

theorem differentiatedFunctionalMap_range_le (Φ : Module.Dual K (Forms K 4 t)) (d : ℕ) :
    (differentiatedFunctionalMap (k := k) Φ).range ≤ (kernelProduct Φ d).dualAnnihilator := by
  rintro _ ⟨δ, rfl⟩
  exact differentiatedFunctional_mem_annihilator δ Φ d

/-- Express evaluation of a product against a fixed multiplier basis element. -/
theorem functional_mul_basis_expansion (Φ : Module.Dual K (Forms K 4 t)) {d : ℕ}
    (f : Forms K 4 d) (j : MultiplierMonomial 4 d t) :
    Φ (multiplyForm f (multiplierBasis K 4 d t j)) =
      ∑ i, (formsBasis K 4 d).equivFun f i * (contractionMatrix Φ d) i j := by
  classical
  conv_lhs => rw [← (formsBasis K 4 d).sum_repr f]
  change contraction Φ d _ _ = _
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
    Basis.equivFun_apply, contractionMatrix, contraction_apply]

@[simp] theorem coefficientForms_coordinates {d : Fin r → ℕ}
    (a : CoefficientIndex 4 d → K) (i : Fin r) (j : Sym (Fin 4) (d i)) :
    (formsBasis K 4 (d i)).equivFun (coefficientForms K 4 d a i) j = a ⟨i, j⟩ :=
  congrFun ((formsBasis K 4 (d i)).equivFun.apply_symm_apply (fun j => a ⟨i, j⟩)) j

theorem differentiatedFunctional_mul_coefficientForms (δ : Derivation k K K)
    (Φ : Module.Dual K (Forms K 4 t)) {d : Fin r → ℕ}
    (a : CoefficientIndex 4 d → K) (i : Fin r) (j : MultiplierMonomial 4 (d i) t) :
    differentiatedFunctional δ Φ (multiplyForm (coefficientForms K 4 d a i)
        (multiplierBasis K 4 (d i) t j)) +
      Φ (multiplyForm (coefficientForms K 4 d (δ ∘ a) i) (multiplierBasis K 4 (d i) t j)) =
      δ (Φ (multiplyForm (coefficientForms K 4 d a i)
        (multiplierBasis K 4 (d i) t j))) := by
  classical
  simp only [functional_mul_basis_expansion, coefficientForms_coordinates, Function.comp_apply,
    differentiatedFunctional_contractionMatrix, Matrix.map_apply, map_sum, Derivation.leibniz,
    smul_eq_mul, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro s _
  ring

theorem multiplication_single {d : Fin r → ℕ} (f : (i : Fin r) → Forms K 4 (d i))
    (i : Fin r) (u : Multipliers K 4 (d i) t) :
    multiplication f t (Pi.single i u) = multiplyForm (f i) u := by
  apply Subtype.ext
  rw [multiplication_val]
  rw [Finset.sum_eq_single i]
  · simp [multiplyForm]
  · intro j _ hj
    simp [hj]
  · simp

/-- The derivative of a relation functional acts by the negative of each
contraction with the independently varying generator. -/
theorem differentiatedFunctional_identity (δ : Derivation k K K)
    (Φ : Module.Dual K (Forms K 4 t)) {d : Fin r → ℕ}
    (a : CoefficientIndex 4 d → K)
    (hΦ : Φ ∈ (multiplication (coefficientForms K 4 d a) t).dualMap.ker) :
    (multiplication (coefficientForms K 4 d a) t).dualMap (differentiatedFunctional δ Φ) =
      -(∑ i, (contraction Φ (d i) (coefficientForms K 4 d (δ ∘ a) i)).comp
        (LinearMap.proj i)) := by
  classical
  apply (sourceBasis K 4 d t).ext
  rintro ⟨i, j⟩
  have hz : Φ (multiplyForm (coefficientForms K 4 d a i) (multiplierBasis K 4 (d i) t j)) = 0 := by
    have h := LinearMap.congr_fun hΦ (Pi.single i (multiplierBasis K 4 (d i) t j))
    rwa [LinearMap.dualMap_apply, LinearMap.zero_apply, multiplication_single] at h
  have hd := differentiatedFunctional_mul_coefficientForms δ Φ a i j
  rw [hz, map_zero] at hd
  rw [LinearMap.dualMap_apply, sourceBasis, Pi.basis_apply, multiplication_single,
    LinearMap.neg_apply, LinearMap.sum_apply, Finset.sum_eq_single i]
  · simpa using eq_neg_iff_add_eq_zero.mpr hd
  · intro j' _ hji
    simp [hji]
  · simp

end FrobergFourMixed.Early

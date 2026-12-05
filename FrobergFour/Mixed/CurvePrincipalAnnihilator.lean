module

public import FrobergFour.Mixed.CurveMultiplicationCoordinates
public import FrobergFour.Mixed.CurveTranscendentalExtension

/-! The graded principal-annihilator argument on the parameter-extended plane curve. -/

@[expose] public section

noncomputable section

namespace FrobergFour.Mixed

open FrobergFourMixed (Forms Poly)
open Module

attribute [local instance] MvPolynomial.gradedAlgebra principalQuotientGradedAlgebra

theorem principalContractionRank_le_of_complement {F : Type*} [Field F] {a T i z : ℕ}
    (f : Forms F 3 a) (φ : Module.Dual F (principalGrade f T)) (hφ : φ ≠ 0)
    (hz : z ≤ T) (hi : i ≤ z) (hic : i ≤ T - z) :
    gradedContractionRank (principalGrade f) φ i ≤ gradedContractionRank (principalGrade f) φ z := by
  let I : Ideal (Poly F 3) := Ideal.span {f.val}
  have hI : I.IsHomogeneous (Forms F 3) := by
    apply Ideal.homogeneous_span
    intro p hp
    obtain rfl := Set.mem_singleton_iff.mp hp
    exact ⟨a, f.property⟩
  exact quotientTernaryContractionRank_le_of_complement I hI φ hφ hz hi hic

theorem finrank_principalTernaryGrade_below_degree {F : Type*} [Field F] {a u : ℕ}
    (f : Forms F 3 a) (hu : u < a) : finrank F (principalGrade f u) = (u + 2).choose 2 := by
  rw [finrank_quotientGrade_eq_of_lt_degree (Forms F 3) f hu, FrobergFourMixed.finrank_forms,
    show 3 + u - 1 = u + 2 by omega, Nat.choose_symm_add]

/-- Below the equation degree, the rank loses the ternary dimension of
the multiples of a nonzero principal annihilator. -/
theorem principalContractionRank_eq_choose_sub {F : Type*} [Field F] {a t i j : ℕ}
    (f : Forms F 3 a) [IsDomain (PrincipalFormQuotient f)] (hi : i < a) (hit : i ≤ t)
    (φ : Module.Dual F (principalGrade f t)) (Y : principalGrade f j) (hY : Y.val ≠ 0)
    (hann : ∀ D : principalGrade f i,
      D.val ∈ apolarIdeal (extendGradedFunctional (principalGrade f) φ) ↔ D.val ∈ Ideal.span {Y.val}) :
    gradedContractionRank (principalGrade f) φ i =
      (i + 2).choose 2 - if j ≤ i then (i - j + 2).choose 2 else 0 := by
  let P := principalGrade f
  change gradedContractionRank P φ i = _
  by_cases hji : j ≤ i
  · rw [gradedContractionRank, ite_eq_left hji,
      finrank_apolarContraction_eq_sub_of_principal_annihilator P φ Y hY hji hit hann]
    exact congrArg₂ (· - ·) (finrank_principalTernaryGrade_below_degree f hi)
      (finrank_principalTernaryGrade_below_degree f ((Nat.sub_le i j).trans_lt hi))
  · rw [gradedContractionRank, ite_eq_right hji, Nat.sub_zero,
      finrank_apolarContraction_eq_quotientGrade_of_annihilator_eq P φ _ hit hann]
    exact (finrank_quotientGrade_eq_of_lt_degree P Y (lt_of_not_ge hji)).trans
      (finrank_principalTernaryGrade_below_degree f hi)

section CoefficientExtension

variable {H E : Type*} [Field H] [Field E] [Algebra H E] {a : ℕ}
  (f₀ : Forms H 3 a)

local notation "f" => homogeneousCoefficientMap E 3 a f₀
local notation "CurveRing" => PrincipalFormQuotient f
local notation "G" => principalGrade f
local notation "C" => principalGradedMultiplicationCoordinates E f₀

theorem coefficientExtendedCurve_annihilator_eq_principal_of_independent_retained
    [Infinite E] [IsDomain CurveRing] [UniqueFactorizationMonoid CurveRing]
    {m t j e : ℕ} (hf₀ : f₀.val ≠ 0) (hm : 3 ≤ m) (ht : 2 * a ≤ t + 2)
    (d : Fin m → ℕ) (hd : ∀ i, d i ≤ t)
    (hsmall : ∀ i, t - d i + 3 ≤ a) (hjcof : ∀ i, j ≤ t - d i)
    (g : ∀ i, G (d i)) (hind : AlgebraicIndependent H (retainedGradedCoefficients C d g))
    (φ : Module.Dual E (G t)) (hann : ∀ i, (g i).val ∈ apolarIdeal (extendGradedFunctional G φ))
    (Y : G j) (hY₀ : Y.val ≠ 0) (hY : Y.val ∈ apolarIdeal (extendGradedFunctional G φ))
    (hmin : ∀ i < j, ∀ x : CurveRing, x ∈ G i → x ∈ apolarIdeal (extendGradedFunctional G φ) → x = 0)
    (hecof : ∃ i, e ≤ t - d i) (D : G e) :
    D.val ∈ apolarIdeal (extendGradedFunctional G φ) ↔ D.val ∈ Ideal.span {Y.val} := by
  have hf : (f).val ≠ 0 := by
    intro hz
    exact hf₀ (MvPolynomial.map_injective _ (RingHom.injective _) (hz.trans (map_zero _).symm))
  exact graded_annihilator_eq_principal_of_independent_retained G C hm ht
    (fun _ hx hx₀ => isUnit_of_mem_quotientGrade_zero (MvPolynomial.homogeneousSubmodule_zero _) hx hx₀)
    (twiceGradedFinrank_planeEquation f hf)
    (fun ψ hψ hz hi hic => principalContractionRank_le_of_complement f ψ hψ hz hi hic)
    d hd hsmall hjcof g hind φ hann Y hY₀ hY hmin hecof D

end CoefficientExtension

section ParameterCurve

variable {K σ : Type*} [Field K] [Finite σ] {a : ℕ} (c : TernaryRemainderIndex a → σ) (τ : Type*)

local notation "F" => GenericCurveParameterField K (σ := σ) τ
local notation "f" => parameterExtendedCurveForm K a c τ
local notation "CurveRing" => PrincipalFormQuotient f
local notation "G" => principalGrade f
local notation "C" => principalGradedMultiplicationCoordinates F (genericCurveForm K a c)

/-- Independent retained sections force the apolar ideal of the actual
parameter-extended curve to be principal in every retained cofactor degree. -/
theorem parameterExtendedCurve_annihilator_eq_principal_of_independent_retained
    [Infinite K] {m t j e : ℕ} (ha : 0 < a) (hm : 3 ≤ m) (ht : 2 * a ≤ t + 2)
    (d : Fin m → ℕ) (hd : ∀ i, d i ≤ t)
    (hsmall : ∀ i, t - d i + 3 ≤ a) (hjcof : ∀ i, j ≤ t - d i)
    (g : ∀ i, G (d i))
    (hind : AlgebraicIndependent (GenericCurveField K σ) (retainedGradedCoefficients C d g))
    (φ : Module.Dual F (G t)) (hann : ∀ i, (g i).val ∈ apolarIdeal (extendGradedFunctional G φ))
    (Y : G j) (hY₀ : Y.val ≠ 0) (hY : Y.val ∈ apolarIdeal (extendGradedFunctional G φ))
    (hmin : ∀ i < j, ∀ x : CurveRing, x ∈ G i → x ∈ apolarIdeal (extendGradedFunctional G φ) → x = 0)
    (hecof : ∃ i, e ≤ t - d i) (D : G e) :
    D.val ∈ apolarIdeal (extendGradedFunctional G φ) ↔ D.val ∈ Ideal.span {Y.val} := by
  obtain ⟨hD, hU⟩ := parameterExtendedCurve_domain_factorial K a c ha τ
  let _ : IsDomain CurveRing := hD
  let _ : UniqueFactorizationMonoid CurveRing := hU
  let _ : Infinite F := Infinite.of_injective (algebraMap K F) (RingHom.injective _)
  exact coefficientExtendedCurve_annihilator_eq_principal_of_independent_retained (genericCurveForm K a c)
    (genericCurveEquation_ne_zero K a c) hm ht d hd hsmall hjcof g hind φ hann Y hY₀ hY hmin hecof D

/-- In the retained cofactor range, the contraction loses the ternary
dimension of the multiples of the first homogeneous annihilator. -/
theorem parameterExtendedCurve_contractionRank_eq_choose_sub_of_principal
    {t i j : ℕ} (ha : 0 < a) (hi : i < a) (hit : i ≤ t)
    (φ : Module.Dual F (G t)) (Y : G j) (hY : Y.val ≠ 0)
    (hann : ∀ D : G i,
      D.val ∈ apolarIdeal (extendGradedFunctional G φ) ↔ D.val ∈ Ideal.span {Y.val}) :
    gradedContractionRank G φ i = (i + 2).choose 2 - if j ≤ i then (i - j + 2).choose 2 else 0 := by
  let _ : IsDomain CurveRing := (parameterExtendedCurve_domain_factorial K a c ha τ).1
  exact principalContractionRank_eq_choose_sub f hi hit φ Y hY hann

end ParameterCurve

end FrobergFour.Mixed

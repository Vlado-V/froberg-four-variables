module

public import FrobergFour.Mixed.PfaffianConormal
public import FrobergFour.Mixed.PfaffianPerturbation
public import FrobergFour.Mixed.ResiduePairing

/-! The residue of a finite point field whose complementary Hilbert dimensions add to a constant. -/

@[expose] public section

noncomputable section

namespace FrobergFour.Mixed

open FrobergFourMixed MvPolynomial Module

attribute [local instance] MvPolynomial.gradedAlgebra

variable {K E : Type*} [Field K] [Field E] [Algebra K E] {n : ℕ}

/-- Values of forms of a given degree on the normalized affine chart. -/
def affineGrade (A : Poly K n →ₐ[K] E) (v : ℤ) : Submodule K E :=
  if 0 ≤ v then (chartFormEvaluation A v.toNat).range else ⊥

@[simp] theorem affineGrade_nat (A : Poly K n →ₐ[K] E) (v : ℕ) :
    affineGrade A v = (chartFormEvaluation A v).range := by simp [affineGrade]

theorem affineGrade_multipliers (A : Poly K n →ₐ[K] E) (d s : ℕ) :
    affineGrade A ((s : ℤ) - d) = (A.toLinearMap.comp (Multipliers K n d s).subtype).range := by
  rw [LinearMap.range_comp, Submodule.range_subtype]
  by_cases h : d ≤ s
  · rw [← Int.ofNat_sub h, affineGrade_nat]
    rw [chartFormEvaluation, LinearMap.range_comp, Submodule.range_subtype, Multipliers, ite_eq_left h]
  · have hn : ¬ 0 ≤ (s : ℤ) - d := by omega
    rw [affineGrade, ite_eq_right hn, Multipliers, ite_eq_right h, Submodule.map_bot]

theorem affineGrade_mono_nat (A : Poly K n →ₐ[K] E) (l : Forms K n 1) (hl : A l.val = 1)
    {v w : ℕ} (h : v ≤ w) : affineGrade A v ≤ affineGrade A w := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [affineGrade_nat, affineGrade_nat]
  rintro x ⟨p, rfl⟩
  refine ⟨⟨p.val * l.val ^ a, ?_⟩, ?_⟩
  · simpa using p.property.mul (l.property.pow a)
  · simp [chartFormEvaluation_apply, hl]

theorem affineGrade_mul (A : Poly K n →ₐ[K] E)
    {v w : ℤ} {x y : E} (hx : x ∈ affineGrade A v) (hy : y ∈ affineGrade A w) :
    x*y ∈ affineGrade A (v+w) := by
  by_cases hv : 0 ≤ v
  · by_cases hw : 0 ≤ w
    · rw [affineGrade, ite_eq_left hv] at hx
      rw [affineGrade, ite_eq_left hw] at hy
      rw [affineGrade, ite_eq_left (add_nonneg hv hw), Int.toNat_add hv hw]
      obtain ⟨p, rfl⟩ := hx
      obtain ⟨q, rfl⟩ := hy
      exact ⟨⟨p.val*q.val, p.property.mul q.property⟩, map_mul A _ _⟩
    · have : y = 0 := by simpa [affineGrade, hw] using hy
      simp [this]
  · have : x = 0 := by simpa [affineGrade, hv] using hx
    simp [this]

private theorem exists_affineGrade_mem (A : Poly K n →ₐ[K] E) (l : Forms K n 1)
    (hl : A l.val = 1) (p : Poly K n) : ∃ v : ℕ, A p ∈ affineGrade A v := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    refine ⟨0, ?_⟩
    rw [affineGrade_nat]
    exact ⟨⟨C c, isHomogeneous_C (Fin n) c⟩, rfl⟩
  | add p q hp hq =>
    obtain ⟨v,hv⟩ := hp
    obtain ⟨w,hw⟩ := hq
    exact ⟨max v w, (map_add A p q).symm ▸ (affineGrade A (max v w : ℕ)).add_mem
      (affineGrade_mono_nat A l hl (le_max_left v w) hv)
      (affineGrade_mono_nat A l hl (le_max_right v w) hw)⟩
  | mul_X p i hp =>
    obtain ⟨v,hv⟩ := hp
    have hi : A (X i) ∈ affineGrade A (1:ℕ) := by
      rw [affineGrade_nat]
      exact ⟨⟨X i, isHomogeneous_X K i⟩, rfl⟩
    refine ⟨v+1, ?_⟩
    simpa only [map_mul, Nat.cast_add, Nat.cast_one] using affineGrade_mul A hv hi

/-- For a regular chart section, the affine filtration is measured by the homogeneous
Hilbert function of its defining ideal. -/
theorem affineGrade_finrank_of_kernel (A : Poly K n →ₐ[K] E) (Q : Ideal (Poly K n))
    (v : ℕ) (hv : ∀ p : Forms K n v, A p.val = 0 ↔ p.val ∈ Q) :
    finrank K (affineGrade A v) = hilbertFunction K n Q v := by
  rw [affineGrade_nat, hilbertFunction]
  let f := chartFormEvaluation A v
  let g := formToRingQuotient K n Q v
  have he : f.ker = g.ker := by
    ext p
    change A p.val = 0 ↔ Ideal.Quotient.mk Q p.val = 0
    rw [Ideal.Quotient.eq_zero_iff_mem]
    exact hv p
  have h₁ := f.finrank_range_add_finrank_ker
  have h₂ := g.finrank_range_add_finrank_ker
  rw [he] at h₁
  change finrank K f.range = finrank K g.range
  omega

theorem affineGrade_finrank_zero (A : Poly K n →ₐ[K] E) : finrank K (affineGrade A 0) = 1 := by
  have h₀ : 1 ≤ finrank K (chartFormEvaluation A 0).range := by
    apply Submodule.one_le_finrank_iff.mpr
    intro hbot
    have h : (1:E) ∈ (chartFormEvaluation A 0).range := ⟨⟨1, isHomogeneous_one (Fin n) K⟩, map_one A⟩
    rw [hbot, Submodule.mem_bot] at h
    exact one_ne_zero h
  have h₁ := (chartFormEvaluation A 0).finrank_range_le
  rw [finrank_forms] at h₁
  rw [← Int.ofNat_zero, affineGrade_nat]
  exact le_antisymm (show finrank K (chartFormEvaluation A 0).range ≤ 1 by simpa using h₁) h₀

variable (Q : Ideal (Poly K (n+1)))
    (φ : (Poly K n ⧸ Q.map (coordinateAtOne n).toRingHom) ≃ₐ[K] E)

/-- Normalized affine evaluations have the original Hilbert dimensions whenever the chart
coordinate is regular on the homogeneous ideal. -/
theorem coordinateChart_affineGrade_finrank
    (hQ : Q.IsHomogeneous (Forms K (n+1)))
    (hreg : ∀ p, X 0*p ∈ Q → p ∈ Q) (v : ℕ) :
    finrank K (affineGrade (polynomialChartEvaluation (coordinateAtOne n) _ φ) v) =
      hilbertFunction K (n+1) Q v := by
  apply affineGrade_finrank_of_kernel
  intro p
  rw [polynomialChartEvaluation_apply, map_eq_zero_iff _ φ.injective, Ideal.Quotient.eq_zero_iff_mem]
  exact coordinateAtOne_mem_map_iff_of_regular Q hQ hreg p

/-- A complementary-dimension identity for all integer grades identifies the entire
stable chart and gives a single residue functional for every degree. -/
theorem affineGrade_field_residue (A : Poly K n →ₐ[K] E) (hsurj : Function.Surjective A)
    (l : Forms K n 1) (hl : A l.val = 1) (s : ℕ)
    (hone : finrank K (affineGrade A 0) = 1)
    (hdim : ∀ v : ℤ, finrank K (affineGrade A v) + finrank K (affineGrade A ((s : ℤ)-v)) =
      finrank K (affineGrade A (s+1 : ℕ))) :
    (∀ t : ℕ, s < t → Function.Surjective (chartFormEvaluation A t)) ∧
    ∃ ρ : E →ₗ[K] K, ρ ≠ 0 ∧ ∀ d : ℕ, residueOrthogonal ρ (chartFormEvaluation A d).range =
      (A.toLinearMap.comp (Multipliers K n d s).subtype).range := by
  have hfinite (v : ℕ) : Module.Finite K (affineGrade A v) := by
    rw [affineGrade_nat]
    infer_instance
  have hstable {t : ℕ} (ht : s < t) : affineGrade A (s+1 : ℕ) = affineGrade A t := by
    let := hfinite t
    have hneg : affineGrade A ((s : ℤ)-t) = ⊥ := by rw [affineGrade, ite_eq_right (by omega)]
    have he := hdim t
    rw [hneg, finrank_bot, add_zero] at he
    exact Submodule.eq_of_le_of_finrank_eq (affineGrade_mono_nat A l hl ht) he.symm
  have htop : affineGrade A (s+1 : ℕ) = ⊤ := by
    apply top_unique
    intro x _
    obtain ⟨p,rfl⟩ := hsurj x
    obtain ⟨v,hv⟩ := exists_affineGrade_mem A l hl p
    by_cases h : v ≤ s+1
    · exact affineGrade_mono_nat A l hl h hv
    · rwa [hstable (show s < v by omega)]
  have hsur (t : ℕ) (h : s < t) : Function.Surjective (chartFormEvaluation A t) :=
    LinearMap.range_eq_top.mp ((affineGrade_nat A t).symm.trans ((hstable h).symm.trans htop))
  let : Module.Finite K E := Module.Finite.of_surjective _ (hsur (s+1) (Nat.lt_succ_self s))
  have htotal (v : ℤ) : finrank K (affineGrade A v) + finrank K (affineGrade A ((s : ℤ)-v)) = finrank K E := by
    exact (hdim v).trans ((congrArg (fun P : Submodule K E => finrank K P) htop).trans (finrank_top K E))
  have hprev := htotal 0
  rw [hone, sub_zero] at hprev
  have hcod := (affineGrade A (s:ℤ)).finrank_quotient_add_finrank
  obtain ⟨ρ,hρ,hker⟩ := exists_residueFunctional (affineGrade A (s:ℤ))
    (show finrank K (E ⧸ affineGrade A (s:ℤ)) = 1 by omega)
  refine ⟨hsur,ρ,hρ,fun d => ?_⟩
  rw [← affineGrade_nat, ← affineGrade_multipliers]
  have hle : affineGrade A ((s:ℤ)-d) ≤ residueOrthogonal ρ (affineGrade A d) := by
    intro x hx
    apply (mem_residueOrthogonal _ _ _).2
    intro y hy
    have hxy := affineGrade_mul A hy hx
    rw [show (d:ℤ)+((s:ℤ)-d) = s by omega, ← hker] at hxy
    exact hxy
  have height := finrank_add_finrank_residueOrthogonal ρ hρ (affineGrade A d)
  exact (Submodule.eq_of_le_of_finrank_eq hle (by have := htotal d; omega)).symm

end FrobergFour.Mixed

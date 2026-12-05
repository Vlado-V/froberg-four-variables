module

public import FrobergFour.Mixed.Apolar
public import Mathlib.LinearAlgebra.PerfectPairing.Basic
public import Mathlib.LinearAlgebra.Quotient.Bilinear
public import Mathlib.RingTheory.Ideal.Quotient.Operations

/-! The perfect pairings underlying the symmetry of the apolar Hilbert function. -/

@[expose] public section

namespace FrobergFour.Mixed

open LinearMap Module

section FinitePairing

variable {K V W : Type*} [Field K] [AddCommGroup V] [AddCommGroup W]
  [Module K V] [Module K W]

/-- The pairing induced after quotienting by the two radicals. -/
def quotientRadicalPairing (B : V →ₗ[K] W →ₗ[K] K) :
    V ⧸ B.ker →ₗ[K] W ⧸ B.flip.ker →ₗ[K] K :=
  B.liftQ₂ B.ker B.flip.ker le_rfl le_rfl

@[simp] theorem quotientRadicalPairing_mk (B : V →ₗ[K] W →ₗ[K] K) (v : V) (w : W) :
    quotientRadicalPairing B (Submodule.Quotient.mk v) (Submodule.Quotient.mk w) = B v w :=
  rfl

theorem quotientRadicalPairing_injective (B : V →ₗ[K] W →ₗ[K] K) :
    Function.Injective (quotientRadicalPairing B) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro q hq
  obtain ⟨v, rfl⟩ := B.ker.mkQ_surjective q
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, LinearMap.mem_ker]
  ext w
  simpa using LinearMap.congr_fun hq (Submodule.Quotient.mk w)

theorem quotientRadicalPairing_flip_injective (B : V →ₗ[K] W →ₗ[K] K) :
    Function.Injective (quotientRadicalPairing B).flip := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro q hq
  obtain ⟨w, rfl⟩ := B.flip.ker.mkQ_surjective q
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, LinearMap.mem_ker]
  ext v
  simpa using LinearMap.congr_fun hq (Submodule.Quotient.mk v)

theorem quotientRadicalPairing_isPerfPair [FiniteDimensional K V]
    (B : V →ₗ[K] W →ₗ[K] K) : (quotientRadicalPairing B).IsPerfPair :=
  LinearMap.IsPerfPair.of_injective (quotientRadicalPairing_injective B)
    (quotientRadicalPairing_flip_injective B)

/-- The contraction and the transposed contraction have equal rank. -/
theorem finrank_range_flip_eq [FiniteDimensional K V] (B : V →ₗ[K] W →ₗ[K] K) :
    finrank K B.flip.range = finrank K B.range := by
  let := quotientRadicalPairing_isPerfPair B
  rw [← B.flip.quotKerEquivRange.finrank_eq, ← B.quotKerEquivRange.finrank_eq]
  exact (Module.finrank_of_isPerfPair (quotientRadicalPairing B)).symm

variable {V' W' : Type*} [AddCommGroup V'] [AddCommGroup W'] [Module K V'] [Module K W']

/-- Transport the pairing to the images of maps whose kernels are its radicals. -/
noncomputable def pairingOnRanges (B : V →ₗ[K] W →ₗ[K] K)
    (f : V →ₗ[K] V') (g : W →ₗ[K] W') (hf : f.ker = B.ker) (hg : g.ker = B.flip.ker) :
    f.range →ₗ[K] g.range →ₗ[K] K :=
  (quotientRadicalPairing B).compl₁₂
    (f.quotKerEquivRange.symm.trans (Submodule.quotEquivOfEq _ _ hf))
    (g.quotKerEquivRange.symm.trans (Submodule.quotEquivOfEq _ _ hg))

@[simp] theorem pairingOnRanges_apply (B : V →ₗ[K] W →ₗ[K] K)
    (f : V →ₗ[K] V') (g : W →ₗ[K] W') (hf : f.ker = B.ker) (hg : g.ker = B.flip.ker)
    (v : V) (w : W) : pairingOnRanges B f g hf hg (f.rangeRestrict v) (g.rangeRestrict w) =
      B v w := by
  have hf' : f.quotKerEquivRange.symm (f.rangeRestrict v) = f.ker.mkQ v :=
    f.quotKerEquivRange_symm_apply_image v _
  have hg' : g.quotKerEquivRange.symm (g.rangeRestrict w) = g.ker.mkQ w :=
    g.quotKerEquivRange_symm_apply_image w _
  simp [pairingOnRanges, hf', hg', Submodule.mkQ_apply, Submodule.quotEquivOfEq_mk]

theorem pairingOnRanges_isPerfPair [FiniteDimensional K V] (B : V →ₗ[K] W →ₗ[K] K)
    (f : V →ₗ[K] V') (g : W →ₗ[K] W') (hf : f.ker = B.ker) (hg : g.ker = B.flip.ker) :
    (pairingOnRanges B f g hf hg).IsPerfPair := by
  let := quotientRadicalPairing_isPerfPair B
  unfold pairingOnRanges
  infer_instance

end FinitePairing

section GradedApolarPairings

variable {K A : Type*} [Field K] [CommRing A] [Algebra K A]

/-- The contraction between two subspaces of the algebra. -/
def apolarContraction (functional : Module.Dual K A) (U V : Submodule K A) :
    U →ₗ[K] V →ₗ[K] K :=
  (((LinearMap.llcomp K A A K) functional).comp (LinearMap.mul K A)).compl₁₂ U.subtype V.subtype

@[simp] theorem apolarContraction_apply (functional : Module.Dual K A) (U V : Submodule K A)
    (u : U) (v : V) : apolarContraction functional U V u v = functional ((u : A) * (v : A)) := rfl

variable (grade : ℕ → Submodule K A) [GradedAlgebra grade] {t : ℕ}

/-- The actual homogeneous-piece map to the apolar quotient algebra. -/
def toApolarQuotient (φ : Module.Dual K (grade t)) (i : ℕ) :
    grade i →ₗ[K] (A ⧸ apolarIdeal (extendGradedFunctional grade φ)) :=
  (Ideal.Quotient.mkₐ K (apolarIdeal (extendGradedFunctional grade φ))).toLinearMap.comp
    (grade i).subtype

theorem toApolarQuotient_ker (φ : Module.Dual K (grade t)) {i : ℕ} (hi : i ≤ t) :
    (toApolarQuotient grade φ i).ker =
      (apolarContraction (extendGradedFunctional grade φ) (grade i) (grade (t - i))).ker := by
  ext u
  simp only [LinearMap.mem_ker]
  change (Ideal.Quotient.mk _ (u : A) = 0) ↔ _
  rw [Ideal.Quotient.eq_zero_iff_mem, mem_gradedApolarIdeal_iff grade φ u.property hi]
  simp [LinearMap.ext_iff]

theorem toApolarQuotient_ker_flip (φ : Module.Dual K (grade t)) {i : ℕ} (hi : i ≤ t) :
    (toApolarQuotient grade φ (t - i)).ker =
      (apolarContraction (extendGradedFunctional grade φ) (grade i) (grade (t - i))).flip.ker := by
  ext u
  simp only [LinearMap.mem_ker]
  change (Ideal.Quotient.mk _ (u : A) = 0) ↔ _
  rw [Ideal.Quotient.eq_zero_iff_mem]
  have hm := mem_gradedApolarIdeal_iff grade φ u.property (Nat.sub_le t i)
  rw [show t - (t - i) = i by omega] at hm
  simp [hm, LinearMap.ext_iff, mul_comm]

/-- The induced multiplication pairing between complementary components of
the apolar quotient. -/
noncomputable def apolarQuotientPairing (φ : Module.Dual K (grade t)) {i : ℕ} (hi : i ≤ t) :
    (toApolarQuotient grade φ i).range →ₗ[K] (toApolarQuotient grade φ (t - i)).range →ₗ[K] K :=
  pairingOnRanges (apolarContraction (extendGradedFunctional grade φ) (grade i) (grade (t - i)))
    (toApolarQuotient grade φ i) (toApolarQuotient grade φ (t - i))
    (toApolarQuotient_ker grade φ hi) (toApolarQuotient_ker_flip grade φ hi)

@[simp] theorem apolarQuotientPairing_apply (φ : Module.Dual K (grade t)) {i : ℕ} (hi : i ≤ t)
    (u : grade i) (v : grade (t - i)) :
    apolarQuotientPairing grade φ hi ((toApolarQuotient grade φ i).rangeRestrict u)
      ((toApolarQuotient grade φ (t - i)).rangeRestrict v) =
      extendGradedFunctional grade φ ((u : A) * (v : A)) := by
  simp [apolarQuotientPairing]

theorem apolarQuotientPairing_isPerfPair (φ : Module.Dual K (grade t)) {i : ℕ}
    [FiniteDimensional K (grade i)] (hi : i ≤ t) : (apolarQuotientPairing grade φ hi).IsPerfPair :=
  pairingOnRanges_isPerfPair _ _ _ _ _

theorem finrank_toApolarQuotient_eq_contraction (φ : Module.Dual K (grade t)) {i : ℕ}
    (hi : i ≤ t) : finrank K (toApolarQuotient grade φ i).range =
      finrank K (apolarContraction (extendGradedFunctional grade φ) (grade i) (grade (t - i))).range := by
  let B := apolarContraction (extendGradedFunctional grade φ) (grade i) (grade (t - i))
  change _ = finrank K B.range
  rw [← (toApolarQuotient grade φ i).quotKerEquivRange.finrank_eq,
    ← B.quotKerEquivRange.finrank_eq, toApolarQuotient_ker grade φ hi]

/-- The Hilbert function of the apolar quotient is symmetric. -/
theorem finrank_toApolarQuotient_symm (φ : Module.Dual K (grade t)) {i : ℕ}
    [FiniteDimensional K (grade i)] (hi : i ≤ t) :
    finrank K (toApolarQuotient grade φ i).range = finrank K (toApolarQuotient grade φ (t - i)).range := by
  let := apolarQuotientPairing_isPerfPair grade φ hi
  exact Module.finrank_of_isPerfPair (apolarQuotientPairing grade φ hi)

end GradedApolarPairings

end FrobergFour.Mixed

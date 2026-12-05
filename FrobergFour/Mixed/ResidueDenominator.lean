module

public import Mathlib.RingTheory.Artinian.Module
public import Mathlib.RingTheory.GradedAlgebra.HomogeneousLocalization
public import Mathlib.RingTheory.UniqueFactorizationDomain.Basic

/-! The residual equation is a unit on the dehomogenized divisor of the
first equation when the two equations are relatively prime in a UFD. -/

@[expose] public section

namespace FrobergFour.Mixed

open scoped nonZeroDivisors

/-- Dividing by a relatively prime second element cannot introduce a zero
divisor modulo a principal ideal. -/
theorem quotient_mk_mem_nonZeroDivisors_of_isRelPrime
    {A : Type*} [CommRing A] [IsDomain A] [UniqueFactorizationMonoid A]
    {x y : A} (hxy : IsRelPrime x y) :
    Ideal.Quotient.mk (Ideal.span {x}) y ∈ (A ⧸ Ideal.span {x})⁰ := by
  rw [mem_nonZeroDivisors_iff_left]
  intro z hz
  obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective z
  rw [← map_mul, Ideal.Quotient.eq_zero_iff_dvd] at hz
  rw [Ideal.Quotient.eq_zero_iff_dvd]
  exact hxy.dvd_of_dvd_mul_left hz

/-- A homogeneous non-zero-divisor becomes a unit in an Artinian degree-zero
localization after dividing by a denominator of the same degree. -/
theorem homogeneousLocalization_isUnit_mk_of_mem_nonZeroDivisors
    {B S ι : Type*} [CommRing B] [SetLike S B] [AddSubgroupClass S B]
    [DecidableEq ι] [AddCommMonoid ι]
    (grade : ι → S) [GradedRing grade] {L b : B} {d : ι}
    (hL : L ∈ grade d) (n : ℕ) (hb : b ∈ grade (n • d))
    (hreg : b ∈ B⁰) [IsArtinianRing (HomogeneousLocalization.Away grade L)] :
    IsUnit (HomogeneousLocalization.Away.mk grade hL n b hb) := by
  open HomogeneousLocalization in
  apply IsArtinianRing.isUnit_of_mem_nonZeroDivisors
  rw [mem_nonZeroDivisors_iff_left]
  intro z hzero
  apply val_injective (Submonoid.powers L)
  rw [val_zero]
  let T := Localization.Away L
  have hreg' : algebraMap B T b ∈ T⁰ :=
    IsLocalization.nonZeroDivisors_le_comap (M := Submonoid.powers L) (S := T) hreg
  apply (mem_nonZeroDivisors_iff_left.mp hreg') z.val
  let denom : Submonoid.powers L := ⟨L ^ n, ⟨n, rfl⟩⟩
  have h := congrArg (fun w : T => algebraMap B T denom * w) (congrArg val hzero)
  simp only [val_mul, val_zero, Away.val_mk, mul_zero, ← mul_assoc] at h
  rw [Localization.mk_eq_mk'_apply, IsLocalization.mk'_spec'] at h
  exact h

end FrobergFour.Mixed

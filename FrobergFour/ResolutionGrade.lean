module

public import Mathlib.RingTheory.Depth.Rees

/-!
# Regular sequences in ideals with the same radical

This is the existing mathlib Rees theorem applied to the quotient of the
ring by another ideal. It supplies actual regular sequences in powers of an
ideal, without assuming a depth or Cohen--Macaulay theorem.
-/

@[expose] public section

noncomputable section

namespace FrobergFour.Resolution

open RingTheory.Sequence
open scoped Pointwise

universe u
variable {R : Type u} [CommRing R] [IsNoetherianRing R]

/-- A regular sequence in `I` yields a regular sequence of the same length
in `J` when `I ≤ radical J`; both ideals are required to be proper. -/
theorem exists_regularSequence_of_le_radical {I J : Ideal R}
    (hI : I ≠ ⊤) (hJ : J ≠ ⊤) (hIJ : I ≤ J.radical)
    (rs : List R) (hmem : ∀ r ∈ rs, r ∈ I) (hreg : IsRegular R rs) :
    ∃ ts : List R, ts.length = rs.length ∧
      (∀ t ∈ ts, t ∈ J) ∧ IsRegular R ts := by
  let M : ModuleCat.{u} R := ModuleCat.of R R
  let N : ModuleCat.{u} R := ModuleCat.of R (R ⧸ J)
  have hIlt : I • (⊤ : Submodule R M) < ⊤ := by
    change I • (⊤ : Ideal R) < ⊤
    rw [Ideal.smul_eq_mul, Ideal.mul_top]
    exact lt_top_iff_ne_top.mpr hI
  have hJlt : J • (⊤ : Submodule R M) < ⊤ := by
    change J • (⊤ : Ideal R) < ⊤
    rw [Ideal.smul_eq_mul, Ideal.mul_top]
    exact lt_top_iff_ne_top.mpr hJ
  have hNsupp : Module.support R N = PrimeSpectrum.zeroLocus J := by
    rw [Module.support_eq_zeroLocus]
    change PrimeSpectrum.zeroLocus (↑(Module.annihilator R (R ⧸ J)) : Set R) = _
    rw [Ideal.annihilator_quotient]
  have hNsuppI : Module.support R N ⊆ PrimeSpectrum.zeroLocus I := by
    rw [hNsupp, PrimeSpectrum.zeroLocus_subset_zeroLocus_iff]
    exact hIJ
  have hExt := ModuleCat.subsingleton_ext_of_exists_isRegular
    I N hNsuppI M hIlt rs hmem hreg
  exact ModuleCat.exists_isRegular_of_exists_subsingleton_ext
    J rs.length M hJlt N hNsupp hExt

/-- Every positive ideal power contains a regular sequence of the same
length as any regular sequence in the original proper ideal. -/
theorem exists_regularSequence_in_pow {I : Ideal R} (hI : I ≠ ⊤)
    (rs : List R) (hmem : ∀ r ∈ rs, r ∈ I) (hreg : IsRegular R rs)
    {k : ℕ} (hk : k ≠ 0) :
    ∃ ts : List R, ts.length = rs.length ∧
      (∀ t ∈ ts, t ∈ I ^ k) ∧ IsRegular R ts := by
  apply exists_regularSequence_of_le_radical hI
    (ne_top_of_le_ne_top hI (Ideal.pow_le_self hk)) ?_ rs hmem hreg
  rw [Ideal.radical_pow I hk]
  exact Ideal.le_radical

end FrobergFour.Resolution

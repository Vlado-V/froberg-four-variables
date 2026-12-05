module

public import FrobergFour.Mixed.QuotientGrading
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! Hilbert functions after quotienting by one homogeneous nonzerodivisor. -/

@[expose] public section

noncomputable section

namespace FrobergFour.Mixed

section SignedDimension

variable {R V : Type*} [Semiring R] [AddCommMonoid V] [Module R V]
  (pieces : ℕ → Submodule R V)

/-- Twice the Hilbert function, extended by zero to negative degrees. -/
def twiceGradedFinrank (v : ℤ) : ℤ :=
  if 0 ≤ v then 2 * (Module.finrank R (pieces v.toNat) : ℤ) else 0

theorem twiceGradedFinrank_of_nat (v : ℕ) :
    twiceGradedFinrank pieces (v : ℤ) = 2 * (Module.finrank R (pieces v) : ℤ) := by
  simp [twiceGradedFinrank]

end SignedDimension

variable {K A : Type*} [Field K] [CommRing A] [Algebra K A]
  (grade : ℕ → Submodule K A) [GradedAlgebra grade]

/-- Multiplication by the equation in the source and target degrees. -/
def gradedPrincipalMultiplication {d t : ℕ} (f : grade d) (hdt : d ≤ t) :
    grade (t - d) →ₗ[K] grade t :=
  ((LinearMap.mul K A f.val).comp (grade (t - d)).subtype).codRestrict (grade t)
    (fun p ↦ by
      have hprod := SetLike.GradedMul.mul_mem f.property p.property
      rwa [show d + (t - d) = t by omega] at hprod)

private theorem coe_eq_mul_decompose_of_mem_span {d t : ℕ} (f : grade d) (hdt : d ≤ t)
    (p : grade t) (hp : p.val ∈ Ideal.span {f.val}) :
    f.val * (DirectSum.decompose grade (Ideal.mem_span_singleton.mp hp).choose (t - d)).val =
      p.val := by
  have heq : p.val = f.val * (Ideal.mem_span_singleton.mp hp).choose :=
    (Ideal.mem_span_singleton.mp hp).choose_spec
  rw [← DirectSum.coe_decompose_mul_of_left_mem_of_le grade f.property hdt, ← heq]
  exact DirectSum.decompose_of_mem_same grade p.property

/-- The ideal's homogeneous piece consists exactly of the multiples of the
defining equation from the appropriate source degree. -/
theorem gradedPrincipalMultiplication_range {d t : ℕ} (f : grade d) (hdt : d ≤ t) :
    (gradedPrincipalMultiplication grade f hdt).range =
      (quotientGradeMap grade (Ideal.span {f.val}) t).ker := by
  ext p
  constructor
  · rintro ⟨u, rfl⟩
    rw [LinearMap.mem_ker]
    apply Subtype.ext
    change Ideal.Quotient.mk (Ideal.span {f.val}) (f.val * u.val) = 0
    exact Ideal.Quotient.eq_zero_iff_mem.mpr
      (Ideal.mem_span_singleton.mpr ⟨u.val, rfl⟩)
  · intro hp
    rw [LinearMap.mem_ker] at hp
    have hp' : p.val ∈ Ideal.span {f.val} :=
      Ideal.Quotient.eq_zero_iff_mem.mp (congrArg Subtype.val hp)
    exact ⟨DirectSum.decompose grade (Ideal.mem_span_singleton.mp hp').choose (t - d),
      Subtype.ext (coe_eq_mul_decompose_of_mem_span grade f hdt p hp')⟩

/-- Below the degree of the equation the quotient map on pieces is injective. -/
theorem quotientGradeMap_injective_of_lt_degree {d t : ℕ} (f : grade d) (htd : t < d) :
    Function.Injective (quotientGradeMap grade (Ideal.span {f.val}) t) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro p hp
  have hp' : p.val ∈ Ideal.span {f.val} :=
    Ideal.Quotient.eq_zero_iff_mem.mp (congrArg Subtype.val hp)
  obtain ⟨u, hu⟩ := Ideal.mem_span_singleton.mp hp'
  apply Subtype.ext
  change p.val = 0
  rw [← DirectSum.decompose_of_mem_same grade p.property, hu]
  exact DirectSum.coe_decompose_mul_of_left_mem_of_not_le grade f.property (Nat.not_le.mpr htd)

/-- A homogeneous nonzerodivisor subtracts the whole shifted source
dimension in the quotient. -/
theorem finrank_quotientGrade_add_finrank_of_regular {d t : ℕ}
    [FiniteDimensional K (grade t)] (f : grade d) (hf : f.val ∈ nonZeroDivisors A) (hdt : d ≤ t) :
    Module.finrank K (quotientGrade grade (Ideal.span {f.val}) t) +
      Module.finrank K (grade (t - d)) = Module.finrank K (grade t) := by
  have hm : Function.Injective (gradedPrincipalMultiplication grade f hdt) := by
    intro p q h
    apply Subtype.ext
    apply sub_eq_zero.mp
    apply (mem_nonZeroDivisors_iff_left.mp hf)
    rw [mul_sub, sub_eq_zero]
    exact congrArg Subtype.val h
  have h := (quotientGradeMap grade (Ideal.span {f.val}) t).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (quotientGradeMap_surjective grade _ _),
    finrank_top, ← gradedPrincipalMultiplication_range grade f hdt,
    LinearMap.finrank_range_of_inj hm] at h
  exact h

/-- A nonzero homogeneous equation in a domain is a special case. -/
theorem finrank_quotientGrade_add_finrank [IsDomain A] {d t : ℕ}
    [FiniteDimensional K (grade t)] (f : grade d) (hf : f.val ≠ 0) (hdt : d ≤ t) :
    Module.finrank K (quotientGrade grade (Ideal.span {f.val}) t) +
      Module.finrank K (grade (t - d)) = Module.finrank K (grade t) :=
  finrank_quotientGrade_add_finrank_of_regular grade f
    (mem_nonZeroDivisors_of_ne_zero hf) hdt

/-- Taking a quotient by a higher-degree equation leaves the current dimension unchanged. -/
theorem finrank_quotientGrade_eq_of_lt_degree {d t : ℕ} (f : grade d) (htd : t < d) :
    Module.finrank K (quotientGrade grade (Ideal.span {f.val}) t) =
      Module.finrank K (grade t) := by
  have h := LinearMap.finrank_range_of_inj (quotientGradeMap_injective_of_lt_degree grade f htd)
  rwa [LinearMap.range_eq_top.mpr (quotientGradeMap_surjective grade _ _),
    finrank_top] at h

/-- Each quotient by a homogeneous nonzerodivisor takes the signed finite
difference of the Hilbert function. -/
theorem twiceGradedFinrank_principalQuotient
    [∀ v, FiniteDimensional K (grade v)] {d : ℕ} (f : grade d)
    (hf : f.val ∈ nonZeroDivisors A) (v : ℤ) :
    twiceGradedFinrank (quotientGrade grade (Ideal.span {f.val})) v =
      twiceGradedFinrank grade v - twiceGradedFinrank grade (v - d) := by
  by_cases hv : 0 ≤ v
  · by_cases h : (d : ℤ) ≤ v
    · have hn : d ≤ v.toNat := by omega
      have htd : (v - (d : ℤ)).toNat = v.toNat - d := by omega
      have hex := finrank_quotientGrade_add_finrank_of_regular grade f hf hn
      rw [← htd] at hex
      have hcast := congrArg (fun n : ℕ ↦ (n : ℤ)) hex
      simp only [Nat.cast_add] at hcast
      simp only [twiceGradedFinrank, ite_eq_left hv,
        ite_eq_left (show 0 ≤ v - (d : ℤ) by omega)]
      omega
    · have hn : v.toNat < d := by omega
      have hex := finrank_quotientGrade_eq_of_lt_degree grade f hn
      simp only [twiceGradedFinrank, ite_eq_left hv,
        ite_eq_right (show ¬ 0 ≤ v - (d : ℤ) by omega), hex, sub_zero]
  · simp only [twiceGradedFinrank, ite_eq_right hv,
      ite_eq_right (show ¬ 0 ≤ v - (d : ℤ) by omega), sub_zero]

end FrobergFour.Mixed

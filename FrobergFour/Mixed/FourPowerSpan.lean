module

public import FrobergFour.Mixed.LefschetzAdjoin
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic

/-! The four powers used on the plane in the odd part of Lemma B.3. -/

@[expose] public section

noncomputable section

namespace FrobergFourMixed.FourPowerSpan

open MvPolynomial Module MonomialCI
open scoped BigOperators

theorem standard_four_powers_span (K : Type*) [Field K] [CharZero K]
    (d : Fin 3 → ℕ) (k t : ℕ) (hd : ∀ i, 1 ≤ d i)
    (hs : (∑ i, d i) + k ≤ 2 * t + 2) :
    ∀ f : Forms K 3 t, f.val ∈ Ideal.span {linearSum K 3 ^ k} ⊔ ideal K d := by
  have htop : topDegree d + 3 = ∑ i, d i := by
    simp only [topDegree, Fin.sum_univ_three]
    have h₀ := hd 0
    have h₁ := hd 1
    have h₂ := hd 2
    omega
  apply (hilbertFunction_eq_zero_iff (Ideal.span {linearSum K 3 ^ k} ⊔ ideal K d) t).mp
  rw [hilbertFunction_adjoin_linearSumPower K d hd]
  by_cases hkt : k ≤ t
  · rw [ite_eq_left hkt]
    apply Nat.sub_eq_zero_of_le
    have hsurj := powerMap_surjective K d hd (t - k) k (by omega)
    have hle := LinearMap.finrank_le_finrank_of_surjective hsurj
    rwa [Nat.sub_add_cancel hkt] at hle
  · rw [ite_eq_right hkt]
    change finrank K (DegreePiece K d t) = 0
    have hz : ∀ v : DegreePiece K d t, v = 0 :=
      degreePiece_zero_of_top_lt K d t (by omega)
    let : Subsingleton (DegreePiece K d t) := ⟨fun v w => (hz v).trans (hz w).symm⟩
    exact finrank_zero_of_subsingleton

/-- The four repeated directions of a binary quadratic evaluated at its
coordinate points and at [1:1], [1:−1]. -/
def binaryQuadraticDirections (K : Type*) [Field K] (i : Fin 4) : Poly K 3 :=
  ![X 0, X 2, X 0 + X 1 + X 2, X 0 - X 1 + X 2] i

theorem binaryQuadraticDirections_homogeneous (K : Type*) [Field K] (i : Fin 4) :
    (binaryQuadraticDirections K i).IsHomogeneous 1 := by
  fin_cases i
  · exact isHomogeneous_X K 0
  · exact isHomogeneous_X K 2
  · exact ((isHomogeneous_X K 0).add (isHomogeneous_X K 1)).add (isHomogeneous_X K 2)
  · exact ((isHomogeneous_X K 0).sub (isHomogeneous_X K 1)).add (isHomogeneous_X K 2)

private def fromStandard (K : Type*) [Field K] : Poly K 3 →ₐ[K] Poly K 3 :=
  aeval ![X 0, X 2, -C ((2 : K)⁻¹) * (X 0 + X 1 + X 2)]

private def toStandardCoordinates (K : Type*) [Field K] (i : Fin 3) : Poly K 3 :=
  ![X 0, -(X 0 + X 1 + C (2 : K) * X 2), X 1] i

private def toStandard (K : Type*) [Field K] : Poly K 3 →ₐ[K] Poly K 3 :=
  aeval (toStandardCoordinates K)

private theorem toStandardCoordinates_homogeneous (K : Type*) [Field K] (i : Fin 3) :
    (toStandardCoordinates K i).IsHomogeneous 1 := by
  fin_cases i
  · exact isHomogeneous_X K 0
  · exact (((isHomogeneous_X K 0).add (isHomogeneous_X K 1)).add
      ((isHomogeneous_X K 2).C_mul 2)).neg
  · exact isHomogeneous_X K 1

private theorem two_mul_C_inv_two (K : Type*) [Field K] [CharZero K] :
    C (2 : K) * C ((2 : K)⁻¹) = (1 : Poly K 3) := by
  rw [← C_mul, mul_inv_cancel₀ (by norm_num), C_1]

private theorem fromStandard_toStandard (K : Type*) [Field K] [CharZero K] (f : Poly K 3) :
    fromStandard K (toStandard K f) = f := by
  have heq : (fromStandard K).comp (toStandard K) = AlgHom.id K (Poly K 3) := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i
    · simp [fromStandard, toStandard, toStandardCoordinates]
    · simp only [AlgHom.comp_apply, toStandard, toStandardCoordinates, aeval_X]
      change fromStandard K (-(X 0 + X 1 + C (2 : K) * X 2)) = X 1
      simp [fromStandard]
      have htwo := two_mul_C_inv_two K
      linear_combination (X 0 + X 1 + X 2) * htwo
    · simp [fromStandard, toStandard, toStandardCoordinates]
  exact DFunLike.congr_fun heq f

private theorem fromStandard_linearSum (K : Type*) [Field K] [CharZero K] :
    fromStandard K (linearSum K 3) = C ((2 : K)⁻¹) * binaryQuadraticDirections K 3 := by
  have htwo : (2 : Poly K 3) * C ((2 : K)⁻¹) = 1 := by
    have hC : C (2 : K) = (2 : Poly K 3) := map_ofNat C 2
    rw [← hC]
    exact two_mul_C_inv_two K
  simp [linearSum, Fin.sum_univ_three, fromStandard, binaryQuadraticDirections]
  linear_combination -(X 0 + X 2) * htwo

/-- Four powers of the explicit quadratic evaluation directions span the
entire degree t under the bound used in the raising step of B.3. -/
theorem binary_quadratic_four_powers_span (K : Type*) [Field K] [CharZero K]
    (e : Fin 4 → ℕ) (t : ℕ) (he : ∀ i, 1 ≤ e i)
    (hs : (∑ i, e i) ≤ 2 * t + 2) :
    ∀ f : Forms K 3 t, f.val ∈
      Ideal.span (Set.range (fun i => binaryQuadraticDirections K i ^ e i)) := by
  let d : Fin 3 → ℕ := fun i => e i.castSucc
  let k := e 3
  let J := Ideal.span (Set.range (fun i => binaryQuadraticDirections K i ^ e i))
  have hsum : (∑ i, d i) + k ≤ 2 * t + 2 := by
    simpa [d, k, Fin.sum_univ_three, Fin.sum_univ_four] using hs
  have hle : Ideal.span {linearSum K 3 ^ k} ⊔ ideal K d ≤
      J.comap (fromStandard K).toRingHom := by
    apply sup_le
    · apply Ideal.span_le.mpr
      intro f hf
      obtain rfl := Set.mem_singleton_iff.mp hf
      change fromStandard K (linearSum K 3 ^ k) ∈ J
      rw [map_pow, fromStandard_linearSum, mul_pow]
      exact J.mul_mem_left _ (Ideal.subset_span ⟨3, rfl⟩)
    · apply Ideal.span_le.mpr
      rintro f ⟨i, rfl⟩
      change fromStandard K ((X i) ^ d i) ∈ J
      rw [map_pow]
      fin_cases i
      · apply Ideal.subset_span
        refine ⟨0, ?_⟩
        simp [fromStandard, binaryQuadraticDirections, d]
      · apply Ideal.subset_span
        refine ⟨1, ?_⟩
        simp [fromStandard, binaryQuadraticDirections, d]
      · have hh : fromStandard K (X (2 : Fin 3)) =
            -C ((2 : K)⁻¹) * binaryQuadraticDirections K 2 := by
          simp [fromStandard, binaryQuadraticDirections]
        change fromStandard K (X (2 : Fin 3)) ^ d 2 ∈ J
        rw [hh, mul_pow]
        exact J.mul_mem_left _ (Ideal.subset_span ⟨2, rfl⟩)
  intro f
  let p : Forms K 3 t := ⟨toStandard K f.val, by
    change (toStandard K f.val).IsHomogeneous t
    simpa only [toStandard, one_mul] using f.property.aeval
      (toStandardCoordinates K) (toStandardCoordinates_homogeneous K)⟩
  have hp := standard_four_powers_span K d k t (fun i => he i.castSucc) hsum p
  have hq : fromStandard K (toStandard K f.val) ∈ J := hle hp
  rwa [fromStandard_toStandard] at hq

end FrobergFourMixed.FourPowerSpan

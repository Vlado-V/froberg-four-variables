module

public import FrobergFour.Mixed.PfaffianGeometryExact
public import Mathlib.Tactic.LinearCombination

/-! A homogeneous product relation on retained Pfaffians is represented by a
skew tensor supported on the retained coordinates. This is the square
resolution step in the evaluation-kernel argument of Lemma B.1. -/

@[expose] public section

noncomputable section

open scoped BigOperators Matrix

namespace FrobergFourMixed

open FrobergFour.Pfaffian FrobergFour.PfaffianResolution FrobergFour.Resolution
open MvPolynomial Matrix RingTheory.Sequence

variable {K I : Type*} [Field K] {n : ℕ}

private theorem multipliers_add_shift {a b : ℕ} (s : ℕ) {p : Poly K n}
    (hp : p ∈ Multipliers K n a b) : p ∈ Multipliers K n (s + a) (s + b) := by
  simpa only [Multipliers, Nat.add_le_add_iff_left, Nat.add_sub_add_left] using hp

private theorem product_transpose {R : Type*} [CommRing R] [Fintype I]
    (p : I → R) (Y : Matrix I I R) : p ⬝ᵥ (Yᵀ *ᵥ p) = p ⬝ᵥ (Y *ᵥ p) := by
  simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

variable [Fintype I]

/-- Restrict a matrix of polynomial coefficients to the indicated
coefficient degree in each position. -/
def tensorProjection (s : I → I → ℕ) (q : ℕ) (Y : Matrix I I (Poly K n)) :
    Matrix I I (Poly K n) :=
  fun i j => (projectMultiplier (s i j) q (Y i j)).val

private theorem tensorProjection_mul_skew {e : I → ℕ} {θ q : ℕ}
    {M : Matrix I I (Poly K n)} (hM : MatrixHasShifts M e (fun i => θ - e i))
    (hSkew : Mᵀ = -M) (Y : Matrix I I (Poly K n)) :
    tensorProjection (fun i j => e i + e j) q (Y * M) =
      tensorProjection (fun i j => e i + (θ - e j)) q Y * M := by
  apply Matrix.ext
  intro i j
  have hTranspose : MatrixHasShifts Mᵀ (fun j => e i + e j)
      (fun j => e i + (θ - e j)) := by
    intro j k
    rw [hSkew, Matrix.neg_apply]
    exact Submodule.neg_mem _ (multipliers_add_shift (e i) (hM j k))
  have h := projectMultiplier_mulVec hTranspose q (fun j => Y i j) j
  simpa only [tensorProjection, Matrix.mul_apply, Matrix.mulVec, dotProduct,
    Matrix.transpose_apply, mul_comm (M _ _)] using h

/-- Over the homogeneous square resolution, a product relation with
retained rows has a skew representative with the same retained support
and the same vector of coefficients of the Pfaffians. -/
theorem retained_product_relation_is_skew
    [CharZero K] (d : ℕ)
    (M : Matrix (OddIndex (d+1)) (OddIndex (d+1)) (Poly K n))
    (hSkew : ∀ i j, M i j = -M j i)
    (e : OddIndex (d+1) → ℕ) (θ q : ℕ)
    (hM : MatrixHasShifts M e (fun i => θ - e i))
    {a b c a' b' c' : Poly K n}
    (hreg : IsWeaklyRegular (Poly K n) [a,b,c])
    (ha : a ∈ maximalPfaffianIdeal (Poly K n) (d+1) M)
    (hb : b ∈ maximalPfaffianIdeal (Poly K n) (d+1) M)
    (hc : c ∈ maximalPfaffianIdeal (Poly K n) (d+1) M)
    (hreg' : IsWeaklyRegular (Poly K n) [a',b',c'])
    (ha' : a' ∈ (maximalPfaffianIdeal (Poly K n) (d+1) M)^2)
    (hb' : b' ∈ (maximalPfaffianIdeal (Poly K n) (d+1) M)^2)
    (hc' : c' ∈ (maximalPfaffianIdeal (Poly K n) (d+1) M)^2)
    (T : Set (OddIndex (d+1)))
    (hTooSmall : ∀ i ∈ T, ∀ j, q < e i + (θ - e j))
    (Y : Matrix (OddIndex (d+1)) (OddIndex (d+1)) (Poly K n))
    (hDegree : ∀ i j, Y i j ∈ Multipliers K n (e i + e j) q)
    (hSupport : ∀ i ∈ T, ∀ j, Y i j = 0)
    (hZero : let p := signedMaximalPfaffians (Poly K n) (d+1) M
      p ⬝ᵥ (Y *ᵥ p) = 0) :
    ∃ Z : Matrix (OddIndex (d+1)) (OddIndex (d+1)) (Poly K n),
      Zᵀ = -Z ∧
      (∀ i j, Z i j ∈ Multipliers K n (e i + e j) q) ∧
      (∀ i ∈ T, ∀ j, Z i j = 0 ∧ Z j i = 0) ∧
      (let p := signedMaximalPfaffians (Poly K n) (d+1) M
       Z *ᵥ p = Y *ᵥ p) := by
  let R := Poly K n
  let p := signedMaximalPfaffians R (d+1) M
  have hS : Mᵀ = -M := by
    apply Matrix.ext
    intro i j
    exact hSkew j i
  let S : symmetricMatrices R (2*(d+1)+1) :=
    ⟨Y + Yᵀ, by
      change (Y + Yᵀ)ᵀ = Y + Yᵀ
      rw [transpose_add, transpose_transpose]
      exact add_comm _ _⟩
  have hAug : squareAugmentation p S = 0 := by
    change p ⬝ᵥ ((Y + Yᵀ) *ᵥ p) = 0
    rw [add_mulVec, dotProduct_add, product_transpose p Y, hZero, add_zero]
  have hExact := (pfaffianSquare_complex_acyclic_of_regularTriples R d M hSkew
    hreg ha hb hc hreg' ha' hb' hc').2.2
  obtain ⟨u, hu⟩ := (hExact S).mp hAug
  obtain ⟨A, rfl⟩ := (scalarMatrices R (2*(d+1))).mkQ_surjective u
  have hLift : A * M + (A * M)ᵀ = Y + Yᵀ := by
    have h := congrArg Subtype.val hu
    change A * M - M * Aᵀ = Y + Yᵀ at h
    rw [transpose_mul, hS, neg_mul, ← sub_eq_add_neg]
    exact h
  let D := tensorProjection (fun i j => e i + (θ - e j)) q A
  have hProd : tensorProjection (fun i j => e i + e j) q (A * M) = D * M :=
    tensorProjection_mul_skew hM hS A
  have hProjected (i j : OddIndex (d+1)) :
      (D * M) i j + (D * M) j i = Y i j + Y j i := by
    let L : Poly K n →ₗ[K] Multipliers K n (e i + e j) q :=
      projectMultiplierLinear (e i + e j) q
    have h := congrArg (fun B : Matrix _ _ R => (L (B i j)).val) hLift
    simp only [Matrix.add_apply, Matrix.transpose_apply, map_add, Submodule.coe_add] at h
    change (projectMultiplier (e i + e j) q ((A * M) i j)).val +
        (projectMultiplier (e i + e j) q ((A * M) j i)).val =
      (projectMultiplier (e i + e j) q (Y i j)).val +
        (projectMultiplier (e i + e j) q (Y j i)).val at h
    have hf := congrFun (congrFun hProd i) j
    have hg := congrFun (congrFun hProd j) i
    change (projectMultiplier (e i + e j) q ((A * M) i j)).val = _ at hf
    change (projectMultiplier (e j + e i) q ((A * M) j i)).val = _ at hg
    rw [Nat.add_comm (e j) (e i)] at hg
    have hi : (projectMultiplier (e i + e j) q (Y i j)).val = Y i j :=
      projectMultiplier_val_eq_self ⟨Y i j, hDegree i j⟩
    have hj : (projectMultiplier (e j + e i) q (Y j i)).val = Y j i :=
      projectMultiplier_val_eq_self ⟨Y j i, hDegree j i⟩
    rw [Nat.add_comm (e j) (e i)] at hj
    rw [hf, hg, hi, hj] at h
    exact h
  let Z := Y - D * M
  have hZ : Zᵀ = -Z := by
    apply Matrix.ext
    intro i j
    change Y j i - (D * M) j i = -(Y i j - (D * M) i j)
    linear_combination -(hProjected i j)
  refine ⟨Z, hZ, ?_, ?_, ?_⟩
  · intro i j
    apply Submodule.sub_mem _ (hDegree i j)
    rw [← hProd]
    exact (projectMultiplier (e i + e j) q ((A * M) i j)).property
  · intro i hi j
    have hD : ∀ k, D i k = 0 := by
      intro k
      have hle : ¬e i + (θ - e k) ≤ q := Nat.not_le_of_gt (hTooSmall i hi k)
      simp [D, tensorProjection, projectMultiplier, hle]
    have hz : Z i j = 0 := by
      change Y i j - (D * M) i j = 0
      simp [hSupport i hi j, Matrix.mul_apply, hD]
    refine ⟨hz, ?_⟩
    have h := congrFun (congrFun hZ i) j
    change Z j i = -Z i j at h
    simpa only [hz, neg_zero] using h
  · change (Y - D * M) *ᵥ p = Y *ᵥ p
    rw [sub_mulVec, ← mulVec_mulVec, signedMaximalPfaffians_kernel R (d+1) M hSkew,
      mulVec_zero, sub_zero]

end FrobergFourMixed

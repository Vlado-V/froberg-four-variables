module

public import FrobergFour.Mixed.FilteredChartResidue
public import FrobergFour.Mixed.PfaffianHilbertSymmetry

/-! Full interpolation and complementary multiplier spaces on a weighted Pfaffian point field. -/

@[expose] public section

noncomputable section

namespace FrobergFour.Mixed

open FrobergFourMixed Matrix MvPolynomial Module RingTheory.Sequence
open FrobergFour.Pfaffian FrobergFour.PfaffianResolution
open scoped BigOperators

attribute [local instance] MvPolynomial.gradedAlgebra

variable {K E : Type*} [Field K] [CharZero K] [Field E] [Algebra K E] {m : ℕ}

/-- In the normalized point field the Pfaffian resolution gives the Hilbert dimensions
in every degree, including negative degrees. At the socle cutoff these dimensions give
surjectivity and the common residue functional for Appendix B.1. -/
theorem weightedPfaffian_affineChart_duality
    (B : Matrix (OddIndex m) (OddIndex m) (Poly K 4)) (hB : ∀ i j, B i j = -B j i)
    (e : OddIndex m → ℕ) (θ : ℕ) (h₄ : 4 ≤ θ) (hθ : ∀ i, e i ≤ θ)
    (hbalance : (∑ i, ((θ : ℤ)-2*(e i:ℤ))) = θ)
    (hp : ∀ i, (signedMaximalPfaffians (Poly K 4) m B i).IsHomogeneous (e i))
    (hM : MatrixHasShifts B e (fun i => θ - e i))
    {x y z : Poly K 4} (hreg : IsWeaklyRegular (Poly K 4) [x,y,z])
    (hx : x ∈ maximalPfaffianIdeal (Poly K 4) m B)
    (hy : y ∈ maximalPfaffianIdeal (Poly K 4) m B)
    (hz : z ∈ maximalPfaffianIdeal (Poly K 4) m B)
    (hX : ∀ p : Poly K 4, X 0 * p ∈ maximalPfaffianIdeal (Poly K 4) m B →
      p ∈ maximalPfaffianIdeal (Poly K 4) m B)
    (φ : (Poly K 3 ⧸ (maximalPfaffianIdeal (Poly K 4) m B).map (coordinateAtOne 3).toRingHom) ≃ₐ[K] E) :
    let A := polynomialChartEvaluation (coordinateAtOne 3) _ φ
    (∀ t : ℕ, θ-4 < t → Function.Surjective (chartFormEvaluation A t)) ∧
    ∃ ρ : E →ₗ[K] K, ρ ≠ 0 ∧ ∀ j : ℕ, residueOrthogonal ρ (chartFormEvaluation A j).range =
      (A.toLinearMap.comp (Multipliers K 4 j (θ-4)).subtype).range := by
  let Q := maximalPfaffianIdeal (Poly K 4) m B
  let A := polynomialChartEvaluation (coordinateAtOne 3) _ φ
  have hQ : Q.IsHomogeneous (Forms K 4) := by
    apply Ideal.homogeneous_span
    rintro _ ⟨i,rfl⟩
    exact ⟨e i,hp i⟩
  let profile := sixPfaffianPointHilbert (θ:ℤ) (fun i => (e i:ℤ))
  have hnat (q : ℕ) : 6*(finrank K (affineGrade A q):ℤ) = profile q := by
    rw [coordinateChart_affineGrade_finrank Q φ hQ hX]
    exact weightedPfaffian_hilbert_six B hB e θ q hθ hp hM hreg hx hy hz
  have hneg (v : ℤ) (hv : v < 0) : profile v = 0 :=
    sixPfaffianPointHilbert_neg _ hv (fun _ => Int.natCast_nonneg _) (fun i => by exact_mod_cast hθ i)
      (Int.natCast_nonneg _)
  have hint (v : ℤ) : 6*(finrank K (affineGrade A v):ℤ) = profile v := by
    by_cases hv : 0 ≤ v
    · have he := hnat v.toNat
      rwa [Int.toNat_of_nonneg hv] at he
    · rw [affineGrade, ite_eq_right hv, finrank_bot, Nat.cast_zero, mul_zero, hneg v (lt_of_not_ge hv)]
  have hsur : Function.Surjective A := by
    intro v
    obtain ⟨w,rfl⟩ := φ.surjective v
    obtain ⟨q,rfl⟩ := Ideal.Quotient.mk_surjective w
    obtain ⟨p,rfl⟩ := coordinateAtOne_surjective 3 q
    exact ⟨p,rfl⟩
  let l : Forms K 4 1 := ⟨X 0, isHomogeneous_X K 0⟩
  have hl : A l.val = 1 := by
    change φ (Ideal.Quotient.mk _ (coordinateAtOne 3 (X 0))) = 1
    rw [coordinateAtOne_X_zero, map_one, map_one]
  apply affineGrade_field_residue A hsur l hl (θ-4) (affineGrade_finrank_zero A)
  intro v
  have hs : ((θ-4 : ℕ):ℤ) = (θ:ℤ)-4 := by omega
  have ht : ((θ-4+1 : ℕ):ℤ) = (θ:ℤ)-3 := by omega
  have he := sixPfaffianPointHilbert_complement_constant (θ:ℤ) (fun i => (e i:ℤ)) hbalance v
  change profile v + profile ((θ:ℤ)-4-v) = profile ((θ:ℤ)-3) + profile (-1) at he
  rw [hneg (-1) (by decide), add_zero, ← hs, ← ht, ← hint v, ← hint (((θ-4 : ℕ):ℤ)-v),
    ← hint ((θ-4+1 : ℕ):ℤ)] at he
  omega

end FrobergFour.Mixed

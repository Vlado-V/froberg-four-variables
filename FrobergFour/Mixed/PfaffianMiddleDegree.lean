module

public import FrobergFour.Mixed.ConormalRelationLift
public import FrobergFour.Mixed.PfaffianChartDuality
public import FrobergFour.Mixed.PfaffianGeometryRelationKernel
public import FrobergFour.Mixed.PfaffianGeometryRegularTriples
public import FrobergFour.Mixed.PfaffianProjectiveChart

/-! The Pfaffian specialization of Appendix B.1 at the tested degree. -/

@[expose] public section

noncomputable section

namespace FrobergFour.Mixed

open FrobergFourMixed MvPolynomial Module RingTheory.Sequence
open FrobergFour.Pfaffian FrobergFour.PfaffianResolution

attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance] FrobergFourMixed.homogeneousAwayAlgebra
attribute [local instance] PointChart.gradedAlgebra

variable {K E : Type*} [Field K] [CharZero K] [Field E] [Algebra K E] {n r : ℕ}

theorem generic_vanish_of_affine_conormal (Q : Ideal (Poly K (n + 1)))
    (hQ : Q.IsHomogeneous (Forms K (n + 1)))
    (hreg : ∀ p : Poly K (n + 1), X 0 * p ∈ Q → p ∈ Q)
    (hregSquare : ∀ p : Poly K (n + 1), X 0 * p ∈ Q ^ 2 → p ∈ Q ^ 2)
    (e : (Poly K n ⧸ Q.map (coordinateAtOne n).toRingHom) ≃ₐ[K] E)
    {d : Fin r → ℕ} (f : (i : Fin r) → Forms K (n + 1) (d i))
    (hf : ∀ i, (f i).val ∈ Q) (T : Set (Fin r)) (s t : ℕ) (hst : s < t)
    (hdegree : ∀ p : Forms K (n + 1) t, p.val ∈ Q ↔ p.val ∈ degreeIdeal K (n + 1) d f)
    (hboundary : ∀ x : (i : Fin r) → Multipliers K (n + 1) (d i) t,
      multiplication f t x = 0 → (∀ i, (x i).val ∈ Q) → x ∈ (koszulBoundary f t).range)
    (hLow : ∀ p : Forms K (n + 1) s, p.val ∈ Q ^ 2 → p.val ∈ retainedIdeal f T * Q)
    (hfull : Function.Surjective (chartFormEvaluation (polynomialChartEvaluation (coordinateAtOne n) _ e) t))
    (ρ : E →ₗ[K] K) (hρ : ρ ≠ 0)
    (hOrth : ∀ i, let A := polynomialChartEvaluation (coordinateAtOne n) _ e
      residueOrthogonal ρ (chartFormEvaluation A (d i)).range =
        (A.toLinearMap.comp (Multipliers K (n + 1) (d i) s).subtype).range) :
    genericHilbertFunction (n + 1) d t = 0 ∨ genericFirstKoszulHomology (n + 1) d t = 0 := by
  let : FiniteDimensional K E := Module.Finite.of_surjective _ hfull
  let A := polynomialChartEvaluation (coordinateAtOne n) _ e
  let L : Forms K (n + 1) 1 := ⟨X 0, isHomogeneous_X K 0⟩
  let J := Q.map (coordinateAtOne n).toRingHom
  have hL : A L.val = 1 := by
    change e (Ideal.Quotient.mk J (coordinateAtOne n (X 0))) = 1
    rw [coordinateAtOne_X_zero, map_one, map_one]
  let hJ (i : Fin r) : coordinateAtOne n (f i).val ∈ J := Ideal.mem_map_of_mem _ (hf i)
  let H := polynomialChartConormal (coordinateAtOne n) J e f hJ
  have hA (v : ℕ) (p : Forms K (n + 1) v) : A p.val = 0 ↔ p.val ∈ Q := by
    rw [show A p.val = e (Ideal.Quotient.mk J (coordinateAtOne n p.val)) from rfl,
      map_eq_zero_iff _ e.injective, Ideal.Quotient.eq_zero_iff_mem]
    exact coordinateAtOne_mem_map_iff_of_regular Q hQ hreg p
  have hAQ (p : Poly K (n + 1)) (hp : p ∈ Q) : A p = 0 := by
    change e (Ideal.Quotient.mk J (coordinateAtOne n p)) = 0
    have hp' : coordinateAtOne n p ∈ J := Ideal.mem_map_of_mem (coordinateAtOne n).toRingHom hp
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr hp', map_zero]
  have hW : ChartResidueSubspace A d H ρ ≤ ChartRelationImage A f s :=
    conormal_residue_le_chartRelationImage A f T Q hQ hAQ s H ρ hOrth
      (fun x hx => (polynomialChartConormal_mem_iff_homogeneousSquare Q e f hf hQ hregSquare s x).mp hx)
      hLow
  obtain ⟨hWU, hGW⟩ := conormal_residue_lift_stability A f H ρ s t hst L hL hW
  exact generic_vanish_of_conormal A L hL f t hfull
    (chartFormEvaluation_ker_eq_range A f t fun p => (hA t p).trans (hdegree p))
    (chartRelationEvaluation_ker_le_of_polynomial_membership A f t Q (fun v p => (hA v p).mp) hboundary)
    H ρ hρ (chartRelationImage_le_polynomialChartConormal (coordinateAtOne n) J e f hJ t) hWU hGW

/-- The Pfaffian relations and the degree bounds of B.1 give the required
vanishing from the residue pairing on the affine point chart. -/
theorem generic_vanish_of_pfaffian_middleDegree_of_section (order θ t : ℕ)
    (M : Matrix (OddIndex order) (OddIndex order) (Poly K 4))
    (hSkew : ∀ i j, M i j = -M j i) (w : OddIndex order → ℕ)
    (hPf : ∀ i, (signedMaximalPfaffians (Poly K 4) order M i).IsHomogeneous (w i))
    (hM : MatrixHasShifts M w (fun i => θ - w i))
    (hOrder : 0 < order) (hFour : 4 ≤ θ) (hTheta : ∀ i, w i ≤ θ)
    (hBalance : (∑ i, ((θ : ℤ) - 2 * (w i : ℤ))) = θ)
    (T : Set (OddIndex order)) (emb : T ↪ Fin r)
    {d : Fin r → ℕ} (f : (i : Fin r) → Forms K 4 (d i))
    (hDeg : ∀ i : T, d (emb i) = w i.val)
    (hForms : ∀ i : T, (f (emb i)).val = signedMaximalPfaffians (Poly K 4) order M i.val)
    (hf : ∀ i, (f i).val ∈ maximalPfaffianIdeal (Poly K 4) order M)
    (hExtra : ∀ i ∉ Set.range emb, ∀ j ∉ T, t - d i < w j)
    (hRelation : ∀ i ∉ T, ∀ j, t < w i + (θ - w j))
    (hOmit : ∀ i ∉ T, ∀ j ∉ T, θ - 4 < w i + w j) (hst : θ - 4 < t)
    (hDegree : ∀ p : Forms K 4 t,
      p.val ∈ maximalPfaffianIdeal (Poly K 4) order M ↔
        p.val ∈ degreeIdeal K 4 d f)
    (hSection : ∃ u : ℕ, 0 < u ∧ hilbertFunction K 3
      (maximalPfaffianIdeal (Poly K 3) order (M.map (coordinateSection 3))) u = 0)
    (hField : IsField (Poly K 3 ⧸ (maximalPfaffianIdeal (Poly K 4) order M).map
      (coordinateAtOne 3).toRingHom)) :
    genericHilbertFunction 4 d t = 0 ∨ genericFirstKoszulHomology 4 d t = 0 := by
  obtain ⟨size, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hOrder.ne'
  let P := pfaffianForms M w hPf
  let Q := maximalPfaffianIdeal (Poly K 4) (size + 1) M
  have hQ : Q.IsHomogeneous (Forms K 4) := PointChart.degreeIdeal_isHomogeneous P
  have hRet : retainedIdeal P T = retainedIdeal f (Set.range emb) := by
    unfold retainedIdeal
    congr 1
    ext p
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨⟨emb i, i, rfl⟩, hForms i⟩
    · rintro ⟨j, rfl⟩
      obtain ⟨i, hi⟩ := j.property
      refine ⟨i, ?_⟩
      change (P i.val).val = (f j.val).val
      rw [← hi]
      exact (hForms i).symm
  let E := Poly K 3 ⧸ Q.map (coordinateAtOne 3).toRingHom
  let : Field E := hField.toField
  let e : (Poly K 3 ⧸ Q.map (coordinateAtOne 3).toRingHom) ≃ₐ[K] E := AlgEquiv.refl
  obtain ⟨u, hu, hz⟩ := hSection
  obtain ⟨v, hv, hReg, hReg'⟩ :=
    exists_regularTriples_pfaffian_of_coordinateSection_hilbert_zero hu M hSkew w hPf hz
  have hPowers (i : Fin 3) : (v i).val ^ 2 ∈ Q ^ 2 := by
    rw [pow_two, pow_two]
    exact Ideal.mul_mem_mul (hv i) (hv i)
  have hSat := coordinateSection_regular_pfaffian_and_square size u M hSkew hz
  have hRegular (p : Poly K 4) : X 0 * p ∈ Q → p ∈ Q := (hSat p).1
  have hSquare (p : Poly K 4) : X 0 * p ∈ Q ^ 2 → p ∈ Q ^ 2 := (hSat p).2
  obtain ⟨hfull, ρ, hρ, hOrth⟩ := weightedPfaffian_affineChart_duality M hSkew w θ hFour hTheta
    hBalance hPf hM hReg (hv 0) (hv 1) (hv 2) hRegular e
  apply generic_vanish_of_affine_conormal Q hQ hRegular hSquare e f hf (Set.range emb) (θ - 4) t hst hDegree
    (pfaffian_relation_mem_boundary_of_coefficients_in_ideal size θ t M hSkew w hPf hM
      hReg (hv 0) (hv 1) (hv 2) hReg' (hPowers 0) (hPowers 1) (hPowers 2) T emb f hDeg hForms hf hExtra hRelation) _ (hfull t hst) ρ hρ (fun i => hOrth (d i))
  intro p hp
  rw [← hRet]
  exact mem_retainedIdeal_mul_of_low_degree_square P T (fun i j hi hj => hOmit i hi j hj) p hp

end FrobergFour.Mixed

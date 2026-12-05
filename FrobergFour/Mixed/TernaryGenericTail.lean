module

public import FrobergFour.Mixed.CoefficientMatrix
public import FrobergFour.Mixed.GenericRank
public import FrobergFour.Mixed.TernaryIdealLeading
public import Mathlib.RingTheory.AlgebraicIndependent.Basic

/-! The projected ranks of a generic ternary ideal dominate every specialization. -/

@[expose] public section

noncomputable section

namespace FrobergFour.Mixed.Ternary

open FrobergFourMixed MvPolynomial

def monomialCellSym (k : ℕ) : MonomialCell k → Sym (Fin 3) k :=
  fun p => (Sym.equivNatSum (Fin 3) k).symm ⟨p.exponent, p.exponent_degree⟩

@[simp] theorem monomialExponent_monomialCellSym {k : ℕ} (p : MonomialCell k) :
    monomialExponent 3 k (monomialCellSym k p) = p.exponent := by
  simp [monomialExponent, monomialCellSym]

def universalProjectedMatrix {r : ℕ} (d : Fin r → ℕ) (t : ℕ) (s : Finset (MonomialCell t)) :
    Matrix s (MultiplicationColumn 3 d t) (MvPolynomial (CoefficientIndex 3 d) ℚ) :=
  (universalMultiplicationMatrix ℚ 3 d t).submatrix (fun p => monomialCellSym t p.val) id

theorem universalProjectedMatrix_specialized_rank {K : Type*} [Field K] [CharZero K]
    {r : ℕ} {d : Fin r → ℕ} (t : ℕ) (s : Finset (MonomialCell t)) (b : CoefficientIndex 3 d → K) :
    ((universalProjectedMatrix d t s).map (eval₂ (algebraMap ℚ K) b)).rank =
      Module.finrank K ((idealCoefficientSpace (degreeIdeal K 3 d (coefficientForms K 3 d b)) t).map
        (coordinateProjection s)) := by
  classical
  let A := universalMultiplicationMatrix ℚ 3 d t
  let f := coefficientForms K 3 d b
  let T := multiplication f t
  let Q := (coordinateProjection s : _ →ₗ[K] _).comp (ternaryFormsCoefficients K t).toLinearMap
  let A' := LinearMap.toMatrix (sourceBasis K 3 d t) (Pi.basisFun K s) (Q.comp T)
  have hmat : (universalProjectedMatrix d t s).map (eval₂ (algebraMap ℚ K) b) = A' := by
    ext p j
    change (A.map (eval₂ (algebraMap ℚ K) b)) (monomialCellSym t p.val) j = A' p j
    rw [universalMultiplicationMatrix_specialization_eq_toMatrix]
    change LinearMap.toMatrix (sourceBasis K 3 d t) (formsBasis K 3 t) T (monomialCellSym t p.val) j = _
    rw [LinearMap.toMatrix_apply, ← Module.Basis.equivFun_apply, formsBasis_equivFun_coeff,
      monomialExponent_monomialCellSym]
    rw [show A' = LinearMap.toMatrix (sourceBasis K 3 d t) (Pi.basisFun K s) (Q.comp T) from rfl,
      LinearMap.toMatrix_apply, Pi.basisFun_repr]
    rfl
  rw [hmat, show A' = LinearMap.toMatrix (sourceBasis K 3 d t) (Pi.basisFun K s) (Q.comp T) from rfl,
    Matrix.rank_eq_finrank_range_toLin _ (Pi.basisFun K s) (sourceBasis K 3 d t),
    Matrix.toLin_toMatrix, LinearMap.range_comp]
  unfold Q
  rw [Submodule.map_comp,
    show T.range = (formToRingQuotient K 3 (degreeIdeal K 3 d f) t).ker from range_multiplication_eq_ker f t,
    ker_formToRingQuotient_eq_idealPiece, idealCoefficientSpace]

/-- Algebraic independence certifies maximality of every projected rank
among all tuples of the prescribed degrees. -/
theorem projected_rank_le_of_algIndependent {K : Type*} [Field K] [CharZero K]
    {r : ℕ} {d : Fin r → ℕ} {b : CoefficientIndex 3 d → K}
    (hb : AlgebraicIndependent ℚ b) (g : (i : Fin r) → Forms K 3 (d i))
    (t : ℕ) (s : Finset (MonomialCell t)) :
    Module.finrank K ((idealCoefficientSpace (degreeIdeal K 3 d g) t).map (coordinateProjection s)) ≤
      Module.finrank K ((idealCoefficientSpace (degreeIdeal K 3 d (coefficientForms K 3 d b)) t).map
        (coordinateProjection s)) := by
  classical
  let : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  let a : CoefficientIndex 3 d → K := fun p => (formsBasis K 3 (d p.1)).equivFun (g p.1) p.2
  have hg : coefficientForms K 3 d a = g := by
    funext i
    unfold coefficientForms
    exact (formsBasis K 3 (d i)).equivFun.symm_apply_apply (g i)
  rw [← hg, ← universalProjectedMatrix_specialized_rank t s a,
    ← universalProjectedMatrix_specialized_rank t s b]
  let R := MvPolynomial (CoefficientIndex 3 d) ℚ
  let F := FractionRing R
  let M := universalProjectedMatrix d t s
  obtain ⟨D, hD, hrank⟩ := matrix_rank_principal_open (F := F) M
  have hinj := algebraicIndependent_iff_injective_aeval.mp hb
  have hbD : eval₂ (algebraMap ℚ K) b D ≠ 0 := by
    intro hz
    apply hD
    apply hinj
    rw [map_zero]
    exact hz
  exact (specialization_rank_le_fraction_rank (F := F) M (algebraMap ℚ K) a).trans_eq
    (hrank (algebraMap ℚ K) b hbD).symm

end FrobergFour.Mixed.Ternary

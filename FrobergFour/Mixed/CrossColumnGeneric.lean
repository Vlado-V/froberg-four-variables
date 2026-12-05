module

public import FrobergFour.Mixed.CrossColumnLift
public import FrobergFour.Mixed.GenericHilbert
public import FrobergFour.Mixed.OddGenericRaising

/-! The full cross block and its deleted plane section can be made
surjective at their respective degrees in a single specialization. -/

@[expose] public section

noncomputable section

namespace FrobergFourMixed.CrossBlock

open Module MvPolynomial

variable {I J : Type*} [Fintype I] [Fintype J] {n : ℕ}

abbrev CrossCoeffIndex (n : ℕ) (a : I → ℕ) (b : J → ℕ) :=
  Σ ij : I × J, MultiplierMonomial n (a ij.1) (b ij.2)

def universalCross (n : ℕ) (a : I → ℕ) (b : J → ℕ) :
    Matrix I J (MvPolynomial (Fin n) (MvPolynomial (CrossCoeffIndex n a b) ℚ)) :=
  fun i j => ∑ m : MultiplierMonomial n (a i) (b j),
    monomial (monomialExponent n (b j - a i) m.val) (X ⟨(i,j), m⟩)

omit [Fintype I] [Fintype J] in
theorem universalCross_map_hasShifts {L : Type*} [Field L]
    (a : I → ℕ) (b : J → ℕ) (φ : MvPolynomial (CrossCoeffIndex n a b) ℚ →+* L) :
    MatrixHasShifts ((universalCross n a b).map (MvPolynomial.map φ)) a b := by
  classical
  intro i j
  change MvPolynomial.map φ ((universalCross n a b) i j) ∈ Multipliers L n (a i) (b j)
  simp only [universalCross, map_sum, map_monomial]
  apply Submodule.sum_mem
  intro m _
  simp only [Multipliers, ite_eq_left m.property]
  exact isHomogeneous_monomial _ (Sym.equivNatSum (Fin n) (b j - a i) m.val).property

omit [Fintype I] [Fintype J] in
theorem universalCross_specializes {L : Type*} [Field L]
    {a : I → ℕ} {b : J → ℕ} (f : ℚ →+* L)
    (M : Matrix I J (Poly L n)) (hM : MatrixHasShifts M a b) :
    ∃ x : CrossCoeffIndex n a b → L,
      (universalCross n a b).map (MvPolynomial.map (eval₂Hom f x)) = M := by
  classical
  refine ⟨fun p => (M p.1.1 p.1.2).coeff
    (monomialExponent n (b p.1.2 - a p.1.1) p.2.val), ?_⟩
  apply Matrix.ext
  intro i j
  let p : Multipliers L n (a i) (b j) := ⟨M i j, hM i j⟩
  have h := (multiplierBasis L n (a i) (b j)).equivFun.symm_apply_apply p
  have hp := congrArg Subtype.val h
  simpa [universalCross, Matrix.map_apply, Basis.equivFun_symm_apply, Basis.equivFun_apply,
    multiplierBasis_repr_coeff, multiplierBasis_val, MvPolynomial.smul_monomial,
    smul_eq_mul, p] using hp

omit [Fintype I] [Fintype J] in
private theorem exists_lifted_section {a : I → ℕ} {b : J → ℕ} (j₀ : J)
    (N : Matrix I {j : J // j ≠ j₀} (Poly ℚ n))
    (hN : MatrixHasShifts N a (fun j => b j.val)) :
    ∃ M : Matrix I J (Poly ℚ (n+1)), MatrixHasShifts M a b ∧ sectionWithout M j₀ = N := by
  classical
  let M : Matrix I J (Poly ℚ (n+1)) := fun i j =>
    if hj : j ≠ j₀ then rename Fin.succ (N i ⟨j,hj⟩) else 0
  refine ⟨M, ?_, ?_⟩
  · intro i j
    by_cases hj : j ≠ j₀
    · have hp := hN i ⟨j,hj⟩
      change N i ⟨j,hj⟩ ∈ Multipliers ℚ n (a i) (b j) at hp
      by_cases hab : a i ≤ b j
      · simp only [M, dite_eq_left hj, Multipliers, ite_eq_left hab] at hp ⊢
        exact hp.rename_isHomogeneous
      · have hz : N i ⟨j,hj⟩ = 0 := by simpa [Multipliers, hab] using hp
        simp [M, hj, hz]
    · simp [M, not_ne_iff.mp hj]
  · ext i j
    simp [sectionWithout, M, j.property, coordinateSection_rename]

omit [Fintype I] [Fintype J] in
private def universalSection (a : I → ℕ) (b : J → ℕ) (j₀ : J) :
    Matrix I {j : J // j ≠ j₀}
      (MvPolynomial (Fin n) (MvPolynomial (CrossCoeffIndex (n+1) a b) ℚ)) :=
  fun i j => OddGenericFamily.rawSection n (universalCross (n+1) a b i j.val)

omit [Fintype I] [Fintype J] in
private theorem map_universalSection {L : Type*} [Field L]
    (a : I → ℕ) (b : J → ℕ) (j₀ : J)
    (φ : MvPolynomial (CrossCoeffIndex (n+1) a b) ℚ →+* L) :
    (universalSection (n := n) a b j₀).map (MvPolynomial.map φ) =
      sectionWithout ((universalCross (n+1) a b).map (MvPolynomial.map φ)) j₀ := by
  apply Matrix.ext
  intro i j
  exact OddGenericFamily.map_rawSection n φ (universalCross (n+1) a b i j.val)

omit [Fintype I] [Fintype J] in
private theorem universalSection_hasShifts {L : Type*} [Field L]
    (a : I → ℕ) (b : J → ℕ) (j₀ : J)
    (φ : MvPolynomial (CrossCoeffIndex (n+1) a b) ℚ →+* L) :
    MatrixHasShifts ((universalSection (n := n) a b j₀).map (MvPolynomial.map φ))
      a (fun j => b j.val) := by
  rw [map_universalSection]
  exact sectionWithout_hasShifts (universalCross_map_hasShifts a b φ) j₀

private theorem surjective_principal_open {σ : Type*}
    (U : Matrix I J (MvPolynomial (Fin n) (MvPolynomial σ ℚ)))
    (a : I → ℕ) (b : J → ℕ) (t : ℕ)
    (hEval : ∀ x : σ → ℚ,
      MatrixHasShifts (U.map (MvPolynomial.map (eval₂Hom (algebraMap ℚ ℚ) x))) a b)
    (hGeneric : MatrixHasShifts
      (U.map (MvPolynomial.map (algebraMap (MvPolynomial σ ℚ) (FractionRing (MvPolynomial σ ℚ))))) a b)
    (x₀ : σ → ℚ)
    (h₀ : Function.Surjective
      (shiftedMatrixMap (U.map (MvPolynomial.map (eval₂Hom (algebraMap ℚ ℚ) x₀))) a b t)) :
    ∃ D : MvPolynomial σ ℚ, D ≠ 0 ∧
      ∀ x : σ → ℚ, MvPolynomial.eval₂ (algebraMap ℚ ℚ) x D ≠ 0 →
        Function.Surjective
          (shiftedMatrixMap (U.map (MvPolynomial.map (eval₂Hom (algebraMap ℚ ℚ) x))) a b t) := by
  classical
  let F := FractionRing (MvPolynomial σ ℚ)
  let φ := algebraMap (MvPolynomial σ ℚ) F
  have hgen := shiftedSurjective_of_specialization (F := F) U a b
    (algebraMap ℚ ℚ) x₀ t (hEval x₀) hGeneric h₀
  obtain ⟨D, hD, hRank⟩ := matrix_rank_principal_open (F := F) (shiftedCoefficientMatrix U a b t)
  refine ⟨D, hD, fun x hx => ?_⟩
  let ev := eval₂Hom (algebraMap ℚ ℚ) x
  have h := hRank (algebraMap ℚ ℚ) x hx
  change ((shiftedCoefficientMatrix U a b t).map ev).rank =
    ((shiftedCoefficientMatrix U a b t).map φ).rank at h
  rw [shiftedCoefficientMatrix_map, shiftedCoefficientMatrix_map,
    shiftedCoefficientMatrix_rank _ _ _ (hEval x),
    shiftedCoefficientMatrix_rank _ _ _ hGeneric, LinearMap.range_eq_top.mpr hgen,
    finrank_top, Module.finrank_eq_card_basis (shiftedBasis F n a t),
    ← Module.finrank_eq_card_basis (shiftedBasis ℚ n a t)] at h
  exact LinearMap.range_eq_top.mp (Submodule.eq_top_of_finrank_eq h)

/-- Two full-rank witnesses for the full cross block and its deleted plane
section give one rational cross block with both surjective graded maps. -/
theorem exists_simultaneous_surjective [DecidableEq J] {a : I → ℕ} {b : J → ℕ} (j₀ : J) (t u : ℕ)
    (hFull : ∃ M : Matrix I J (Poly ℚ (n+1)), MatrixHasShifts M a b ∧
      Function.Surjective (shiftedMatrixMap M a b t))
    (hPlane : ∃ N : Matrix I {j : J // j ≠ j₀} (Poly ℚ n),
      MatrixHasShifts N a (fun j => b j.val) ∧
      Function.Surjective (shiftedMatrixMap N a (fun j => b j.val) u)) :
    ∃ M : Matrix I J (Poly ℚ (n+1)), MatrixHasShifts M a b ∧
      Function.Surjective (shiftedMatrixMap M a b t) ∧
      Function.Surjective
        (shiftedMatrixMap (sectionWithout M j₀) a (fun j => b j.val) u) := by
  classical
  let U := universalCross (n+1) a b
  let U₀ := universalSection (n := n) a b j₀
  obtain ⟨M₁, hM₁, h₁⟩ := hFull
  obtain ⟨N, hN, h₂⟩ := hPlane
  obtain ⟨M₂, hM₂, hM₂eq⟩ := exists_lifted_section j₀ N hN
  obtain ⟨x₁, hx₁⟩ := universalCross_specializes (algebraMap ℚ ℚ) M₁ hM₁
  obtain ⟨x₂, hx₂⟩ := universalCross_specializes (algebraMap ℚ ℚ) M₂ hM₂
  have hs₁ : Function.Surjective
      (shiftedMatrixMap (U.map (MvPolynomial.map (eval₂Hom (algebraMap ℚ ℚ) x₁))) a b t) := by
    rw [show U.map _ = M₁ from hx₁]
    exact h₁
  have hs₂ : Function.Surjective
      (shiftedMatrixMap (U₀.map (MvPolynomial.map (eval₂Hom (algebraMap ℚ ℚ) x₂)))
        a (fun j => b j.val) u) := by
    rw [show U₀ = universalSection (n := n) a b j₀ from rfl, map_universalSection, hx₂, hM₂eq]
    exact h₂
  obtain ⟨D₁, hD₁, hOpen₁⟩ := surjective_principal_open U a b t
    (fun x => universalCross_map_hasShifts a b _) (universalCross_map_hasShifts a b _) x₁ hs₁
  obtain ⟨D₂, hD₂, hOpen₂⟩ := surjective_principal_open U₀ a (fun j => b j.val) u
    (fun x => universalSection_hasShifts a b j₀ _) (universalSection_hasShifts a b j₀ _) x₂ hs₂
  obtain ⟨x, hx⟩ := exists_eval₂_rat_ne_zero (K := ℚ) (mul_ne_zero hD₁ hD₂)
  let ev := eval₂Hom (algebraMap ℚ ℚ) x
  have hx' : ev D₁ * ev D₂ ≠ 0 := by
    rw [← map_mul]
    exact hx
  refine ⟨U.map (MvPolynomial.map ev), universalCross_map_hasShifts a b _,
    hOpen₁ x (left_ne_zero_of_mul hx'), ?_⟩
  rw [show U = universalCross (n+1) a b from rfl, ← map_universalSection]
  exact hOpen₂ x (right_ne_zero_of_mul hx')

end FrobergFourMixed.CrossBlock

module

public import FrobergFour.Mixed.CrossMatrixInduction
public import FrobergFour.Mixed.CrossColumnGeneric
public import FrobergFour.Mixed.CrossLinearBase
public import FrobergFour.Mixed.CrossUnivariate

/-! Surjectivity for the rectangular matrix with signed Pfaffian shifts. -/

@[expose] public section

noncomputable section

namespace FrobergFourMixed.CrossBlock

variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq J]

/-- Positive column shifts meeting the degree bound admit a rational cross
matrix that maps onto the shifted target. -/
theorem generates_of_weights (a : I → ℕ) (hδ : ∀ i, a i ≤ 1) (hz : ∃ i, a i = 0)
    (N t : ℕ) (b : J → ℕ) (hN : 1 ≤ N)
    (hcard : Fintype.card J + 1 = Fintype.card I + N) (hb : ∀ j, 1 ≤ b j)
    (hdegree : (∑ j, b j) ≤ t + (∑ i, a i) + (N-1)) : Generates N a b t := by
  apply generates_of_cross_bases a hδ hz _ _ _ N t b hN hcard hb hdegree
  · intro L _ _ m u hm hdim hweight
    have hdim' : Fintype.card L = Fintype.card I + (m-1) := by omega
    rw [← Nat.sub_add_cancel hm]
    exact exists_shiftedLinearBase (K := ℚ) (m-1) u a hδ hdim' hweight
  · intro L _ _ c u hdim hc hweight
    exact exists_univariate_matrix a c u hdim.symm hδ hz hc hweight
  · intro L _ _ m u c j₀ hrow hFull hSection
    obtain ⟨M, hM, h₁, h₂⟩ := exists_simultaneous_surjective j₀ u (u+1) hFull hSection
    exact ⟨raiseColumn M j₀, raiseColumn_hasShifts hM j₀,
      raiseColumn_surjective hM j₀ u hrow h₁ h₂⟩

end FrobergFourMixed.CrossBlock

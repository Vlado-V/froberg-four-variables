module

public import FrobergFour.Mixed.PointChartEvaluation

/-! Linear forms generate the degree-zero localization on a homogeneous chart. -/

@[expose] public section

noncomputable section

namespace FrobergFour.Mixed.PointChart

open FrobergFourMixed HomogeneousLocalization MvPolynomial

attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance] FrobergFourMixed.homogeneousAwayAlgebra
attribute [local instance] gradedAlgebra

variable {k : Type*} [Field k] {n r : ℕ} {d₀ : Fin r → ℕ}
variable (f₀ : (i : Fin r) → Forms k n (d₀ i))
variable {H : CoordinateRing f₀} (hH : H ∈ grade f₀ 1)

/-- The evaluations of linear forms generate the entire chart algebra. -/
theorem adjoin_piece_one_eq_top :
    Algebra.adjoin k (piece f₀ hH 1 : Set (Chart f₀ H)) = ⊤ := by
  let S := Algebra.adjoin k (piece f₀ hH 1 : Set (Chart f₀ H))
  have heval (v : ℕ) (p : Forms k n v) : evaluation f₀ hH v p ∈ S := by
    induction v with
    | zero =>
      have hp : p.val ∈ (1 : Submodule k (Poly k n)) := by
        rw [← pow_zero (Forms k n 1), homogeneousSubmodule_one_pow k 0]
        exact p.property
      obtain ⟨c, hc⟩ := Submodule.mem_one.mp hp
      have heq : p = c • (⟨1, isHomogeneous_one (Fin n) k⟩ : Forms k n 0) := by
        apply Subtype.ext
        change p.val = c • (1 : Poly k n)
        rw [Algebra.smul_def, mul_one, hc]
      rw [heq, LinearMap.map_smul, evaluation_one, Algebra.smul_def, mul_one]
      exact S.algebraMap_mem c
    | succ v ih =>
      have hs : Forms k n v * Forms k n 1 = Forms k n (v + 1) := by
        change homogeneousSubmodule (Fin n) k v * homogeneousSubmodule (Fin n) k 1 = _
        rw [← homogeneousSubmodule_one_pow k v, ← pow_succ, homogeneousSubmodule_one_pow]
      have hp : p.val ∈ Forms k n v * Forms k n 1 := hs.symm ▸ p.property
      have hprod : ∃ q : Forms k n (v + 1), q.val = p.val ∧ evaluation f₀ hH (v + 1) q ∈ S := by
        refine Submodule.mul_induction_on hp ?_ ?_
        · intro a ha b hb
          let q : Forms k n 1 := ⟨b, hb⟩
          refine ⟨⟨a * b, ha.mul hb⟩, rfl, ?_⟩
          rw [evaluation_mul f₀ hH ⟨a, ha⟩ q]
          apply S.mul_mem (ih ⟨a, ha⟩)
          apply Algebra.subset_adjoin
          change evaluation f₀ hH 1 q ∈ piece f₀ hH (1 : ℕ)
          rw [← range_evaluation]
          exact LinearMap.mem_range_self _ _
        · rintro a b ⟨p₁, hp₁, h₁⟩ ⟨p₂, hp₂, h₂⟩
          exact ⟨p₁ + p₂, by simp only [Submodule.coe_add, hp₁, hp₂], by
            rw [map_add]
            exact S.add_mem h₁ h₂⟩
      obtain ⟨q, hq, hqS⟩ := hprod
      exact Subtype.ext hq ▸ hqS
  apply top_unique
  intro x _
  obtain ⟨v, a, ha, hx⟩ := Away.mk_surjective (grade f₀) hH x
  let q : grade f₀ v := ⟨a, by simpa using ha⟩
  have hq : dehomogenize (grade f₀) hH v q = x := hx
  obtain ⟨p, hp⟩ := quotientGradeMap_surjective (Forms k n) _ v q
  rw [← hq, ← hp]
  exact heval v p

end FrobergFour.Mixed.PointChart

module

public import FrobergFour.Mixed.CurveIncidenceGraded

/-! Positive contraction defect produces a least positive homogeneous annihilator. -/

@[expose] public section

noncomputable section

namespace FrobergFour.Mixed

open Module Matrix
open scoped BigOperators

variable {F A : Type*} [Field F] [CommRing A] [Algebra F A]
    (G : ℕ → Submodule F A) [GradedAlgebra G]

theorem gradedContractionRank_complement {t i : ℕ} [FiniteDimensional F (G i)]
    (φ : Module.Dual F (G t)) (hi : i ≤ t) :
    gradedContractionRank G φ (t-i) = gradedContractionRank G φ i := by
  unfold gradedContractionRank
  rw [show t-(t-i) = i by omega]
  let B := apolarContraction (extendGradedFunctional G φ) (G i) (G (t-i))
  have h : apolarContraction (extendGradedFunctional G φ) (G (t-i)) (G i) = B.flip := by
    ext x y
    change (extendGradedFunctional G φ) (x.val*y.val) = (extendGradedFunctional G φ) (y.val*x.val)
    rw [mul_comm]
  rw [h]
  exact finrank_range_flip_eq B

/-- Only a deficient cofactor is needed to find the first annihilator. It may already occur
below the largest moved cofactor degree. -/
theorem first_annihilator_of_positive_defect {t q : ℕ}
    (φ : Module.Dual F (G t)) (hφ : φ ≠ 0)
    (hunit : ∀ x : G 0, x.val ≠ 0 → IsUnit x.val)
    {I : Type*} [Fintype I] (y : I → ℕ) (hy : ∀ i, y i ≤ q) (hqt : q ≤ t)
    [∀ i, FiniteDimensional F (G (y i))]
    (hD : 0 < ∑ i, (finrank F (G (y i)) - gradedContractionRank G φ (y i))) :
    ∃ j ≤ q, 0 < j ∧ ∃ Y : G j, Y.val ≠ 0 ∧ Y.val ∈ apolarIdeal (extendGradedFunctional G φ) ∧
      ∀ b < j, ∀ x : A, x ∈ G b → x ∈ apolarIdeal (extendGradedFunctional G φ) → x = 0 := by
  classical
  let J := apolarIdeal (extendGradedFunctional G φ)
  let P (b : ℕ) := ∃ X : G b, X.val ≠ 0 ∧ X.val ∈ J
  have hex : ∃ i, P (y i) := by
    by_contra! h
    have hzero (i : I) : gradedContractionRank G φ (y i) = finrank F (G (y i)) := by
      apply finrank_apolarContraction_eq_of_annihilator_trivial G φ ((hy i).trans hqt)
      intro X hX
      apply Subtype.ext
      by_contra hn
      exact h i ⟨X,hn,hX⟩
    simp only [hzero, Nat.sub_self, Finset.sum_const_zero, lt_self_iff_false] at hD
  obtain ⟨i,hi⟩ := hex
  have habs : ∃ b, P b := ⟨y i,hi⟩
  let j := Nat.find habs
  obtain ⟨Y,hY₀,hY⟩ := Nat.find_spec habs
  have hpos : 0 < j := by
    by_contra! hz
    have he : j = 0 := by omega
    have hu : IsUnit Y.val := hunit ⟨Y.val, he ▸ Y.property⟩ hY₀
    have hone : (1:A) ∈ J := by rw [J.eq_top_of_isUnit_mem hY hu]; trivial
    apply hφ
    ext v
    change φ v = 0
    have h := (mem_apolarIdeal_iff _ _).mp hone v.val
    simpa only [one_mul, extendGradedFunctional_apply_coe] using h
  refine ⟨j,(Nat.find_min' habs hi).trans (hy i),hpos,Y,hY₀,hY,?_⟩
  intro b hb x hx hax
  by_contra hn
  exact Nat.find_min habs hb ⟨⟨x,hx⟩,hn,hax⟩

/-- In product coordinates the source column for a moved form is indexed by its
generator degree; its rank equals the rank in the complementary cofactor degree. -/
theorem gradedPointConstraint_cofactor_rank {H : Type*} [Field H] [Algebra H F]
    (C : GradedMultiplicationCoordinates G H) {t e y : ℕ}
    (φ : Module.Dual F (G t)) (hey : e+y=t) :
    (pointConstraintMatrix (C.table e t (by omega)) (fun i => φ (C.basis t i))).rank =
      gradedContractionRank G φ y := by
  have : FiniteDimensional F (G e) := Module.Finite.of_basis (C.basis e)
  rw [gradedPointConstraint_rank]
  have h := gradedContractionRank_complement G φ (show e ≤ t by omega)
  rw [show t-e=y by omega] at h
  exact h.symm

/-- Coordinate form of the positive-defect criterion, for any normalized projective
functional in the scalar extension in which the incidence argument is carried out. -/
theorem first_annihilator_of_product_matrix_defect {H : Type*} [Field H] [Algebra H F]
    (C : GradedMultiplicationCoordinates G H) {t q : ℕ}
    (p : Fin (C.dim t) → F) (hp : ∃ i, p i = 1)
    (hunit : ∀ x : G 0, x.val ≠ 0 → IsUnit x.val)
    {I : Type*} [Fintype I] (e y : I → ℕ) (hey : ∀ i, e i + y i = t)
    (hy : ∀ i, y i ≤ q) (hqt : q ≤ t)
    (hD : 0 < ∑ i, (C.dim (y i) - (pointConstraintMatrix
      (C.table (e i) t (by have := hey i; omega)) p).rank)) :
    let φ := (C.basis t).constr F p
    ∃ j ≤ q, 0 < j ∧ ∃ Y : G j, Y.val ≠ 0 ∧ Y.val ∈ apolarIdeal (extendGradedFunctional G φ) ∧
      ∀ b < j, ∀ x : A, x ∈ G b → x ∈ apolarIdeal (extendGradedFunctional G φ) → x = 0 := by
  let φ := (C.basis t).constr F p
  have hφ (i) : φ (C.basis t i) = p i := by simp [φ]
  have hφ₀ : φ ≠ 0 := by
    obtain ⟨i,hi⟩ := hp
    intro hz
    have h := hφ i
    rw [hz,LinearMap.zero_apply,hi] at h
    exact zero_ne_one h
  let hf (i) : FiniteDimensional F (G (y i)) := Module.Finite.of_basis (C.basis (y i))
  apply first_annihilator_of_positive_defect G φ hφ₀ hunit y hy hqt
  have hd (i) : finrank F (G (y i)) = C.dim (y i) := by
    rw [Module.finrank_eq_card_basis (C.basis (y i)), Fintype.card_fin]
  have hr (i) := gradedPointConstraint_cofactor_rank G C φ (hey i)
  have hpφ : (fun j => φ (C.basis t j)) = p := funext hφ
  have hrank (i) : (pointConstraintMatrix (C.table (e i) t (by have := hey i; omega)) p).rank =
      gradedContractionRank G φ (y i) := hpφ ▸ hr i
  simp only [hrank] at hD
  simpa only [hd] using hD

end FrobergFour.Mixed

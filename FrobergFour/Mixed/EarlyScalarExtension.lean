module

public import FrobergFour.Mixed.CoefficientMatrix
public import FrobergFour.Mixed.GenericRank

/-! Matrix rank and the degreewise mixed multiplication map under scalar extension. -/

@[expose] public section

noncomputable section

namespace FrobergFourMixed.Early

open Module MvPolynomial

variable {K E : Type*} [Field K] [Field E]

/-- Rank is unchanged under a field embedding. Factorization gives the upper
bound and a square identity compression gives the lower bound. -/
theorem matrix_rank_map_field {ι κ : Type*} [Fintype ι] [Fintype κ]
    (M : Matrix ι κ K) (f : K →+* E) : (M.map f).rank = M.rank := by
  classical
  apply le_antisymm
  · obtain ⟨X, Y, h⟩ := FrobergFourMixed.exists_rank_factorization M
    have hF : M.map f = X.map f * Y.map f := by
      rw [← Matrix.map_mul, ← h]
    rw [hF]
    exact (Matrix.rank_mul_le_left _ _).trans <|
      (Matrix.rank_le_card_width (X.map f)).trans_eq (Fintype.card_fin _)
  · obtain ⟨X, Y, h⟩ := FrobergFourMixed.exists_rank_compression M
    apply FrobergFourMixed.rank_ge_of_compression_det_ne_zero (M.map f) (X.map f) (Y.map f)
    rw [← Matrix.map_mul, ← Matrix.map_mul, h, Matrix.map_one _ (map_zero f) (map_one f),
      Matrix.det_one]
    exact one_ne_zero

variable {n r : ℕ} {d : Fin r → ℕ}

/-- The actual multiplication matrix specializes compatibly with extension
of the polynomial coefficients. -/
theorem multiplicationMatrix_coefficient_extension (f : K →+* E)
    (a : CoefficientIndex n d → K) (t : ℕ) :
    LinearMap.toMatrix (sourceBasis E n d t) (formsBasis E n t)
        (multiplication (coefficientForms E n d (f ∘ a)) t) =
      (LinearMap.toMatrix (sourceBasis K n d t) (formsBasis K n t)
        (multiplication (coefficientForms K n d a) t)).map f := by
  classical
  rw [← universalMultiplicationMatrix_specialization_eq_toMatrix f,
    ← universalMultiplicationMatrix_specialization_eq_toMatrix (RingHom.id K)]
  ext i j
  simp only [Matrix.map_apply, universalMultiplicationMatrix_eval, map_sum, Function.comp_apply]
  apply Finset.sum_congr rfl
  intro s _
  split_ifs <;> simp

theorem multiplicationMatrix_rank (a : CoefficientIndex n d → K) (t : ℕ) :
    (LinearMap.toMatrix (sourceBasis K n d t) (formsBasis K n t)
      (multiplication (coefficientForms K n d a) t)).rank =
        finrank K (multiplication (coefficientForms K n d a) t).range := by
  classical
  rw [Matrix.rank_eq_finrank_range_toLin _ (formsBasis K n t) (sourceBasis K n d t),
    Matrix.toLin_toMatrix]

/-- Rank of the degreewise multiplication map is unchanged by coefficient extension. -/
theorem multiplication_finrank_range_coefficient_extension (f : K →+* E)
    (a : CoefficientIndex n d → K) (t : ℕ) :
    finrank E (multiplication (coefficientForms E n d (f ∘ a)) t).range =
      finrank K (multiplication (coefficientForms K n d a) t).range := by
  rw [← multiplicationMatrix_rank, ← multiplicationMatrix_rank,
    multiplicationMatrix_coefficient_extension, matrix_rank_map_field]

/-- The actual degreewise quotient dimension is unchanged by scalar extension. -/
theorem hilbertFunction_coefficient_extension (f : K →+* E)
    (a : CoefficientIndex n d → K) (t : ℕ) :
    hilbertFunction E n (degreeIdeal E n d (coefficientForms E n d (f ∘ a))) t =
      hilbertFunction K n (degreeIdeal K n d (coefficientForms K n d a)) t := by
  have hE := hilbertFunction_add_rank (coefficientForms E n d (f ∘ a)) t
  have hK := hilbertFunction_add_rank (coefficientForms K n d a) t
  rw [multiplication_finrank_range_coefficient_extension] at hE
  omega

end FrobergFourMixed.Early

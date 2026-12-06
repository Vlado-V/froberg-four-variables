module

public import FrobergFour.Mixed.RankThreeSectionCriterion

/-! Retaining the first equations and replacing the auxiliary ones by
polynomial combinations carries the conormal relation into the row
space of the section presentation. -/

@[expose] public section

noncomputable section

open scoped BigOperators Matrix

namespace FrobergFour.Mixed.RankThree

open Matrix FrobergFour.Mixed FrobergFourMixed

variable {m c k b u r : ℕ}

private def substitutionMatrix {R : Type*} [CommRing R]
    (ι : Fin r ≃ Fin m ⊕ Fin k) (κ : Fin u ≃ Fin m ⊕ Fin c)
    (B : Matrix (Fin c) (Fin k) R) : Matrix (Fin u) (Fin r) R :=
  (fromBlocks (1 : Matrix (Fin m) (Fin m) R) 0 0 B).submatrix κ ι

private theorem substitutionMatrix_mulVec {R : Type*} [CommRing R]
    (ι : Fin r ≃ Fin m ⊕ Fin k) (κ : Fin u ≃ Fin m ⊕ Fin c)
    (B : Matrix (Fin c) (Fin k) R) (w : Fin r → R) (i : Fin u) :
    (substitutionMatrix ι κ B *ᵥ w) i = Sum.elim (fun j => w (ι.symm (.inl j)))
      (fun j => ∑ l, B j l * w (ι.symm (.inr l))) (κ i) := by
  simp only [substitutionMatrix, submatrix_mulVec_equiv, fromBlocks_mulVec, one_mulVec,
    zero_mulVec, add_zero, zero_add]
  rfl

private theorem substitutionMatrix_transpose {R : Type*} [CommRing R]
    (ι : Fin r ≃ Fin m ⊕ Fin k) (κ : Fin u ≃ Fin m ⊕ Fin c)
    (B : Matrix (Fin c) (Fin k) R) :
    (substitutionMatrix ι κ B).transpose = substitutionMatrix κ ι B.transpose := by
  change ((fromBlocks (1 : Matrix (Fin m) (Fin m) R) 0 0 B).transpose).submatrix ι κ = _
  rw [fromBlocks_transpose, transpose_one, transpose_zero, transpose_zero]
  rfl

private theorem substitutionMatrix_map {R E : Type*} [CommRing R] [CommRing E]
    (ι : Fin r ≃ Fin m ⊕ Fin k) (κ : Fin u ≃ Fin m ⊕ Fin c)
    (B : Matrix (Fin c) (Fin k) R) (φ : R →+* E) :
    (substitutionMatrix ι κ B).map φ = substitutionMatrix ι κ (B.map φ) := by
  ext i j
  simp only [substitutionMatrix, submatrix_apply, Matrix.map_apply]
  cases κ i <;> cases ι j <;> simp [fromBlocks, Matrix.one_apply]

/-- The conormal relations of the prescribed equations lift to evaluated
rows in the original section coordinates, in the retained/auxiliary
indexing used by the complementary-degree lift. -/
theorem prescribedConormal_has_rowCoefficients
    {K E R : Type*} [Field K] [Field E] [Algebra K E] [CommRing R] [Algebra K R]
    {n : ℕ} (δ : Poly K n →ₐ[K] R) (J : Ideal R) (g : (R ⧸ J) ≃ₐ[K] E)
    (ι : Fin r ≃ Fin m ⊕ Fin k) (κ : Fin u ≃ Fin m ⊕ Fin c)
    {d : Fin r → ℕ} {e : Fin u → ℕ}
    (F : (i : Fin r) → Forms K n (d i)) (S : (i : Fin u) → Forms K n (e i))
    (hFJ : ∀ i, δ (F i).val ∈ J) (hSJ : ∀ i, δ (S i).val ∈ J)
    (f : Fin m → Poly K n) (aux : Fin c → Poly K n)
    (B : Matrix (Fin c) (Fin k) (Poly K n))
    (hF : ∀ i, (F i).val = Sum.elim f (fun l => ∑ j, B j l * aux j) (ι i))
    (hS : ∀ i, (S i).val = Sum.elim f aux (κ i))
    (A : Matrix (Fin b) (Fin u) (Poly K n))
    (hRows : polynomialChartConormal δ J g S hSJ =
      (A.map (polynomialChartEvaluation δ J g)).transpose.mulVecLin.range)
    (w : Fin r → E) (hw : w ∈ polynomialChartConormal δ J g F hFJ) :
    ∃ v : Fin b → E, ∀ i, (∑ j, polynomialChartEvaluation δ J g (A j i) * v j) =
      Sum.elim (fun j => w (ι.symm (.inl j)))
        (fun j => ∑ l, polynomialChartEvaluation δ J g (B j l) * w (ι.symm (.inr l))) (κ i) := by
  let C := substitutionMatrix ι κ B
  let φ := (polynomialChartEvaluation δ J g).toRingHom
  have hC (j : Fin r) : (F j).val = ∑ i, C i j * (S i).val := by
    change (F j).val = (C.transpose *ᵥ (fun i => (S i).val)) j
    rw [show C.transpose = substitutionMatrix κ ι B.transpose from substitutionMatrix_transpose ι κ B,
      substitutionMatrix_mulVec, hF]
    simp_rw [hS, Equiv.apply_symm_apply, Sum.elim_inl, Sum.elim_inr]
    rfl
  let p (i : Fin u) : J := ⟨δ (S i).val, hSJ i⟩
  let q (i : Fin r) : J := ⟨δ (F i).val, hFJ i⟩
  have hC' (j : Fin r) : (q j : R) = ∑ i, C.map δ i j * (p i : R) := by
    change δ (F j).val = ∑ i, δ (C i j) * δ (S i).val
    rw [hC, map_sum]
    simp only [map_mul]
  have hx : (C.map φ *ᵥ w) ∈ polynomialChartConormal δ J g S hSJ :=
    (chartConormal_columnSubstitution_iff J g.toRingEquiv p q (C.map δ) hC' w).mp hw
  rw [hRows] at hx
  obtain ⟨v, hv⟩ := hx
  refine ⟨v, fun i => ?_⟩
  change ((A.map φ).transpose *ᵥ v) i = _
  rw [show ((A.map φ).transpose *ᵥ v) = (C.map φ *ᵥ w) from hv,
      show C.map φ = substitutionMatrix ι κ (B.map φ) from substitutionMatrix_map ι κ B φ]
  exact substitutionMatrix_mulVec ι κ (B.map φ) w i

end FrobergFour.Mixed.RankThree

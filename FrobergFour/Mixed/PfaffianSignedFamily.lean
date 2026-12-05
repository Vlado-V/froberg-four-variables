module

public import FrobergFour.Mixed.PfaffianSignedCross
public import FrobergFour.Mixed.SignedPfaffianValue
public import FrobergFour.Mixed.PfaffianWeightedAffine

/-! The homogeneous signed Pfaffian matrix and the signed value matrix use
the same independent entry labels. -/

@[expose] public section

noncomputable section

namespace FrobergFourMixed.SignedPfaffianLayout

open Matrix MvPolynomial FrobergFour.Incidence.GenericRank
open FrobergFour.Pfaffian

variable {r n : ℕ} {d : ℕ → ℕ} (L : SignedPfaffianLayout r n d)

def retainedFinEquiv : Fin (L.omittedCount+3) ≃ L.Retained :=
  (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, L.retained_card])).symm

def valueDegree : SignedValueIndex L.omittedCount → ℕ :=
  Sum.elim (fun i => L.retainedEntryDegree (L.retainedFinEquiv i.val.1) (L.retainedFinEquiv i.val.2))
    (fun ij => L.crossEntryDegree ij.2 (L.retainedFinEquiv ij.1))

theorem valueDegree_pos (i : SignedValueIndex L.omittedCount) : 0 < L.valueDegree i := by
  cases i with
  | inl i => exact L.retainedEntryDegree_pos _ _
  | inr ij => exact L.crossEntryDegree_pos _ _

def valueVertexEquiv : Fin (2*L.omittedCount+3) ≃ L.Vertex :=
  (signedOrdering L.omittedCount).trans (Equiv.sumCongr L.retainedFinEquiv (Equiv.refl L.Omitted))

def valueOrderEquiv : OddIndex L.Order ≃ Fin (2*L.omittedCount+3) :=
  L.indexEquiv.trans L.valueVertexEquiv.symm

section Field

variable {K : Type*} [Field K] {v : ℕ}

abbrev valueEntries (c : WeightedCoefficientIndex v L.valueDegree → K) :
    SignedValueIndex L.omittedCount → Poly K v :=
  weightedEntry L.valueDegree c

def valueAlternating (c : WeightedCoefficientIndex v L.valueDegree → K) :
    Matrix L.Retained L.Retained (Poly K v) :=
  (alternatingFromUpper (L.omittedCount+3) (L.valueEntries c ∘ Sum.inl)).submatrix
    L.retainedFinEquiv.symm L.retainedFinEquiv.symm

def valueCross (c : WeightedCoefficientIndex v L.valueDegree → K) :
    Matrix L.Omitted L.Retained (Poly K v) :=
  fun i j => -L.valueEntries c (Sum.inr (L.retainedFinEquiv.symm j,i))

theorem valueAlternating_skew (c : WeightedCoefficientIndex v L.valueDegree → K) :
    ∀ i j, L.valueAlternating c i j = -L.valueAlternating c j i := by
  intro i j
  exact congrArg
    (fun M : Matrix (Fin (L.omittedCount+3)) (Fin (L.omittedCount+3)) (Poly K v) =>
      M (L.retainedFinEquiv.symm j) (L.retainedFinEquiv.symm i))
    (alternatingFromUpper_transpose _ (L.valueEntries c ∘ Sum.inl))

private theorem retainedEntryDegree_comm (i j : L.Retained) :
    L.retainedEntryDegree i j = L.retainedEntryDegree j i := by
  unfold retainedEntryDegree
  omega

theorem valueAlternating_isHomogeneous (c : WeightedCoefficientIndex v L.valueDegree → K) :
    ∀ i j, (L.valueAlternating c i j).IsHomogeneous (L.retainedEntryDegree i j) := by
  intro i j
  unfold valueAlternating
  rw [submatrix_apply, alternatingFromUpper]
  split
  · rename_i h
    let k : SignedValueIndex L.omittedCount :=
      Sum.inl ⟨(L.retainedFinEquiv.symm i,L.retainedFinEquiv.symm j),h⟩
    have hk : L.valueDegree k = L.retainedEntryDegree i j := by simp [k, valueDegree]
    exact hk ▸ weightedEntry_isHomogeneous L.valueDegree c k
  · split
    · rename_i h
      let k : SignedValueIndex L.omittedCount :=
        Sum.inl ⟨(L.retainedFinEquiv.symm j,L.retainedFinEquiv.symm i),h⟩
      have hk : L.valueDegree k = L.retainedEntryDegree i j := by
        simp [k, valueDegree, retainedEntryDegree_comm L j i]
      exact hk ▸ (weightedEntry_isHomogeneous L.valueDegree c k).neg
    · exact isHomogeneous_zero _ _ _

theorem valueCross_isHomogeneous (c : WeightedCoefficientIndex v L.valueDegree → K) :
    ∀ i j, (L.valueCross c i j).IsHomogeneous (L.crossEntryDegree i j) := by
  intro i j
  let k : SignedValueIndex L.omittedCount := Sum.inr (L.retainedFinEquiv.symm j,i)
  have hk : L.valueDegree k = L.crossEntryDegree i j := by simp [k, valueDegree]
  exact hk ▸ (weightedEntry_isHomogeneous L.valueDegree c k).neg

theorem signedMatrix_submatrix_eq (c : WeightedCoefficientIndex v L.valueDegree → K) :
    (signedMatrix L.omittedCount (L.valueEntries c)).submatrix
      L.valueOrderEquiv L.valueOrderEquiv = L.matrix (L.valueAlternating c) (L.valueCross c) := by
  have he (i : OddIndex L.Order) :
      signedOrdering L.omittedCount (L.valueOrderEquiv i) =
        (Equiv.sumCongr L.retainedFinEquiv (Equiv.refl L.Omitted)).symm (L.indexEquiv i) := by
    simp [valueOrderEquiv, valueVertexEquiv]
  ext i j
  simp only [signedMatrix, matrix, Matrix.submatrix_apply, he]
  cases L.indexEquiv i <;> cases L.indexEquiv j <;>
    simp [valueAlternating, valueCross, signedCross]

end Field


private abbrev crossValueLabel (i : L.Omitted) (j : L.Retained) :
    SignedValueIndex L.omittedCount := Sum.inr (L.retainedFinEquiv.symm j,i)

private theorem shift_crossValueDegree (i : L.Omitted) (j : L.Retained) :
    L.valueDegree (L.crossValueLabel i j) = 2*n - d j.val - L.omittedDegree i := by
  simp only [valueDegree, Sum.elim_inr, Equiv.apply_symm_apply, omittedDegree, crossEntryDegree]
  omega

private theorem crossValueShift_le (i : L.Omitted) (j : L.Retained) :
    L.omittedDegree i ≤ 2*n - d j.val := by
  have h := L.crossEntryDegree_pos i j
  unfold crossEntryDegree omittedDegree at *
  omega

private def crossCoefficientEquiv (v : ℕ) (i : L.Omitted) (j : L.Retained) :
    MultiplierMonomial v (L.omittedDegree i) (2*n - d j.val) ≃
      Sym (Fin v) (L.valueDegree (L.crossValueLabel i j)) :=
  (Equiv.subtypeUnivEquiv (fun _ => L.crossValueShift_le i j)).trans
    (Equiv.cast (congrArg (Sym (Fin v)) (L.shift_crossValueDegree i j).symm))

private theorem monomialExponent_cast {v g h : ℕ} (hgh : g = h) (m : Sym (Fin v) g) :
    monomialExponent v h (cast (congrArg (Sym (Fin v)) hgh) m) =
      monomialExponent v g m := by
  subst h
  rfl

private theorem monomialExponent_crossCoefficientEquiv {v : ℕ} (i : L.Omitted) (j : L.Retained)
    (m : MultiplierMonomial v (L.omittedDegree i) (2*n - d j.val)) :
    monomialExponent v _ (L.crossCoefficientEquiv v i j m) =
      monomialExponent v _ m.val :=
  monomialExponent_cast (L.shift_crossValueDegree i j).symm m.val

private def crossCoefficientEmbedding (v : ℕ) :
    L.CrossParameter v ↪ WeightedCoefficientIndex v L.valueDegree where
  toFun x := ⟨L.crossValueLabel x.1.1 x.1.2, L.crossCoefficientEquiv v x.1.1 x.1.2 x.2⟩
  inj' := by
    rintro ⟨⟨i,j⟩,m⟩ ⟨⟨i',j'⟩,m'⟩ h
    have he : (L.retainedFinEquiv.symm j,i) = (L.retainedFinEquiv.symm j',i') :=
      Sum.inr.inj (congrArg Sigma.fst h)
    have hi : i = i' := congrArg Prod.snd he
    have hj : j = j' := L.retainedFinEquiv.symm.injective (congrArg Prod.fst he)
    subst i'
    subst j'
    have hm : L.crossCoefficientEquiv v i j m = L.crossCoefficientEquiv v i j m' :=
      eq_of_heq (Sigma.ext_iff.mp h).2
    rw [(L.crossCoefficientEquiv v i j).injective hm]

abbrev ValueCoefficientRing (v : ℕ) := MvPolynomial (WeightedCoefficientIndex v L.valueDegree) ℚ

abbrev ValueCoefficientField (v : ℕ) := FractionRing (L.ValueCoefficientRing v)

def genericValueCoefficients (v : ℕ) :
    WeightedCoefficientIndex v L.valueDegree → L.ValueCoefficientField v :=
  fun i => algebraMap (L.ValueCoefficientRing v) (L.ValueCoefficientField v) (X i)

theorem genericValueCoefficients_algebraicIndependent (v : ℕ) :
    AlgebraicIndependent ℚ (L.genericValueCoefficients v) :=
  (MvPolynomial.algebraicIndependent_X _ ℚ).map'
    (f := IsScalarTower.toAlgHom ℚ (L.ValueCoefficientRing v) (L.ValueCoefficientField v))
    (IsFractionRing.injective _ _)

private theorem generic_valueCross_eq (v : ℕ) {F : Type*} [Field F]
    [Algebra (L.ValueCoefficientRing v) F] :
    L.valueCross (fun k => algebraMap (L.ValueCoefficientRing v) F (X k)) =
      -((CrossBlock.embeddedUniversalCross (L.crossCoefficientEmbedding v)).map
        (MvPolynomial.map (algebraMap (L.ValueCoefficientRing v) F))) := by
  rw [CrossBlock.embeddedUniversalCross_map]
  funext i j
  let c (k : WeightedCoefficientIndex v L.valueDegree) :=
    algebraMap (L.ValueCoefficientRing v) F (X k)
  change -L.valueEntries c (L.crossValueLabel i j) = -_
  congr 1
  let f := (algebraMap (L.ValueCoefficientRing v) F).comp
    (rename (L.crossCoefficientEmbedding v)).toRingHom
  change weightedEntry L.valueDegree c (L.crossValueLabel i j) =
    MvPolynomial.map f (CrossBlock.universalCross v L.omittedDegree (fun k => 2*n-d k.val) i j)
  unfold weightedEntry CrossBlock.universalCross
  simp only [map_sum, map_monomial, f, RingHom.comp_apply]
  rw [← (L.crossCoefficientEquiv v i j).sum_comp]
  apply Finset.sum_congr rfl
  intro m _
  rw [L.monomialExponent_crossCoefficientEquiv i j m]
  congr 1
  change c ⟨L.crossValueLabel i j, L.crossCoefficientEquiv v i j m⟩ = algebraMap (L.ValueCoefficientRing v) F
    (rename (L.crossCoefficientEmbedding v) (X ⟨(i,j),m⟩))
  rw [rename_X]
  rfl

theorem generic_valueCross_surjective {F : Type*} [Field F]
    [Algebra (L.ValueCoefficientRing 4) F] [IsFractionRing (L.ValueCoefficientRing 4) F]
    {t : ℕ} (ht : 2*n-3 ≤ t) :
    Function.Surjective (shiftedMatrixMap
      (L.valueCross (fun i => algebraMap (L.ValueCoefficientRing 4) F (X i)))
      L.omittedDegree (fun i => 2*n - d i.val) t) := by
  let c (i : WeightedCoefficientIndex 4 L.valueDegree) :=
    algebraMap (L.ValueCoefficientRing 4) F (X i)
  let M := ((CrossBlock.embeddedUniversalCross (L.crossCoefficientEmbedding 4)).map
    (MvPolynomial.map (algebraMap (L.ValueCoefficientRing 4) F)))
  have he : L.valueCross c = -M := L.generic_valueCross_eq 4
  have h₁ := L.generic_cross_surjective (F := F) ht (L.crossCoefficientEmbedding 4)
  change Function.Surjective (shiftedMatrixMap M L.omittedDegree (fun i => 2*n - d i.val) t) at h₁
  have hM := CrossBlock.embeddedUniversalCross_hasShifts (L.crossCoefficientEmbedding 4)
    (algebraMap (L.ValueCoefficientRing 4) F)
  have hN := L.cross_hasShifts _ (L.valueCross_isHomogeneous c)
  change Function.Surjective (shiftedMatrixMap (L.valueCross c) L.omittedDegree _ t)
  rw [he] at hN ⊢
  intro y
  obtain ⟨x, hx⟩ := h₁ y
  refine ⟨-x, ?_⟩
  funext i
  apply Subtype.ext
  rw [congrFun (shiftedMatrixMap_val hN t (-x)) i]
  have hxv := congrFun (shiftedMatrixMap_val hM t x) i
  rw [hx] at hxv
  rw [Matrix.mulVecLin_apply] at hxv ⊢
  change ((-M).mulVec (-(fun j => (x j).val))) i = (y i).val
  rw [Matrix.neg_mulVec_neg]
  exact hxv.symm


/-- Use the same independent cross block after separating the pure pivot
coefficients from the complementary coefficient field. -/
theorem splitPivot_valueCross_surjective {t : ℕ} (ht : 2*n-3 ≤ t) :
    Function.Surjective (shiftedMatrixMap
      (L.valueCross (v := 4) (splitPivotCoefficients ℚ L.valueDegree (Function.Embedding.refl _)))
      L.omittedDegree (fun i => 2*n - d i.val) t) := by
  let e : WeightedCoefficientIndex 4 L.valueDegree ↪ WeightedCoefficientIndex 4 L.valueDegree :=
    Function.Embedding.refl _
  let F := SplitPivotField ℚ L.valueDegree e
  let _ : Algebra (L.ValueCoefficientRing 4) F :=
    (splitPivotCoefficientMap ℚ L.valueDegree e).toAlgebra
  let f : L.ValueCoefficientField 4 ≃ₐ[L.ValueCoefficientRing 4] F :=
    { splitPivotFieldEquiv ℚ L.valueDegree e with commutes' := fun _ => rfl }
  let _ : IsFractionRing (L.ValueCoefficientRing 4) F := IsFractionRing.of_algEquiv f
  exact L.generic_valueCross_surjective (F := F) ht

end FrobergFourMixed.SignedPfaffianLayout

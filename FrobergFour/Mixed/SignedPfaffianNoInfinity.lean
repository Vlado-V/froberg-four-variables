module

public import FrobergFour.Mixed.SignedCrossRank
public import FrobergFour.Mixed.SignedPfaffianValueCharts

/-! On a normalized projective chart the three independent residual
entries cannot all satisfy the signed Schur equations in two coordinates. -/

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace FrobergFourMixed

open Matrix MvPolynomial FrobergFour.Incidence FrobergFour.Incidence.GenericRank
open FrobergFour.Pfaffian

variable {k E X : Type*} [Field k] [Field E] [Algebra k E] [Fintype X]

private def signedOrderedEntries {R : Type*} [Ring R] {h : ℕ}
    (e : SignedPfaffianPivot h) (a : SignedValueIndex h → R) :
    EntryIndex h 3 ⊕ SignedCross h → R :=
  Sum.elim (repartitionEntries (signedPositiveOrdering h e) (a ∘ Sum.inl)) (a ∘ Sum.inr)

private theorem signedOrderedEntries_independent {h : ℕ} (e : SignedPfaffianPivot h)
    (a : SignedValueIndex h → E) (ha : AlgebraicIndependent k a) :
    AlgebraicIndependent k (signedOrderedEntries e a) := by
  let θ := signedPositiveOrdering h e
  let φ := Equiv.sumCongr (globalUpperEquiv θ) (Equiv.refl (SignedCross h))
  let sign : EntryIndex h 3 ⊕ SignedCross h → Bool :=
    Sum.elim (repartitionSign θ) (fun _ => false)
  have hid := independent_signed (a ∘ φ) (ha.comp φ φ.injective) sign
  convert hid using 1
  funext i
  cases i with
  | inl i => rfl
  | inr i => rfl

omit [Fintype X] in
private theorem signedOrderedEntries_weighted {h : ℕ} (e : SignedPfaffianPivot h)
    (a : SignedValueIndex h → E) (tail : SignedValueIndex h → MvPolynomial X k) (x : X → E) :
    signedOrderedEntries e (fun p => a p + aeval x (tail p)) =
      fun p => signedOrderedEntries e a p + aeval x (signedOrderedEntries e tail p) := by
  funext p
  cases p with
  | inr p => rfl
  | inl p => exact congrFun (repartitionEntries_weighted (signedPositiveOrdering h e)
      (tail ∘ Sum.inl) (a ∘ Sum.inl) x) p

private theorem signedPositive_submatrix {R : Type*} [CommRing R] {h : ℕ}
    (e : SignedPfaffianPivot h) (v : SignedValueIndex h → R) :
    (alternatingFromUpper (h+3) (v ∘ Sum.inl)).submatrix e.symm e.symm =
      fromBlocks (blockPivot h 3 (signedOrderedEntries e v ∘ Sum.inl))
        (blockCross h 3 (signedOrderedEntries e v ∘ Sum.inl))
        (-(blockCross h 3 (signedOrderedEntries e v ∘ Sum.inl)).transpose)
        (blockResidual h 3 (signedOrderedEntries e v ∘ Sum.inl)) := by
  have he : finSumFinEquiv.trans (signedPositiveOrdering h e) = e.symm := by
    ext j
    simp [signedPositiveOrdering]
  have hw : signedOrderedEntries e v ∘ Sum.inl =
      repartitionEntries (signedPositiveOrdering h e) (v ∘ Sum.inl) := funext (fun _ => rfl)
  rw [hw]
  simpa only [he] using alternatingFromUpper_repartition (signedPositiveOrdering h e) (v ∘ Sum.inl)

theorem weightedSignedValue_no_common_zero [CharZero E] (h : ℕ)
    (tail : SignedValueIndex h → MvPolynomial X k) (a : SignedValueIndex h → E)
    (ha : AlgebraicIndependent k a) (x : X → E) (hdim : Fintype.card X ≤ 2) :
    ¬ ∀ i, signedMaximalPfaffians E (h+1)
      (signedMatrix h (fun p => a p + aeval x (tail p))) i = 0 := by
  classical
  intro hp
  let v := fun p => a p + aeval x (tail p)
  obtain ⟨e, he⟩ := weightedSignedCross_has_pivot h a ha tail x (hdim.trans (by decide))
  let U := signedMatrix h v
  let φ := (signedPivotOrdering h e).symm
  let L := fun i : Fin (2*h) => φ (.inl i)
  let R := fun i : Fin 3 => φ (.inr i)
  let A := U.submatrix L L
  let B := U.submatrix L R
  let D := U.submatrix R R
  let _ : Invertible A := Matrix.invertibleOfIsUnitDet _ (isUnit_iff_ne_zero.mpr
    (signedMatrix_pivot_det_ne_zero h e v he))
  have hsk (i j) : U i j = -U j i :=
    congrArg (fun V => V j i) (signedMatrix_skew h v)
  have hA : A.transpose = -A := by ext i j; exact hsk _ _
  have hblocks : (U.submatrix φ φ) = fromBlocks A B (-B.transpose) D := by
    funext i j
    cases i <;> cases j <;> first | rfl | exact hsk _ _
  have hrank : U.rank ≤ 2*h := by
    have hr := FrobergFour.PfaffianRank.rank_le_of_maximal_eq_zero E (h+1) U hsk hp
    omega
  have hRank : (fromBlocks A B (-B.transpose) D).rank ≤ Fintype.card (Fin (2*h)) := by
    simpa only [← hblocks, Matrix.rank_submatrix, Fintype.card_fin] using hrank
  have hzero := (rank_le_pivot_iff A B D hA).mp hRank
  let pick : Fin 3 → EntryIndex h 3 ⊕ SignedCross h := fun i => .inl (.inr (threeUpperEquiv i))
  let a' := signedOrderedEntries e a
  let tail' := signedOrderedEntries e tail
  let w := signedOrderedEntries e v
  let F := IntermediateField.adjoin k (a' '' (Set.range pick)ᶜ)
  let G := IntermediateField.adjoin F (Set.range x)
  have hi := signedOrderedEntries_independent e a ha
  have hAIset : AlgebraicIndependent F (fun i : Set.range pick => a' i) :=
    independent_over_disjoint_coefficientField a' hi disjoint_compl_left
  have hAI : AlgebraicIndependent F (fun i => a' (pick i)) :=
    hAIset.comp (fun i => (⟨pick i, ⟨i,rfl⟩⟩ : Set.range pick)) (fun _ _ him =>
      threeUpperEquiv.injective (Sum.inr.inj (Sum.inl.inj (congrArg Subtype.val him))))
  have htail (p) : aeval x (tail' p) ∈ G := by
    rw [aeval_def]
    apply eval₂_mem (s := G) _ (fun i => IntermediateField.subset_adjoin F _ ⟨i,rfl⟩)
    intro c _
    rw [IsScalarTower.algebraMap_apply k F E]
    exact G.algebraMap_mem _
  have hw := signedOrderedEntries_weighted e a tail x
  have hmem (p) (hp : p ∉ Set.range pick) : w p ∈ G := by
    have hf : a' p ∈ F := IntermediateField.subset_adjoin k _ ⟨p,hp,rfl⟩
    rw [show w p = a' p + aeval x (tail' p) from congrFun hw p]
    exact G.add_mem (G.algebraMap_mem ⟨_,hf⟩) (htail _)
  have hbase (p : Upper h ⊕ Fin h × Fin 3) : w (.inl (.inl p)) ∈ G := by
    apply hmem; rintro ⟨_,hp⟩; cases hp
  have hcross (i : Fin (h+3)) (j : Fin h) : v (.inr (i,j)) ∈ G := by
    apply hmem (.inr (i,j)); rintro ⟨_,hp⟩; cases hp
  have hpp (i j : Fin h) :
      alternatingFromUpper (h+3) (v ∘ Sum.inl) (e.symm (.inl i)) (e.symm (.inl j)) ∈ G := by
    have heq := congrArg (fun T => T (.inl i) (.inl j)) (signedPositive_submatrix e v)
    change _ = blockPivot h 3 (w ∘ Sum.inl) i j at heq
    rw [show alternatingFromUpper (h+3) (v ∘ Sum.inl) (e.symm (.inl i)) (e.symm (.inl j)) =
        _ from heq]
    unfold blockPivot alternatingFromUpper
    split_ifs
    · exact hbase _
    · exact G.neg_mem (hbase _)
    · exact G.zero_mem
  have hpc (i : Fin h) (j : Fin 3) :
      alternatingFromUpper (h+3) (v ∘ Sum.inl) (e.symm (.inl i)) (e.symm (.inr j)) ∈ G := by
    have heq := congrArg (fun T => T (.inl i) (.inr j)) (signedPositive_submatrix e v)
    change alternatingFromUpper (h+3) (v ∘ Sum.inl) (e.symm (.inl i)) (e.symm (.inr j)) =
      w (.inl (.inl (.inr (i,j)))) at heq
    rw [heq]
    exact hbase _
  have hAmem (i j) : A i j ∈ G := by
    cases hi : evenSplit h i <;> cases hj : evenSplit h j <;>
      simp [A, U, L, φ, signedMatrix, signedCross, hi, hj] <;>
      first | exact hpp _ _ | exact hcross _ _
  have hBmem (i j) : B i j ∈ G := by
    cases hi : evenSplit h i <;> simp [B, U, L, R, φ, signedMatrix, signedCross, hi] <;>
      first | exact hpc _ _ | exact hcross _ _
  have hD (i : Fin 3) :
      D (threeUpperEquiv i).val.1 (threeUpperEquiv i).val.2 =
        a' (pick i) + aeval x (tail' (pick i)) := by
    let p := threeUpperEquiv i
    have heq := congrArg (fun T => T (.inr p.val.1) (.inr p.val.2)) (signedPositive_submatrix e v)
    change _ = blockResidual h 3 (w ∘ Sum.inl) p.val.1 p.val.2 at heq
    simp only [D, U, R, φ, signedMatrix, submatrix_apply, signedOrdering_pivot_symm_inr,
      fromBlocks_apply₁₁]
    change alternatingFromUpper (h+3) _ (e.symm (.inr p.val.1)) (e.symm (.inr p.val.2)) = _
    rw [show alternatingFromUpper (h+3) _ (e.symm (.inr p.val.1)) (e.symm (.inr p.val.2)) =
      _ from heq]
    unfold blockResidual alternatingFromUpper
    rw [dite_eq_left p.property]
    exact congrFun hw (pick i)
  have hc := independentResidual_card_le_coordinates (k := F) (fun i => a' (pick i)) x hAI
    A B D (fun i => (threeUpperEquiv i).val) (fun i => aeval x (tail' (pick i)))
    hAmem hBmem (fun _ => htail _) hD hzero
  simp only [Fintype.card_fin] at hc
  omega

end FrobergFourMixed

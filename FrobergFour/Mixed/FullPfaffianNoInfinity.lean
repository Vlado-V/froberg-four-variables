module

public import FrobergFour.Mixed.PfaffianGenericRank
public import FrobergFour.IncidenceValueCoordinates

/-! Three independent residual coordinates prevent any full alternating
weighted Pfaffian zero on an affine chart with at most two coordinates. -/

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace FrobergFourMixed

open Matrix MvPolynomial
open FrobergFour.Incidence FrobergFour.Incidence.GenericRank

variable {K E X : Type*} [Field K] [Field E] [Algebra K E] [CharZero E] [Fintype X]

theorem weightedAlternatingValue_not_all_pfaffians_zero_of_card_lt_three
    (hx : Fintype.card X < 3) (m : ℕ)
    (tail : Upper (2*m+3) → MvPolynomial X K) (a : Upper (2*m+3) → E)
    (ha : AlgebraicIndependent K a) (x : X → E) :
    ¬ ∀ i, FrobergFour.Pfaffian.signedMaximalPfaffians E (m+1)
      (weightedAlternatingValue (2*m+3) tail a x) i = 0 := by
  intro hp
  let n := 2*m+3
  let M := weightedAlternatingValue n tail a x
  let r := M.rank
  have hM : M.transpose = -M := alternatingFromUpper_transpose n _
  have hr : r ≤ 2*m := by
    have hbound := FrobergFour.PfaffianRank.rank_le_of_maximal_eq_zero_transpose E (m+1) M hM hp
    change r ≤ 2*(m+1)-2 at hbound
    omega
  obtain ⟨p, hp, hpdet⟩ := FrobergFour.IncidencePrincipalPivot.exists_principal_minor_rank M hM
  obtain ⟨e, hpe⟩ := completePrincipalPartition p hp
  let a' := repartitionEntries e a
  let tail' := repartitionEntries e tail
  let v := fun j => a' j + aeval x (tail' j)
  have hM' : M.submatrix (finSumFinEquiv.trans e) (finSumFinEquiv.trans e) =
      Matrix.fromBlocks (blockPivot r (n-r) v) (blockCross r (n-r) v)
        (-(blockCross r (n-r) v).transpose) (blockResidual r (n-r) v) := by
    change (alternatingFromUpper n (fun j => a j + aeval x (tail j))).submatrix _ _ = _
    rw [alternatingFromUpper_repartition, repartitionEntries_weighted]
  have hA : blockPivot r (n-r) v = M.submatrix p p := by
    funext i j
    have h := congrArg (fun A => A (Sum.inl i) (Sum.inl j)) hM'
    simp only [Matrix.submatrix_apply, Equiv.trans_apply, Matrix.fromBlocks_apply₁₁, hpe] at h
    exact h.symm
  let _ : Invertible (blockPivot r (n-r) v) := Matrix.invertibleOfIsUnitDet _ (by
    rw [hA]
    exact isUnit_iff_ne_zero.mpr hpdet)
  have hs : 3 ≤ n-r := by dsimp only [n]; omega
  let q : Fin 3 ↪ Fin (n-r) := Fin.castLEEmb hs
  let qUpper : Upper 3 ↪ Upper (n-r) := by
    refine ⟨fun i => ⟨(q i.val.1, q i.val.2), Fin.strictMono_castLE hs i.property⟩, ?_⟩
    intro a b h
    apply Subtype.ext
    exact Prod.ext
      (q.injective (congrArg (fun p : Upper (n-r) => p.val.1) h))
      (q.injective (congrArg (fun p : Upper (n-r) => p.val.2) h))
  have hMrank : (Matrix.fromBlocks (blockPivot r (n-r) v) (blockCross r (n-r) v)
      (-(blockCross r (n-r) v).transpose) (blockResidual r (n-r) v)).rank ≤ r := by
    rw [← hM', Matrix.rank_submatrix]
  have hcard := weightedBlock_residual_card_le_coordinates r (n-r) a'
    (repartitionEntries_independent e a ha) tail' x (threeUpperEquiv.toEmbedding.trans qUpper) hMrank
  rw [Fintype.card_fin] at hcard
  omega

end FrobergFourMixed

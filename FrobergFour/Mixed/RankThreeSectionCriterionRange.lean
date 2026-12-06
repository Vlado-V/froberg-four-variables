module

public import FrobergFour.Mixed.RankThreeSection
public import FrobergFour.PfaffianRank

/-! At a zero of the signed Pfaffians the image of the alternating
presentation has dimension at most twice the number of rows. Projection to
the row coordinates accounts for half of this dimension, leaving exactly
the transposed rectangular rows on the source coordinates. -/

@[expose] public section
noncomputable section

namespace FrobergFour.Mixed.RankThree

open Matrix Module FrobergFour.Pfaffian
open scoped Matrix

variable {K : Type*} [Field K] [CharZero K] {b : ℕ}

omit [CharZero K] in
private theorem sectionMatrix_apply_split
    (B : Matrix (Fin (b + 3)) (Fin (b + 3)) K) (A : Matrix (Fin b) (Fin (b + 3)) K)
    (x : Fin (b + 3) → K) (y : Fin b → K) :
    (sectionMatrix B A).mulVecLin (fun i => Sum.elim x y (sectionIndex b i)) =
      fun i => Sum.elim (B *ᵥ x - A.transpose *ᵥ y) (A *ᵥ x) (sectionIndex b i) := by
  rw [Matrix.mulVecLin_apply, sectionMatrix, submatrix_mulVec_equiv, fromBlocks_mulVec]
  have hx : ((fun i => Sum.elim x y (sectionIndex b i)) ∘ (sectionIndex b).symm) ∘
      Sum.inl = x := by ext i; simp
  have hy : ((fun i => Sum.elim x y (sectionIndex b i)) ∘ (sectionIndex b).symm) ∘
      Sum.inr = y := by ext i; simp
  simp only [hx, hy, neg_mulVec, zero_mulVec, add_zero, sub_eq_add_neg]
  rfl

/-- The evaluated full syzygies having zero row coordinates are exactly
the transposed rectangular rows. -/
theorem sectionSource_mem_range_iff
    (B : Matrix (Fin (b + 3)) (Fin (b + 3)) K) (A : Matrix (Fin b) (Fin (b + 3)) K)
    (hSkew : ∀ i j, B i j = -B j i) (hA : A.rank = b)
    (hPf : ∀ i, signedMaximalPfaffians K (b+1) (sectionMatrix B A) i = 0)
    (u : Fin (b+3) → K) :
    (fun i => Sum.elim u 0 (sectionIndex b i)) ∈ (sectionMatrix B A).mulVecLin.range ↔
      u ∈ A.transpose.mulVecLin.range := by
  let M := sectionMatrix B A
  let W := M.mulVecLin.range
  let T := A.transpose.mulVecLin.range
  let inc : (Fin (b+3) → K) →ₗ[K] (Fin (2*(b+1)+1) → K) :=
    LinearMap.pi fun i => Sum.elim (fun j => LinearMap.proj j) (fun _ => 0) (sectionIndex b i)
  have hinc (x : Fin (b+3) → K) : inc x = fun i => Sum.elim x 0 (sectionIndex b i) := by
    funext i
    dsimp only [inc, LinearMap.pi_apply]
    cases sectionIndex b i <;> rfl
  have hinj : Function.Injective inc := by
    intro x y h
    funext i
    have hi := congrFun h ((sectionIndex b).symm (Sum.inl i))
    simpa only [hinc, Equiv.apply_symm_apply, Sum.elim_inl] using hi
  have hsub (v : T) : inc v.val ∈ W := by
    obtain ⟨y, hy⟩ := v.property
    refine ⟨fun i => Sum.elim 0 (-y) (sectionIndex b i), ?_⟩
    rw [hinc, ← hy, sectionMatrix_apply_split]
    simp only [mulVec_zero, mulVec_neg, sub_neg_eq_add, zero_add, Matrix.mulVecLin_apply]
  let inj : T →ₗ[K] W := (inc.comp T.subtype).codRestrict W hsub
  let proj : W →ₗ[K] (Fin b → K) :=
    (LinearMap.pi fun j => LinearMap.proj ((sectionIndex b).symm (Sum.inr j))).comp W.subtype
  have hsurj : Function.Surjective proj := by
    have hAtop : A.mulVecLin.range = ⊤ := Submodule.eq_top_of_finrank_eq (by
      simpa only [Matrix.rank, finrank_fintype_fun_eq_card, Fintype.card_fin] using hA)
    intro y
    obtain ⟨x, hx⟩ := LinearMap.range_eq_top.mp hAtop y
    let z := fun i => Sum.elim x (0 : Fin b → K) (sectionIndex b i)
    refine ⟨⟨M.mulVecLin z, ⟨z, rfl⟩⟩, ?_⟩
    funext i
    change M.mulVecLin z ((sectionIndex b).symm (Sum.inr i)) = y i
    change (sectionMatrix B A).mulVecLin (fun j => Sum.elim x 0 (sectionIndex b j)) _ = y i
    rw [sectionMatrix_apply_split]
    simpa only [Matrix.mulVecLin_apply, Equiv.apply_symm_apply, Sum.elim_inr] using congrFun hx i
  have hker : inj.range = proj.ker := by
    apply Submodule.eq_of_le_of_finrank_le
    · rintro _ ⟨x, rfl⟩
      apply LinearMap.mem_ker.mpr
      funext i
      change inc x.val ((sectionIndex b).symm (Sum.inr i)) = 0
      simp only [hinc, Equiv.apply_symm_apply, Sum.elim_inr, Pi.zero_apply]
    · have hrank := FrobergFour.PfaffianRank.rank_le_of_maximal_eq_zero K (b+1)
          M (sectionMatrix_skew B A hSkew) hPf
      change finrank K W ≤ 2*(b+1)-2 at hrank
      have hnull := proj.finrank_range_add_finrank_ker
      rw [LinearMap.range_eq_top.mpr hsurj, finrank_top,
        finrank_fintype_fun_eq_card, Fintype.card_fin] at hnull
      have hdim := inj.finrank_range_of_inj (fun a c h => Subtype.ext (hinj (congrArg Subtype.val h)))
      have hT : finrank K T = b := (Matrix.rank_transpose A).trans hA
      rw [hdim, hT]
      omega
  rw [← hinc]
  constructor
  · intro hv
    let v : W := ⟨inc u, hv⟩
    have hz : v ∈ proj.ker := by
      apply LinearMap.mem_ker.mpr
      funext i
      change inc u ((sectionIndex b).symm (Sum.inr i)) = 0
      simp only [hinc, Equiv.apply_symm_apply, Sum.elim_inr, Pi.zero_apply]
    obtain ⟨a, ha⟩ := hker ▸ hz
    exact hinj (congrArg Subtype.val ha) ▸ a.property
  · exact fun hu => hsub ⟨u, hu⟩

end FrobergFour.Mixed.RankThree

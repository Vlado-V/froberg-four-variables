module

public import FrobergFour.Mixed.SignedPfaffianValue

/-! The generic rectangular block has full column rank on every chart of
dimension at most three. A normalized kernel vector would express all
selected coefficients using too few field generators. -/

@[expose] public section

noncomputable section

namespace FrobergFourMixed

open Matrix MvPolynomial FrobergFour.Incidence

variable {k E : Type*} [Field k] [Field E] [Algebra k E]
variable {X : Type*} [Fintype X]

/-- Independent constant coefficients prevent a nonzero kernel vector of the
rectangular block, even after adding polynomial tails in three coordinates. -/
theorem weightedCross_kernel_zero (h : ℕ) (a : SignedCross h → E)
    (ha : AlgebraicIndependent k a) (tail : SignedCross h → MvPolynomial X k)
    (x : X → E) (hdim : Fintype.card X ≤ 3) (y : Fin h → E)
    (hy : (fun i j => a (i,j) + aeval x (tail (i,j)) : Matrix (Fin (h+3)) (Fin h) E) *ᵥ y = 0) :
    y = 0 := by
  classical
  by_contra hy0
  obtain ⟨q, hq⟩ : ∃ q, y q ≠ 0 := by
    by_contra! hall
    exact hy0 (funext hall)
  let pick : Fin (h+3) → SignedCross h := fun i => (i,q)
  let F := IntermediateField.adjoin k (a '' (Set.range pick)ᶜ)
  have hAIset : AlgebraicIndependent F (fun i : Set.range pick => a i) :=
    independent_over_disjoint_coefficientField a ha disjoint_compl_left
  have hAI : AlgebraicIndependent F (fun i => a (pick i)) :=
    hAIset.comp (fun i => (⟨pick i, ⟨i,rfl⟩⟩ : Set.range pick))
      (fun _ _ e => congrArg (fun v => v.val.1) e)
  let z : Fin h → E := fun j => y j / y q
  let w : X ⊕ {j : Fin h // j ≠ q} → E := Sum.elim x (fun j => z j)
  let G := IntermediateField.adjoin F (Set.range w)
  have hother (i : Fin (h+3)) (j : Fin h) (hj : j ≠ q) : a (i,j) ∈ G := by
    have hf : a (i,j) ∈ F := IntermediateField.subset_adjoin k _ ⟨(i,j),
      (by rintro ⟨l,hl⟩; exact hj (congrArg Prod.snd hl).symm),rfl⟩
    exact G.algebraMap_mem ⟨_,hf⟩
  have htail (p : SignedCross h) : aeval x (tail p) ∈ G := by
    rw [aeval_def]
    apply eval₂_mem (s := G) _ (fun l => IntermediateField.subset_adjoin F _ ⟨.inl l,rfl⟩)
    intro c _
    rw [IsScalarTower.algebraMap_apply k F E]
    exact G.algebraMap_mem _
  have hin (i : Fin (h+3)) : a (pick i) ∈ G := by
    have hsum : ∑ j, (a (i,j) + aeval x (tail (i,j))) * z j = 0 := by
      simp only [z, ← mul_div_assoc, ← Finset.sum_div]
      have he := congrFun hy i
      change ∑ j, (a (i,j) + aeval x (tail (i,j))) * y j = 0 at he
      rw [he, zero_div]
    let U := (Finset.univ.erase q).sum (fun j => (a (i,j) + aeval x (tail (i,j))) * z j)
    have hU : U ∈ G := by
      apply G.sum_mem
      intro j hj
      have hjq : j ≠ q := (Finset.mem_erase.mp hj).1
      exact G.mul_mem (G.add_mem (hother i j hjq) (htail _))
        (IntermediateField.subset_adjoin F _ ⟨.inr ⟨j,hjq⟩,rfl⟩)
    have he := Finset.sum_erase_add Finset.univ
      (fun j => (a (i,j) + aeval x (tail (i,j))) * z j) (Finset.mem_univ q)
    change U + (a (i,q) + aeval x (tail (i,q))) * z q = _ at he
    rw [hsum, show z q = 1 from div_self hq, mul_one] at he
    have hval : a (pick i) = -(U + aeval x (tail (i,q))) := by
      dsimp only [pick]
      linear_combination he
    rw [hval]
    exact G.neg_mem (G.add_mem hU (htail _))
  have hbound := independent_card_le_of_mem_fieldAdjoin _ w hAI hin
  simp only [Fintype.card_fin, Fintype.card_sum, Fintype.card_subtype_compl,
    Fintype.card_subtype_eq] at hbound
  have := q.isLt
  omega


/-- Full column rank supplies an actual ordered square minor, with its three
complementary rows retained as the residual block. -/
theorem signedCrossPivot_of_kernel_zero {h : ℕ}
    (M : Matrix (Fin (h+3)) (Fin h) E)
    (hM : ∀ y, M *ᵥ y = 0 → y = 0) :
    ∃ e : SignedPfaffianPivot h,
      (M.submatrix (fun i => e.symm (.inl i)) id).det ≠ 0 := by
  classical
  have hinj : Function.Injective M.mulVecLin :=
    LinearMap.ker_eq_bot.mp ((LinearMap.ker_eq_bot').mpr hM)
  have hr : M.rank = h := by
    change Module.finrank E M.mulVecLin.range = h
    rw [LinearMap.finrank_range_of_inj hinj, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  obtain ⟨κ, u, hu, hspan, hli⟩ := exists_linearIndependent' E M.row
  have : Finite κ := Finite.of_injective u hu
  let : Fintype κ := Fintype.ofFinite κ
  have hκ : Fintype.card κ = h := by
    rw [← hr, Matrix.rank_eq_finrank_span_row, ← hspan, finrank_span_eq_card hli]
  let v := (finCongr hκ).symm.trans (Fintype.equivFin κ).symm
  let p := u ∘ v
  have hli' : LinearIndependent E (M.submatrix p id).row :=
    hli.comp v v.injective
  have hdet := ((M.submatrix p id).isUnit_iff_isUnit_det.mp
    (Matrix.linearIndependent_rows_iff_isUnit.mp hli')).ne_zero
  obtain ⟨eqv, he⟩ := completePrincipalPartition p (hu.comp v.injective)
  let hc : h+3-h=3 := by omega
  let e : Fin h ⊕ Fin 3 ≃ Fin (h+3) :=
    ((Equiv.sumCongr (Equiv.refl _) (finCongr hc).symm).trans finSumFinEquiv).trans eqv
  refine ⟨e.symm, ?_⟩
  have hrestriction : (fun i : Fin h => e (.inl i)) = p := funext he
  simpa only [Equiv.symm_symm, hrestriction] using hdet

theorem weightedSignedCross_has_pivot (h : ℕ) (a : SignedValueIndex h → E)
    (ha : AlgebraicIndependent k a) (tail : SignedValueIndex h → MvPolynomial X k)
    (x : X → E) (hdim : Fintype.card X ≤ 3) :
    ∃ e : SignedPfaffianPivot h,
      ((signedCross h (fun p => a p + aeval x (tail p))).submatrix
        (fun i => e.symm (.inl i)) id).det ≠ 0 := by
  apply signedCrossPivot_of_kernel_zero
  exact weightedCross_kernel_zero h (a ∘ Sum.inr) (ha.comp _ Sum.inr_injective)
    (tail ∘ Sum.inr) x hdim

end FrobergFourMixed

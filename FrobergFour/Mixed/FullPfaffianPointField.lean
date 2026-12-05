module

public import FrobergFour.Mixed.FullPfaffianValueCharts
public import FrobergFour.Mixed.PfaffianGenericCover

/-! The full alternating weighted Pfaffian fibre has a unit cover by its
top principal pivots. Over a residue field the coefficient constants remain
independent, so the lower-rank locus has no point. Combined with the
integral value charts this gives the point field of a finite fibre. -/

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace FrobergFourMixed

open Matrix MvPolynomial
open FrobergFour.Pfaffian FrobergFour.PfaffianHomotopy FrobergFour.PfaffianResolution
open FrobergFour.Incidence.GenericRank FrobergFour.LocalizationQuotientBaseChange

variable {K : Type*} [Field K] [CharZero K]

abbrev FullWeightedPfaffianFibre (m : ℕ)
    (tail : Upper (2*m+3) → MvPolynomial (Fin 3) K) :=
  WeightedPfaffianFibre (d := m+1) tail (fullValueMatrix K m)

omit [CharZero K] in
/-- A fixed choice of top principal rank always exists at a generic
Pfaffian zero and can be completed to an index partition. -/
theorem weightedFullValue_has_pivot {E : Type*} [Field E] [Algebra K E] [CharZero E]
    (m : ℕ) (tail : Upper (2*m+3) → MvPolynomial (Fin 3) K)
    (a : Upper (2*m+3) → E) (ha : AlgebraicIndependent K a) (x : Fin 3 → E)
    (hp : ∀ i, signedMaximalPfaffians E (m+1)
      (weightedAlternatingValue (2*m+3) tail a x) i = 0) :
    ∃ e : FullPfaffianPivot m,
      ((weightedAlternatingValue (2*m+3) tail a x).submatrix
        (fun i : Fin (2*m) => e.symm (.inl i)) (fun i : Fin (2*m) => e.symm (.inl i))).det ≠ 0 := by
  let M := weightedAlternatingValue (2*m+3) tail a x
  have hr : M.rank = 2*m := by
    have h := weightedAlternatingValue_rank_at_pfaffian_zero (m+1) tail a ha x hp
    change M.rank = 2*(m+1)-2 at h
    omega
  have hs : M.transpose = -M := alternatingFromUpper_transpose _ _
  obtain ⟨p, hinj, hdet⟩ := FrobergFour.IncidencePrincipalPivot.exists_principal_minor_rank M hs
  let q := p ∘ (finCongr hr).symm
  have hq : Function.Injective q := hinj.comp (finCongr hr).symm.injective
  obtain ⟨u, hu⟩ := completePrincipalPartition q hq
  have hh : 2*m+3-2*m = 3 := by omega
  let e' : Fin (2*m) ⊕ Fin 3 ≃ Fin (2*m+3) :=
    ((Equiv.sumCongr (Equiv.refl _) (finCongr hh).symm).trans finSumFinEquiv).trans u
  refine ⟨e'.symm, ?_⟩
  have he : (fun i : Fin (2*m) => e' (.inl i)) = q := by
    funext i
    exact hu i
  rw [Equiv.symm_symm, he]
  change (((M.submatrix p p).submatrix (finCongr hr).symm (finCongr hr).symm)).det ≠ 0
  rw [Matrix.det_submatrix_equiv_self]
  exact hdet

omit [CharZero K] in
private theorem fullValueMatrix_skew (m : ℕ) :
    ∀ i j, fullValueMatrix K m i j = -fullValueMatrix K m j i :=
  fun i j => congrArg (fun B => B j i) (alternatingFromUpper_transpose _ _)

/-- The actual generic coefficient-fraction-field quotient is covered by
its top principal localizations. -/
theorem fullWeightedPfaffianFibre_pivots_cover (m : ℕ)
    (tail : Upper (2*m+3) → MvPolynomial (Fin 3) K) :
    Ideal.span (Set.range (fun e : FullPfaffianPivot m =>
      weightedGenericPivot (d := m+1) tail (fullValueMatrix K m) (fullValuePivot K m e))) = ⊤ := by
  apply weightedPfaffianFibre_pivots_cover (d := m+1) tail (fullValueMatrix K m)
    (fun (e : FullPfaffianPivot m) (i : Fin (2*m)) => e.symm (.inl i))
    (fullValueMatrix_skew m)
  intro E _ _ _ a ha x M hp
  dsimp only [M] at hp ⊢
  simpa only [fullValueMatrix, map_alternatingFromUpper, MvPolynomial.eval₂Hom_X',
    weightedAlternatingValue] using weightedFullValue_has_pivot m tail a ha x
      (by simpa only [fullValueMatrix, map_alternatingFromUpper, MvPolynomial.eval₂Hom_X',
        weightedAlternatingValue] using hp)

/-- The finite nonempty generic fibre for full alternating weighted forms
is the spectrum of a field. All chart and incidence hypotheses have been
discharged by the independent constants. -/
theorem fullWeightedPfaffianFibre_isField (m : ℕ)
    (tail : Upper (2*m+3) → MvPolynomial (Fin 3) K)
    [Nontrivial (FullWeightedPfaffianFibre m tail)]
    [Module.Finite (WeightedPfaffianField (Upper (2*m+3)) K) (FullWeightedPfaffianFibre m tail)] :
    IsField (FullWeightedPfaffianFibre m tail) := by
  apply weightedPfaffianFibre_isField_of_charts (d := m+1) tail (fullValueMatrix K m) (fullValuePivot K m)
    (fullValueMatrix_skew m)
  · exact fullWeightedPfaffianFibre_pivots_cover m tail
  · exact fullValueChart_isDomain K m
  · exact fullValueCharts_overlap m

end FrobergFourMixed

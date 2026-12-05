module

public import FrobergFour.Mixed.IncidenceRank
public import FrobergFour.Mixed.CurveIncidenceNumerics
public import FrobergFour.Mixed.GenericRank
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.Data.Matrix.Block
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.SetTheory.Cardinal.ToNat

/-! # Incidence bounds for functionals on a plane curve

Normalizing projective coordinates removes one parameter in each linear
family. The tower law then subtracts the ranks of the retained coefficient
conditions from the absolute dimension of the annihilator stratum.
-/

@[expose] public section

noncomputable section

namespace FrobergFour.Mixed

open Cardinal Matrix Module

variable {H E : Type*} [Field H] [Field E] [Algebra H E]

/-- A normalized coordinate saves one field generator from a basis of the
coordinate span, because that basis can be chosen to contain the unit. -/
theorem trdeg_adjoin_range_le_finrank_span_sub_one {ι : Type*} [Fintype ι]
    (x : ι → E) (hx : ∃ i, x i = 1) :
    Algebra.trdeg H (IntermediateField.adjoin H (Set.range x)) ≤
      ((finrank H (Submodule.span H (Set.range x)) - 1 : ℕ) : Cardinal) := by
  classical
  let W := Submodule.span H (Set.range x)
  have : FiniteDimensional H W := Module.Finite.span_of_finite H (Set.finite_range x)
  obtain ⟨i, hi⟩ := hx
  let w : W := ⟨1, Submodule.subset_span ⟨i, hi⟩⟩
  have hw : w ≠ 0 := fun h => one_ne_zero (congrArg Subtype.val h)
  let S : Submodule H W := H ∙ w
  obtain ⟨V, hV⟩ := Submodule.exists_isCompl S
  have hS : finrank H S = 1 := finrank_span_singleton hw
  have hdim := Submodule.finrank_add_eq_of_isCompl hV
  have hVdim : finrank H V = finrank H W - 1 := by omega
  have : Module.Free H V := Module.Free.of_divisionRing H V
  let b := Module.finBasis H V
  let y := W.subtype ∘ V.subtype ∘ b
  let L := IntermediateField.adjoin H (Set.range y)
  let L' := L.toSubalgebra.toSubmodule.comap W.subtype
  have hS' : S ≤ L' := by
    apply Submodule.span_le.mpr
    rintro _ (rfl : _ = w)
    exact L.one_mem
  have hV' : V ≤ L' := by
    rw [← V.range_subtype, ← Submodule.map_top, ← b.span_eq, Submodule.map_span,
      Submodule.span_le]
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    exact IntermediateField.subset_adjoin H _ ⟨i, rfl⟩
  have htop : (⊤ : Submodule H W) ≤ L' :=
    hV.sup_eq_top ▸ sup_le hS' hV'
  have hle : IntermediateField.adjoin H (Set.range x) ≤ L := by
    apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨i, rfl⟩
    let z : W := ⟨x i, Submodule.subset_span ⟨i, rfl⟩⟩
    exact htop (show z ∈ ⊤ from Submodule.mem_top)
  have hcard : finrank H (Submodule.span H (Set.range y)) ≤ finrank H V := by
    simpa only [Fintype.card_fin, Set.finrank] using (finrank_range_le_card (R := H) y)
  calc
    _ ≤ Algebra.trdeg H L := trdeg_le_of_injective
      (IntermediateField.inclusion hle) (IntermediateField.inclusion hle).injective
    _ ≤ (finrank H (Submodule.span H (Set.range y)) : Cardinal) :=
      trdeg_adjoin_range_le_finrank_span y
    _ ≤ _ := Nat.cast_le.mpr (hcard.trans_eq hVdim)

/-- A projective chart cuts one more parameter from the nullity of a
homogeneous system. -/
theorem trdeg_normalized_solution_le
    {m ι : Type*} [Finite m] [Fintype ι] (A : Matrix m ι H) (x : ι → E)
    (hx : A.map (algebraMap H E) *ᵥ x = 0) (hnorm : ∃ i, x i = 1) :
    Algebra.trdeg H (IntermediateField.adjoin H (Set.range x)) ≤
      ((Fintype.card ι - A.rank - 1 : ℕ) : Cardinal) :=
  (trdeg_adjoin_range_le_finrank_span_sub_one x hnorm).trans
    (Nat.cast_le.mpr (Nat.sub_le_sub_right (finrank_coordinate_span_le_sub_rank A x hx) 1))

private theorem trdeg_normalized_tuple_le {ι : Type*} [Fintype ι] (x : ι → E)
    (hnorm : ∃ i, x i = 1) :
    Algebra.trdeg H (IntermediateField.adjoin H (Set.range x)) ≤
      ((Fintype.card ι - 1 : ℕ) : Cardinal) := by
  have hspan : finrank H (Submodule.span H (Set.range x)) ≤ Fintype.card ι := by
    simpa only [Set.finrank] using (finrank_range_le_card (R := H) x)
  exact (trdeg_adjoin_range_le_finrank_span_sub_one x hnorm).trans
    (Nat.cast_le.mpr (Nat.sub_le_sub_right hspan 1))

/-- Counting the normalized witness and the normalized solutions over its
field bounds the absolute dimension of the stratum. For a degree-`j`
annihilator of a degree-`a` plane curve, the witness count is `N(j)-1`
and the solution count is `a*j-1`. -/
theorem trdeg_annihilator_stratum_le
    {m iL ιY : Type*} [Finite m] [Fintype iL] [Fintype ιY]
    (Y : ιY → E) (point : iL → E) (hY : ∃ i, Y i = 1) (hpoint : ∃ i, point i = 1)
    (A : Matrix m iL (IntermediateField.adjoin H (Set.range Y)))
    (heq : A.map (algebraMap (IntermediateField.adjoin H (Set.range Y)) E) *ᵥ point = 0)
    {d : ℕ} (hn : Fintype.card iL - A.rank ≤ d) :
    Algebra.trdeg H (IntermediateField.adjoin H (Set.range point)) ≤
      (((Fintype.card ιY - 1) + (d - 1) : ℕ) : Cardinal) := by
  let B := IntermediateField.adjoin H (Set.range Y)
  let P := IntermediateField.adjoin B (Set.range point)
  let Q := P.restrictScalars H
  have hle : IntermediateField.adjoin H (Set.range point) ≤ Q :=
    IntermediateField.adjoin_le_iff.mpr (IntermediateField.subset_adjoin B _)
  have hdim : Algebra.trdeg H (IntermediateField.adjoin H (Set.range point)) ≤
      Algebra.trdeg H P := trdeg_le_of_injective
    (IntermediateField.inclusion hle) (IntermediateField.inclusion hle).injective
  have hlin : Algebra.trdeg B P ≤ ((d - 1 : ℕ) : Cardinal) :=
    (trdeg_normalized_solution_le A point heq hpoint).trans
      (Nat.cast_le.mpr (Nat.sub_le_sub_right hn 1))
  refine hdim.trans ?_
  rw [← trdeg_add_eq H B (A := P), Nat.cast_add]
  exact add_le_add (trdeg_normalized_tuple_le Y hY) hlin

private theorem cardinal_le_natSub_of_add_le {c : Cardinal} {n d : ℕ}
    (h : c + (n : Cardinal) ≤ (d : Cardinal)) :
    c ≤ ((d - n : ℕ) : Cardinal) := by
  have hc : c < ℵ₀ := (le_self_add.trans h).trans_lt natCast_lt_aleph0
  rw [← cast_toNat_of_lt_aleph0 hc, ← Nat.cast_add, Nat.cast_le] at h
  rw [← cast_toNat_of_lt_aleph0 hc, Nat.cast_le]
  omega

/-- The relative dimension of a retained-coefficient incidence stratum is
bounded by its absolute functional dimension minus the independent
retained conditions. -/
theorem trdeg_stratum_over_retained_le
    {m ι iL : Type*} [Finite m] [Fintype ι] [Fintype iL]
    (u : ι → E) (hind : AlgebraicIndependent H u) (point : iL → E)
    (A : Matrix m ι (IntermediateField.adjoin H (Set.range point)))
    (heq : A.map (algebraMap (IntermediateField.adjoin H (Set.range point)) E) *ᵥ u = 0)
    {d : ℕ} (hdim : Algebra.trdeg H (IntermediateField.adjoin H (Set.range point)) ≤ (d : Cardinal)) :
    Algebra.trdeg (IntermediateField.adjoin H (Set.range u))
      (IntermediateField.adjoin (IntermediateField.adjoin H (Set.range u)) (Set.range point)) ≤
      ((d - A.rank : ℕ) : Cardinal) := by
  let F := IntermediateField.adjoin H (Set.range u)
  let L := IntermediateField.adjoin H (Set.range point)
  let P := IntermediateField.adjoin F (Set.range point)
  let Q := IntermediateField.adjoin L (Set.range u)
  have he : (P.restrictScalars H) = Q.restrictScalars H :=
    IntermediateField.adjoin_adjoin_comm H _ _
  have htr : Algebra.trdeg H P = Algebra.trdeg H Q :=
    AlgEquiv.trdeg_eq (IntermediateField.equivOfEq he)
  let uF : ι → F := fun i => ⟨u i, IntermediateField.subset_adjoin H _ ⟨i, rfl⟩⟩
  have huF : AlgebraicIndependent H uF := AlgebraicIndependent.of_comp F.val hind
  have hn : (Fintype.card ι : Cardinal) ≤ Algebra.trdeg H F := by
    apply Cardinal.lift_le.mp
    simpa only [Cardinal.mk_fintype, Cardinal.lift_natCast] using huF.lift_cardinalMk_le_trdeg
  have hlin := trdeg_adjoin_range_le_sub_rank A u heq
  have h := calc
    Algebra.trdeg F P + (Fintype.card ι : Cardinal) ≤
        Algebra.trdeg F P + Algebra.trdeg H F := add_le_add le_rfl hn
    _ = Algebra.trdeg H P := by rw [add_comm, trdeg_add_eq]
    _ = Algebra.trdeg H Q := htr
    _ = Algebra.trdeg H L + Algebra.trdeg L Q := (trdeg_add_eq H L).symm
    _ ≤ ((d + (Fintype.card ι - A.rank) : ℕ) : Cardinal) := by
      rw [Nat.cast_add]
      exact add_le_add hdim hlin
  have hbound := cardinal_le_natSub_of_add_le h
  have hrank := Matrix.rank_le_card_width A
  have hsub : d + (Fintype.card ι - A.rank) - Fintype.card ι = d - A.rank := by omega
  simpa only [hsub] using hbound

/-- A pair of normalized tuples over the base field saves two projective
coordinates in the dimension of its compositum. -/
theorem trdeg_adjoin_projective_pair_le {m n : Type*} [Fintype m] [Fintype n]
    (x : m → E) (y : n → E) (hx : ∃ i, x i = 1) (hy : ∃ i, y i = 1) :
    Algebra.trdeg H (IntermediateField.adjoin H (Set.range x ∪ Set.range y)) ≤
      (((Fintype.card m - 1) + (Fintype.card n - 1) : ℕ) : Cardinal) := by
  let F := IntermediateField.adjoin H (Set.range x)
  let P := IntermediateField.adjoin F (Set.range y)
  have he : P.restrictScalars H = IntermediateField.adjoin H (Set.range x ∪ Set.range y) :=
    IntermediateField.adjoin_adjoin_left H _ _
  have htr : Algebra.trdeg H P =
      Algebra.trdeg H (IntermediateField.adjoin H (Set.range x ∪ Set.range y)) :=
    AlgEquiv.trdeg_eq (IntermediateField.equivOfEq he)
  rw [← htr, ← trdeg_add_eq H F (A := P), Nat.cast_add]
  exact add_le_add (trdeg_normalized_tuple_le x hx) (trdeg_normalized_tuple_le y hy)

/-- Two projective points with independent frame parameters contribute the
sum of their free dimensions over the point field. -/
theorem trdeg_adjoin_projective_pair_ge {m n : Type*} [Fintype m] [Fintype n] {d e : ℕ}
    (B : Matrix m (Fin (d + 1)) H) (C : Matrix n (Fin (e + 1)) H)
    (hB : LinearIndependent H B.col) (hC : LinearIndependent H C.col)
    (v : Fin d → E) (w : Fin e → E) (hind : AlgebraicIndependent H (Sum.elim v w))
    (x : m → E) (y : n → E) (u s : E) (hu : u ≠ 0) (hs : s ≠ 0)
    (hx : x = u • (B.map (algebraMap H E) *ᵥ Fin.cons 1 v))
    (hy : y = s • (C.map (algebraMap H E) *ᵥ Fin.cons 1 w)) :
    ((d + e : ℕ) : Cardinal) ≤
      Algebra.trdeg H (IntermediateField.adjoin H (Set.range x ∪ Set.range y)) := by
  let L := IntermediateField.adjoin H (Set.range x ∪ Set.range y)
  have hv : IntermediateField.adjoin H (Set.range v) ≤ L :=
    (adjoin_range_le_of_projective_frame B hB v x u hu hx).trans
      (IntermediateField.adjoin.mono H _ _ Set.subset_union_left)
  have hw : IntermediateField.adjoin H (Set.range w) ≤ L :=
    (adjoin_range_le_of_projective_frame C hC w y s hs hy).trans
      (IntermediateField.adjoin.mono H _ _ Set.subset_union_right)
  let coords : Fin d ⊕ Fin e → L :=
    Sum.elim (fun i => ⟨v i, hv (IntermediateField.subset_adjoin H _ ⟨i, rfl⟩)⟩)
      (fun i => ⟨w i, hw (IntermediateField.subset_adjoin H _ ⟨i, rfl⟩)⟩)
  have hind' : AlgebraicIndependent H coords :=
    AlgebraicIndependent.of_comp L.val (by convert! hind using 1; ext (i | i) <;> rfl)
  simpa only [Cardinal.mk_sum, Cardinal.mk_fin, Cardinal.lift_add, Cardinal.lift_natCast,
    Cardinal.lift_uzero, Nat.cast_add]
    using hind'.lift_cardinalMk_le_trdeg

/-- The dimension inequality of Lemma 4.3 follows by comparing the field of a
functional with the field of the two normalized annihilators and the
functional together. The equations `A` say that the functional vanishes on
the ideal of the two annihilators in the tested degree. -/
theorem trdeg_two_annihilator_stratum_le
    {m iL iY iD : Type*} [Finite m] [Fintype iL] [Fintype iY] [Fintype iD]
    (Y : iY → E) (D : iD → E) (point : iL → E)
    (hY : ∃ i, Y i = 1) (hD : ∃ i, D i = 1) (hpoint : ∃ i, point i = 1)
    (A : Matrix m iL (IntermediateField.adjoin H (Set.range Y ∪ Set.range D)))
    (heq : A.map (algebraMap (IntermediateField.adjoin H (Set.range Y ∪ Set.range D)) E)
      *ᵥ point = 0)
    {d rY rD : ℕ} (hn : Fintype.card iL - A.rank ≤ d) (hd : 0 < d)
    (hYdim : rY < Fintype.card iY) (hDdim : rD < Fintype.card iD)
    (hfiber : (((Fintype.card iY - rY - 1) + (Fintype.card iD - rD - 1) : ℕ) : Cardinal) ≤
      Algebra.trdeg (IntermediateField.adjoin H (Set.range point))
        (IntermediateField.adjoin (IntermediateField.adjoin H (Set.range point))
          (Set.range Y ∪ Set.range D))) :
    Algebra.trdeg H (IntermediateField.adjoin H (Set.range point)) ≤
      ((rY + rD + d - 1 : ℕ) : Cardinal) := by
  let B := IntermediateField.adjoin H (Set.range Y ∪ Set.range D)
  let L := IntermediateField.adjoin H (Set.range point)
  let P := IntermediateField.adjoin B (Set.range point)
  let Q := IntermediateField.adjoin L (Set.range Y ∪ Set.range D)
  have he : (P.restrictScalars H) = Q.restrictScalars H :=
    IntermediateField.adjoin_adjoin_comm H _ _
  have htr : Algebra.trdeg H P = Algebra.trdeg H Q :=
    AlgEquiv.trdeg_eq (IntermediateField.equivOfEq he)
  have hlin : Algebra.trdeg B P ≤ ((d - 1 : ℕ) : Cardinal) :=
    (trdeg_normalized_solution_le A point heq hpoint).trans
      (Nat.cast_le.mpr (Nat.sub_le_sub_right hn 1))
  have hcount :
      Algebra.trdeg H L + (((Fintype.card iY - rY - 1) + (Fintype.card iD - rD - 1) : ℕ) :
        Cardinal) ≤
      (((Fintype.card iY - 1) + (Fintype.card iD - 1) + (d - 1) : ℕ) : Cardinal) := by
    calc
      _ ≤ Algebra.trdeg H L + Algebra.trdeg L Q := add_le_add le_rfl hfiber
      _ = Algebra.trdeg H Q := trdeg_add_eq H L
      _ = Algebra.trdeg H P := htr.symm
      _ = Algebra.trdeg H B + Algebra.trdeg B P := (trdeg_add_eq H B).symm
      _ ≤ _ := by
        rw [Nat.cast_add]
        exact add_le_add (trdeg_adjoin_projective_pair_le Y D hY hD) hlin
  have h := cardinal_le_natSub_of_add_le hcount
  have hsub : (Fintype.card iY - 1) + (Fintype.card iD - 1) + (d - 1) -
      ((Fintype.card iY - rY - 1) + (Fintype.card iD - rD - 1)) = rY + rD + d - 1 := by omega
  simpa only [hsub] using h

/-- The principal-annihilator incidence bound of Section 6.1. The first
matrix expresses vanishing on multiples of the normalized annihilator.
The second expresses the retained coefficient conditions. Their input rank
bounds are the degree quotient dimension and the contraction ranks. -/
theorem curve_rank_stratum_estimate
    {rows rowsRetained iL iY ι : Type*} [Finite rows] [Finite rowsRetained]
    [Fintype iL] [Fintype iY] [Fintype ι]
    {a j m n c : ℕ} {y : ℕ → ℕ} {h : ℚ}
    (hy : ∀ ⦃i s⦄, i ≤ s → s < n → y s ≤ y i)
    (hypos : ∀ i < n, 1 ≤ y i) (hymax : ∀ i < n, y i + 3 ≤ a)
    (hmn : m < n) (hj : 1 ≤ j) (hjm : j ≤ y m) (hh : -2 ≤ h)
    (hc : curveSize a h = (c : ℚ))
    (hprefix : c ≤ ∑ i ∈ Finset.range (m + 1), ternaryNat (y i))
    (hbefore : (∑ i ∈ Finset.range n, quaternaryPredecessorSize (y i)) <
      a * curvePolynomial a h / 6)
    (Y : iY → E) (point : iL → E) (u : ι → E)
    (hY : ∃ i, Y i = 1) (hpoint : ∃ i, point i = 1) (hind : AlgebraicIndependent H u)
    (hYdim : Fintype.card iY = ternaryNat j)
    (A : Matrix rows iL (IntermediateField.adjoin H (Set.range Y)))
    (heq : A.map (algebraMap (IntermediateField.adjoin H (Set.range Y)) E) *ᵥ point = 0)
    (hnull : Fintype.card iL - A.rank ≤ a * j)
    (R : Matrix rowsRetained ι (IntermediateField.adjoin H (Set.range point)))
    (hretained : R.map (algebraMap (IntermediateField.adjoin H (Set.range point)) E) *ᵥ u = 0)
    (hrank : (∑ i ∈ Finset.range m, principalContractionRank (y i) j) ≤ R.rank) :
    let z := c - ∑ i ∈ Finset.range m, ternaryNat (y i)
    let defect := ∑ i ∈ Finset.range n \ Finset.range m, shiftedTernaryNat (y i) j
    defect < z ∧
      Algebra.trdeg (IntermediateField.adjoin H (Set.range u))
        (IntermediateField.adjoin (IntermediateField.adjoin H (Set.range u))
          (Set.range point)) ≤ ((z - 1 - defect : ℕ) : Cardinal) := by
  have ha : 0 < a := by have := hymax m hmn; omega
  have hprod : 0 < a * j := Nat.mul_pos ha (by omega)
  have hYpos : 0 < ternaryNat j := by
    unfold ternaryNat
    exact Nat.choose_pos (by omega)
  have habs := trdeg_annihilator_stratum_le Y point hY hpoint A heq hnull
  rw [hYdim, show (ternaryNat j - 1) + (a * j - 1) =
      a * j + ternaryNat j - 2 by omega] at habs
  have hdom := hrank.trans (rank_le_of_independent_incidence _ R u hind hretained habs)
  have hyj (i : ℕ) (hi : i < m) : j ≤ y i := hjm.trans (hy (by omega) hmn)
  have hstrata := curve_strata_inequality hj hyj hdom
  have hprefixQ : curveSize a h ≤ ∑ i ∈ Finset.range (m + 1), ternarySize (y i) := by
    have h' : (c : ℚ) ≤ ((∑ i ∈ Finset.range (m + 1), ternaryNat (y i) : ℕ) : ℚ) := by
      exact_mod_cast hprefix
    rw [hc]
    simpa only [Nat.cast_sum, cast_ternaryNat] using h'
  have hbudget := curve_numerics hy hypos hymax hmn hj hjm hh hprefixQ hstrata hbefore
  obtain ⟨hdefect, hcodim⟩ := curve_codimension_bound hj hmn.le hdom (hc ▸ hbudget)
  have hrel := trdeg_stratum_over_retained_le u hind point R hretained habs
  exact ⟨hdefect, hrel.trans (Nat.cast_le.mpr ((Nat.sub_le_sub_left hrank _).trans hcodim))⟩

private theorem blockDiagonal_mulVec_coord
    {ι : Type*} {rows cols : ι → Type*} [Fintype ι] [DecidableEq ι] [∀ i, Fintype (cols i)]
    (A : ∀ i, Matrix (rows i) (cols i) H) (u : (Σ i, cols i) → H) (i : ι) (r : rows i) :
    (Matrix.blockDiagonal' A *ᵥ u) ⟨i, r⟩ = (A i *ᵥ (u ∘ Sigma.mk i)) r := by
  simp only [Matrix.mulVec, dotProduct, Function.comp_apply]
  calc
    _ = ∑ j : ι, ∑ x : cols j, Matrix.blockDiagonal' A ⟨i, r⟩ ⟨j, x⟩ * u ⟨j, x⟩ :=
      Fintype.sum_sigma' (fun (j : ι) (x : cols j) =>
        Matrix.blockDiagonal' A ⟨i, r⟩ ⟨j, x⟩ * u ⟨j, x⟩)
    _ = _ := by
      rw [Finset.sum_eq_single i]
      · simp only [Matrix.blockDiagonal'_apply_eq]
      · intro j _ hji
        simp only [Matrix.blockDiagonal'_apply_ne _ _ _ (Ne.symm hji), zero_mul, Finset.sum_const_zero]
      · simp

/-- Independent coefficient blocks impose the sum of their individual
numbers of conditions. -/
theorem rank_blockDiagonal_conditions
    {ι : Type*} {rows cols : ι → Type*} [Fintype ι] [DecidableEq ι] [∀ i, Fintype (cols i)]
    (A : ∀ i, Matrix (rows i) (cols i) H) :
    (Matrix.blockDiagonal' A).rank = ∑ i, (A i).rank := by
  classical
  let S := (Matrix.blockDiagonal' A).mulVecLin.range
  let T := fun i => (A i).mulVecLin.range
  let e : S ≃ₗ[H] ((i : ι) → T i) :=
    { toFun := fun f i => ⟨f.val ∘ Sigma.mk i, by
        obtain ⟨u, hu⟩ := f.property
        refine ⟨u ∘ Sigma.mk i, ?_⟩
        funext r
        exact (blockDiagonal_mulVec_coord A u i r).symm.trans (congrFun hu ⟨i, r⟩)⟩
      invFun := fun f => ⟨fun i => (f i.1).val i.2, by
        choose u hu using fun i => (f i).property
        refine ⟨fun i => u i.1 i.2, ?_⟩
        funext i
        rcases i with ⟨j, r⟩
        exact (blockDiagonal_mulVec_coord A (fun i => u i.1 i.2) j r).trans (congrFun (hu j) r)⟩
      left_inv := fun _ => Subtype.ext rfl
      right_inv := fun _ => funext fun _ => Subtype.ext rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact e.finrank_eq.trans (Module.finrank_pi_fintype H)

/-- The block incidence equation holds exactly when every retained generator
satisfies its individual contraction equation. -/
theorem blockDiagonal_conditions_eq_zero
    {ι : Type*} {rows cols : ι → Type*} [Fintype ι] [DecidableEq ι] [∀ i, Fintype (cols i)]
    (A : ∀ i, Matrix (rows i) (cols i) H) (u : (Σ i, cols i) → E) :
    (Matrix.blockDiagonal' A).map (algebraMap H E) *ᵥ u = 0 ↔
      ∀ i, (A i).map (algebraMap H E) *ᵥ (u ∘ Sigma.mk i) = 0 := by
  rw [Matrix.blockDiagonal'_map _ _ (map_zero (algebraMap H E))]
  constructor
  · intro h i
    funext r
    exact (blockDiagonal_mulVec_coord (fun j => (A j).map (algebraMap H E)) u i r).symm.trans
      (congrFun h ⟨i, r⟩)
  · intro h
    funext ⟨i, r⟩
    exact (blockDiagonal_mulVec_coord (fun j => (A j).map (algebraMap H E)) u i r).trans
      (congrFun (h i) r)

/-- A kernel has a frame whose columns form a basis over the field of the
equations. -/
theorem exists_matrix_kernel_frame {m n : Type*} [Fintype n] (A : Matrix m n H) :
    ∃ B : Matrix n (Fin (Fintype.card n - A.rank)) H,
      LinearIndependent H B.col ∧ A * B = 0 := by
  let U := A.mulVecLin.ker
  have hdim : finrank H U = Fintype.card n - A.rank := by
    have h := A.mulVecLin.finrank_range_add_finrank_ker
    rw [Module.finrank_fintype_fun_eq_card] at h
    change A.rank + finrank H U = _ at h
    omega
  let b := Module.finBasisOfFinrankEq H U hdim
  let B : Matrix n (Fin (Fintype.card n - A.rank)) H := fun i j => (b j).val i
  refine ⟨B, b.linearIndependent.map' U.subtype U.ker_subtype, ?_⟩
  ext i j
  have h : A.mulVecLin (b j).val = 0 := (b j).property
  exact congrFun h i

/-- A kernel frame over the field of the equations remains a kernel frame
after extending the field. -/
theorem range_matrix_kernel_frame_map
    {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n H)
    (B : Matrix n (Fin (Fintype.card n - A.rank)) H)
    (hB : LinearIndependent H B.col) (hAB : A * B = 0) :
    (B.map (algebraMap H E)).mulVecLin.range = (A.map (algebraMap H E)).mulVecLin.ker := by
  let f := algebraMap H E
  have hzero : A.map f * B.map f = 0 := by rw [← Matrix.map_mul, hAB, Matrix.map_zero _ (map_zero f)]
  have hle : (B.map f).mulVecLin.range ≤ (A.map f).mulVecLin.ker := by
    rintro _ ⟨v, rfl⟩
    rw [LinearMap.mem_ker, ← LinearMap.comp_apply, ← Matrix.mulVecLin_mul, hzero,
      Matrix.mulVecLin_zero, LinearMap.zero_apply]
  have hdim := (A.map f).mulVecLin.finrank_range_add_finrank_ker
  rw [Module.finrank_fintype_fun_eq_card] at hdim
  change (A.map f).rank + finrank E (A.map f).mulVecLin.ker = _ at hdim
  rw [FrobergFourMixed.matrix_rank_map_fieldHom] at hdim
  have hBdim : B.rank = Fintype.card n - A.rank := by
    rw [Matrix.rank_eq_finrank_span_cols, finrank_span_eq_card hB, Fintype.card_fin]
  apply Submodule.eq_of_le_of_finrank_eq hle
  change (B.map f).rank = _
  rw [FrobergFourMixed.matrix_rank_map_fieldHom, hBdim]
  omega

private theorem coordinate_mem_of_scaled_frame
    {m n : Type*} [Fintype m] [Fintype n] (B : Matrix m n H)
    (hB : LinearIndependent H B.col) (u : n → E) (point : m → E) (s : E)
    (heq : B.map (algebraMap H E) *ᵥ u = s • point)
    (T : IntermediateField H E) (hs : s ∈ T) (hpoint : ∀ i, point i ∈ T) :
    ∀ i, u i ∈ T := by
  classical
  obtain ⟨C, hC⟩ := exists_matrix_left_inverse_of_independent_cols B hB
  let f := algebraMap H E
  have hinv : C.map f * B.map f = 1 := by
    rw [← Matrix.map_mul, hC, Matrix.map_one _ (map_zero _) (map_one _)]
  have hu : C.map f *ᵥ (s • point) = u := by
    rw [← heq, Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec]
  intro i
  rw [← congrFun hu i]
  apply T.sum_mem
  intro j _
  exact T.mul_mem (T.algebraMap_mem (C i j)) (T.mul_mem hs (hpoint j))

private theorem natCast_sub_le_cardinal_of_le_add {c : Cardinal} {a b : ℕ}
    (h : (a : Cardinal) ≤ c + (b : Cardinal)) :
    ((a - b : ℕ) : Cardinal) ≤ c := by
  by_cases hc : c < ℵ₀
  · rw [← cast_toNat_of_lt_aleph0 hc, ← Nat.cast_add, Nat.cast_le] at h
    rw [← cast_toNat_of_lt_aleph0 hc, Nat.cast_le]
    omega
  · exact natCast_le_aleph0.trans (le_of_not_gt hc)

/-- Choosing two independent affine parameter tuples and then normalizing
each point loses at most two free parameters. This permits a rank witness
from any projective chart. -/
theorem trdeg_normalized_affine_pair_ge
    {m n : Type*} [Fintype m] [Fintype n] {d e : ℕ}
    (B : Matrix m (Fin d) H) (C : Matrix n (Fin e) H)
    (hB : LinearIndependent H B.col) (hC : LinearIndependent H C.col)
    (u : Fin d → E) (v : Fin e → E) (hind : AlgebraicIndependent H (Sum.elim u v))
    (x : m → E) (y : n → E) (s t : E)
    (hx : B.map (algebraMap H E) *ᵥ u = s • x)
    (hy : C.map (algebraMap H E) *ᵥ v = t • y) :
    ((d + e - 2 : ℕ) : Cardinal) ≤
      Algebra.trdeg H (IntermediateField.adjoin H (Set.range x ∪ Set.range y)) := by
  let F := IntermediateField.adjoin H (Set.range x ∪ Set.range y)
  let z : Bool → E := fun b => cond b s t
  let T := IntermediateField.adjoin F (Set.range z)
  let T' := T.restrictScalars H
  have hscale₁ : s ∈ T' := IntermediateField.subset_adjoin F _ ⟨true, rfl⟩
  have hscale₂ : t ∈ T' := IntermediateField.subset_adjoin F _ ⟨false, rfl⟩
  have hX (i : m) : x i ∈ T' :=
    T.algebraMap_mem ⟨x i, IntermediateField.subset_adjoin H _ (Or.inl ⟨i, rfl⟩)⟩
  have hY (i : n) : y i ∈ T' :=
    T.algebraMap_mem ⟨y i, IntermediateField.subset_adjoin H _ (Or.inr ⟨i, rfl⟩)⟩
  let coeff : Fin d ⊕ Fin e → T :=
    Sum.elim (fun i => ⟨u i, coordinate_mem_of_scaled_frame B hB u x s hx T' hscale₁ hX i⟩)
      (fun i => ⟨v i, coordinate_mem_of_scaled_frame C hC v y t hy T' hscale₂ hY i⟩)
  have hind' : AlgebraicIndependent H coeff :=
    AlgebraicIndependent.of_comp (T.val.restrictScalars H)
      (by convert! hind using 1; ext (i | i) <;> rfl)
  have hn : ((d + e : ℕ) : Cardinal) ≤ Algebra.trdeg H T := by
    simpa only [Cardinal.mk_sum, Cardinal.mk_fin, Cardinal.lift_add, Cardinal.lift_natCast,
      Cardinal.lift_uzero, Nat.cast_add] using hind'.lift_cardinalMk_le_trdeg
  have htr : Algebra.trdeg F T ≤ (2 : Cardinal) := by
    refine (trdeg_adjoin_range_le_finrank_span z).trans ?_
    exact Nat.cast_le.mpr (by
      simpa only [Set.finrank, Fintype.card_bool] using finrank_range_le_card (R := F) z)
  have htotal := calc
    ((d + e : ℕ) : Cardinal) ≤ Algebra.trdeg H T := hn
    _ = Algebra.trdeg H F + Algebra.trdeg F T := (trdeg_add_eq H F).symm
    _ ≤ Algebra.trdeg H F + 2 := add_le_add le_rfl htr
  exact natCast_sub_le_cardinal_of_le_add htotal

section CoordinateEquations

variable {R S : Type*} [CommSemiring R] [CommSemiring S]
variable {rows cols ι : Type*} [Fintype ι] [Fintype cols]

/-- The equations on a functional from multiplying by an element with
coordinates `x`. The table records multiplication by each basis element. -/
def witnessConstraintMatrix (T : ι → Matrix rows cols R) (x : ι → R) :
    Matrix rows cols R := fun i j => ∑ k, x k * T k i j

/-- The same multiplication conditions viewed as equations on the element
when the functional is fixed. -/
def parameterConstraintMatrix (T : ι → Matrix rows cols R) (p : cols → R) :
    Matrix rows ι R := fun i k => ∑ j, T k i j * p j

omit [Fintype cols] in
theorem witnessConstraintMatrix_map (f : R →+* S) (T : ι → Matrix rows cols R)
    (x : ι → R) :
    (witnessConstraintMatrix T x).map f =
      witnessConstraintMatrix (fun k => (T k).map f) (f ∘ x) := by
  ext i j
  simp [witnessConstraintMatrix, map_sum, map_mul]

omit [Fintype ι] in
theorem parameterConstraintMatrix_map (f : R →+* S) (T : ι → Matrix rows cols R)
    (p : cols → R) :
    (parameterConstraintMatrix T p).map f =
      parameterConstraintMatrix (fun k => (T k).map f) (f ∘ p) := by
  ext i k
  simp [parameterConstraintMatrix, map_sum, map_mul]

theorem witnessConstraintMatrix_mulVec (T : ι → Matrix rows cols R) (x : ι → R)
    (p : cols → R) :
    witnessConstraintMatrix T x *ᵥ p = parameterConstraintMatrix T p *ᵥ x := by
  ext i
  simp only [Matrix.mulVec, dotProduct, witnessConstraintMatrix, parameterConstraintMatrix]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  ring

omit [Fintype cols] in
theorem witnessConstraintMatrix_smul (T : ι → Matrix rows cols R) (x : ι → R) (s : R) :
    witnessConstraintMatrix T (s • x) = s • witnessConstraintMatrix T x := by
  ext i j
  simp only [witnessConstraintMatrix, Pi.smul_apply, smul_eq_mul, Matrix.smul_apply,
    mul_assoc, Finset.mul_sum]

end CoordinateEquations

/-- A functional satisfies a stacked system exactly when it satisfies both
component systems. -/
theorem fromRows_mulVec_eq_zero_iff
    {m n p : Type*} [Fintype p] (A : Matrix m p H) (B : Matrix n p H) (x : p → H) :
    Matrix.fromRows A B *ᵥ x = 0 ↔ A *ᵥ x = 0 ∧ B *ᵥ x = 0 := by
  rw [Matrix.fromRows_mulVec]
  constructor
  · intro h
    exact ⟨funext (fun i => congrFun h (Sum.inl i)), funext (fun j => congrFun h (Sum.inr j))⟩
  · rintro ⟨hA, hB⟩
    funext i
    cases i with
    | inl i => exact congrFun hA i
    | inr j => exact congrFun hB j

/-- The rank of the combined conditions is invariant under nonzero
rescaling of each of the two witnessing elements. -/
theorem rank_fromRows_smul
    {m n p : Type*} [Fintype p] (A : Matrix m p H) (B : Matrix n p H)
    {s t : H} (hs : s ≠ 0) (ht : t ≠ 0) :
    (Matrix.fromRows (s • A) (t • B)).rank = (Matrix.fromRows A B).rank := by
  have hker :
      (Matrix.fromRows (s • A) (t • B)).mulVecLin.ker =
        (Matrix.fromRows A B).mulVecLin.ker := by
    ext x
    simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply, fromRows_mulVec_eq_zero_iff,
      Matrix.smul_mulVec, smul_eq_zero, hs, ht, false_or]
  have hA := (Matrix.fromRows (s • A) (t • B)).mulVecLin.finrank_range_add_finrank_ker
  have hB := (Matrix.fromRows A B).mulVecLin.finrank_range_add_finrank_ker
  rw [hker] at hA
  change (Matrix.fromRows (s • A) (t • B)).rank + _ = _ at hA
  change (Matrix.fromRows A B).rank + _ = _ at hB
  omega

private theorem adjoin_affine_pair_trdeg_le {m n : Type*} [Fintype m] [Fintype n]
    (y : m → E) (z : n → E) :
    Algebra.trdeg H (IntermediateField.adjoin H (Set.range y ∪ Set.range z)) ≤
      ((Fintype.card m + Fintype.card n : ℕ) : Cardinal) := by
  have hset : Set.range (Sum.elim y z) = Set.range y ∪ Set.range z := by
    ext e
    constructor
    · rintro ⟨i, rfl⟩
      cases i with
      | inl i => exact Or.inl ⟨i, rfl⟩
      | inr i => exact Or.inr ⟨i, rfl⟩
    · rintro (⟨i, rfl⟩ | ⟨i, rfl⟩)
      · exact ⟨Sum.inl i, rfl⟩
      · exact ⟨Sum.inr i, rfl⟩
  rw [← hset]
  exact (trdeg_adjoin_range_le_finrank_span (Sum.elim y z)).trans
    (Nat.cast_le.mpr (by
      simpa only [Fintype.card_sum, Set.finrank] using
        finrank_range_le_card (R := H) (Sum.elim y z)))

private theorem adjoin_affine_pair_trdeg_ge {m n : Type*} [Fintype m] [Fintype n]
    {a b : ℕ} (B : Matrix m (Fin a) H) (C : Matrix n (Fin b) H)
    (hB : LinearIndependent H B.col) (hC : LinearIndependent H C.col)
    (u : Fin a → E) (v : Fin b → E) (hind : AlgebraicIndependent H (Sum.elim u v))
    (Y : m → E) (D : n → E)
    (hY : B.map (algebraMap H E) *ᵥ u = Y) (hD : C.map (algebraMap H E) *ᵥ v = D) :
    ((a + b : ℕ) : Cardinal) ≤
      Algebra.trdeg H (IntermediateField.adjoin H (Set.range Y ∪ Set.range D)) := by
  let L := IntermediateField.adjoin H (Set.range Y ∪ Set.range D)
  have hy (i : m) : Y i ∈ L := IntermediateField.subset_adjoin H _ (Or.inl ⟨i, rfl⟩)
  have hd (i : n) : D i ∈ L := IntermediateField.subset_adjoin H _ (Or.inr ⟨i, rfl⟩)
  have hu : ∀ i, u i ∈ L := coordinate_mem_of_scaled_frame B hB u Y 1
    (by simpa only [one_smul] using hY) L L.one_mem hy
  have hv : ∀ i, v i ∈ L := coordinate_mem_of_scaled_frame C hC v D 1
    (by simpa only [one_smul] using hD) L L.one_mem hd
  let coef : Fin a ⊕ Fin b → L :=
    Sum.elim (fun i => ⟨u i, hu i⟩) (fun i => ⟨v i, hv i⟩)
  have hind' : AlgebraicIndependent H coef :=
    AlgebraicIndependent.of_comp L.val (by convert! hind using 1; ext (i | i) <;> rfl)
  simpa only [Cardinal.mk_sum, Cardinal.mk_fin, Cardinal.lift_add, Cardinal.lift_natCast,
    Cardinal.lift_uzero, Nat.cast_add] using hind'.lift_cardinalMk_le_trdeg

/-- The two-annihilator argument with independent affine parameters for
both annihilators. Normalizing only the functional gives exactly the
projective dimension in Lemma 4.3. -/
theorem trdeg_two_affine_annihilator_stratum_le
    {m iL iY iD : Type*} [Finite m] [Fintype iL] [Fintype iY] [Fintype iD]
    (point : iL → E) (hpoint : ∃ i, point i = 1) (Y : iY → E) (D : iD → E)
    (A : Matrix m iL (IntermediateField.adjoin H (Set.range Y ∪ Set.range D)))
    (heq : A.map (algebraMap (IntermediateField.adjoin H (Set.range Y ∪ Set.range D)) E)
      *ᵥ point = 0)
    {d rY rD : ℕ} (hn : Fintype.card iL - A.rank ≤ d) (hd : 0 < d)
    (hYdim : rY ≤ Fintype.card iY) (hDdim : rD ≤ Fintype.card iD)
    (B : Matrix iY (Fin (Fintype.card iY - rY)) (IntermediateField.adjoin H (Set.range point)))
    (C : Matrix iD (Fin (Fintype.card iD - rD)) (IntermediateField.adjoin H (Set.range point)))
    (hB : LinearIndependent (IntermediateField.adjoin H (Set.range point)) B.col)
    (hC : LinearIndependent (IntermediateField.adjoin H (Set.range point)) C.col)
    (u : Fin (Fintype.card iY - rY) → E) (v : Fin (Fintype.card iD - rD) → E)
    (hfree : AlgebraicIndependent (IntermediateField.adjoin H (Set.range point)) (Sum.elim u v))
    (hY : B.map (algebraMap (IntermediateField.adjoin H (Set.range point)) E) *ᵥ u = Y)
    (hD : C.map (algebraMap (IntermediateField.adjoin H (Set.range point)) E) *ᵥ v = D) :
    Algebra.trdeg H (IntermediateField.adjoin H (Set.range point)) ≤
      ((rY + rD + d - 1 : ℕ) : Cardinal) := by
  let W := IntermediateField.adjoin H (Set.range Y ∪ Set.range D)
  let P := IntermediateField.adjoin H (Set.range point)
  let T := IntermediateField.adjoin W (Set.range point)
  let U := IntermediateField.adjoin P (Set.range Y ∪ Set.range D)
  have he : T.restrictScalars H = U.restrictScalars H :=
    IntermediateField.adjoin_adjoin_comm H _ _
  have htr : Algebra.trdeg H T = Algebra.trdeg H U :=
    AlgEquiv.trdeg_eq (IntermediateField.equivOfEq he)
  have hlin : Algebra.trdeg W T ≤ ((d - 1 : ℕ) : Cardinal) :=
    (trdeg_normalized_solution_le A point heq hpoint).trans
      (Nat.cast_le.mpr (Nat.sub_le_sub_right hn 1))
  have hfiber := adjoin_affine_pair_trdeg_ge B C hB hC u v hfree Y D hY hD
  have hcount := calc
    Algebra.trdeg H P + (((Fintype.card iY - rY) + (Fintype.card iD - rD) : ℕ) :
        Cardinal) ≤ Algebra.trdeg H P + Algebra.trdeg P U := add_le_add le_rfl hfiber
    _ = Algebra.trdeg H U := trdeg_add_eq H P
    _ = Algebra.trdeg H T := htr.symm
    _ = Algebra.trdeg H W + Algebra.trdeg W T := (trdeg_add_eq H W).symm
    _ ≤ ((Fintype.card iY + Fintype.card iD + (d - 1) : ℕ) : Cardinal) := by
      rw [Nat.cast_add]
      exact add_le_add (adjoin_affine_pair_trdeg_le Y D) hlin
  have h := cardinal_le_natSub_of_add_le hcount
  have hsub : Fintype.card iY + Fintype.card iD + (d - 1) -
      ((Fintype.card iY - rY) + (Fintype.card iD - rD)) = rY + rD + d - 1 := by omega
  simpa only [hsub] using h

private theorem matrix_cols_independent_map
    {L : Type*} [Field L] {m n : Type*} [Fintype m] [Fintype n]
    (f : H →+* L) (B : Matrix m n H) (hB : LinearIndependent H B.col) :
    LinearIndependent L (B.map f).col := by
  classical
  obtain ⟨C, hC⟩ := exists_matrix_left_inverse_of_independent_cols B hB
  have hi : C.map f * B.map f = 1 := by
    rw [← Matrix.map_mul, hC, Matrix.map_one _ (map_zero _) (map_one _)]
  have hleft : Function.LeftInverse (C.map f).mulVec (B.map f).mulVec := by
    intro v
    rw [Matrix.mulVec_mulVec, hi, Matrix.one_mulVec]
  exact Matrix.mulVec_injective_iff.mp hleft.injective

/-- With the functional fixed, the coefficient conditions descend to its
coordinate field. -/
def pointConstraintMatrix
    {rows cols ι : Type*} [Fintype cols] (T : ι → Matrix rows cols H) (point : cols → E) :
    Matrix rows ι (IntermediateField.adjoin H (Set.range point)) := by
  let L := IntermediateField.adjoin H (Set.range point)
  exact parameterConstraintMatrix (fun j => (T j).map (algebraMap H L))
    (fun j => ⟨point j, IntermediateField.subset_adjoin H _ ⟨j, rfl⟩⟩)

theorem pointConstraintMatrix_map
    {rows cols ι : Type*} [Fintype cols] (T : ι → Matrix rows cols H) (point : cols → E) :
    (pointConstraintMatrix T point).map (algebraMap (IntermediateField.adjoin H (Set.range point)) E) =
      parameterConstraintMatrix (fun j => (T j).map (algebraMap H E)) point := by
  rw [pointConstraintMatrix, parameterConstraintMatrix_map]
  rfl

/-- With two annihilators fixed, their equations on the functional descend to
the coordinate field of the two annihilators. -/
def pairWitnessConstraintMatrix
    {rY rD cols iY iD : Type*} [Fintype iY] [Fintype iD]
    (TY : iY → Matrix rY cols H) (TD : iD → Matrix rD cols H)
    (Y : iY → E) (D : iD → E) :
    Matrix (rY ⊕ rD) cols (IntermediateField.adjoin H (Set.range Y ∪ Set.range D)) := by
  let L := IntermediateField.adjoin H (Set.range Y ∪ Set.range D)
  exact Matrix.fromRows
    (witnessConstraintMatrix (fun j => (TY j).map (algebraMap H L))
      (fun j => ⟨Y j, IntermediateField.subset_adjoin H _ (Or.inl ⟨j, rfl⟩)⟩))
    (witnessConstraintMatrix (fun j => (TD j).map (algebraMap H L))
      (fun j => ⟨D j, IntermediateField.subset_adjoin H _ (Or.inr ⟨j, rfl⟩)⟩))

theorem pairWitnessConstraintMatrix_map
    {rY rD cols iY iD : Type*} [Fintype iY] [Fintype iD]
    (TY : iY → Matrix rY cols H) (TD : iD → Matrix rD cols H)
    (Y : iY → E) (D : iD → E) :
    (pairWitnessConstraintMatrix TY TD Y D).map
      (algebraMap (IntermediateField.adjoin H (Set.range Y ∪ Set.range D)) E) =
      Matrix.fromRows
        (witnessConstraintMatrix (fun j => (TY j).map (algebraMap H E)) Y)
        (witnessConstraintMatrix (fun j => (TD j).map (algebraMap H E)) D) := by
  rw [pairWitnessConstraintMatrix, Matrix.fromRows_map, witnessConstraintMatrix_map,
    witnessConstraintMatrix_map]
  rfl

private theorem map_pointConstraintMatrix
    {G : Type*} [Field G] [Algebra H G] (f : E →ₐ[H] G)
    {rows cols ι : Type*} [Fintype cols] (T : ι → Matrix rows cols H) (point : cols → E)
    (e : (IntermediateField.adjoin H (Set.range point)) ≃ₐ[H]
      (IntermediateField.adjoin H (Set.range (f ∘ point))))
    (he : ∀ x : IntermediateField.adjoin H (Set.range point), (e x : G) = f (x : E)) :
    (pointConstraintMatrix T point).map e.toRingHom = pointConstraintMatrix T (f ∘ point) := by
  let g := algebraMap (IntermediateField.adjoin H (Set.range (f ∘ point))) G
  apply Matrix.map_injective g.injective
  change ((pointConstraintMatrix T point).map e.toRingHom).map g =
    (pointConstraintMatrix T (f ∘ point)).map g
  change ((pointConstraintMatrix T point).map e.toRingHom).map
    (algebraMap (IntermediateField.adjoin H (Set.range (f ∘ point))) G) = _
  dsimp only [g]
  rw [pointConstraintMatrix_map, Matrix.map_map]
  have hh : ((algebraMap (IntermediateField.adjoin H (Set.range (f ∘ point))) G) ∘
      e.toRingHom : IntermediateField.adjoin H (Set.range point) → G) =
      f ∘ (algebraMap (IntermediateField.adjoin H (Set.range point)) E) := funext he
  rw [hh, ← Matrix.map_map, pointConstraintMatrix_map]
  ext i j
  simp only [parameterConstraintMatrix, Matrix.map_apply, map_sum, map_mul,
    Function.comp_apply, AlgHom.commutes]

/-- The two-annihilator incidence bound with a rank witness. The given
annihilators are specialized values in the two kernels. Independent affine
parameters in bases of those kernels preserve at least the witness rank,
giving the dimension inequality of Lemma 4.3. -/
theorem trdeg_two_annihilator_stratum_le_of_rank_witness
    [Infinite E] {rY rD iL iY iD : Type*}
    [Fintype rY] [Fintype rD] [Fintype iL] [Fintype iY] [Fintype iD]
    (TY : iY → Matrix rY iL H) (TD : iD → Matrix rD iL H)
    (point : iL → E) (hpoint : ∃ i, point i = 1) (Y₀ : iY → E) (D₀ : iD → E)
    (hY : witnessConstraintMatrix (fun j => (TY j).map (algebraMap H E)) Y₀ *ᵥ point = 0)
    (hD : witnessConstraintMatrix (fun j => (TD j).map (algebraMap H E)) D₀ *ᵥ point = 0)
    {d : ℕ} (hd : 0 < d)
    (hnull : Fintype.card iL - (pairWitnessConstraintMatrix TY TD Y₀ D₀).rank ≤ d) :
    Algebra.trdeg H (IntermediateField.adjoin H (Set.range point)) ≤
      (((pointConstraintMatrix TY point).rank + (pointConstraintMatrix TD point).rank +
        d - 1 : ℕ) : Cardinal) := by
  classical
  let L := IntermediateField.adjoin H (Set.range point)
  let AY := pointConstraintMatrix TY point
  let AD := pointConstraintMatrix TD point
  let nY := Fintype.card iY - AY.rank
  let nD := Fintype.card iD - AD.rank
  obtain ⟨BY, hBY, hAYBY⟩ := exists_matrix_kernel_frame AY
  obtain ⟨BD, hBD, hADBD⟩ := exists_matrix_kernel_frame AD
  let jL := algebraMap L E
  have hy : Y₀ ∈ (AY.map jL).mulVecLin.ker := by
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply,
      show AY.map jL = _ from pointConstraintMatrix_map TY point, ← witnessConstraintMatrix_mulVec]
    exact hY
  have hd₀ : D₀ ∈ (AD.map jL).mulVecLin.ker := by
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply,
      show AD.map jL = _ from pointConstraintMatrix_map TD point, ← witnessConstraintMatrix_mulVec]
    exact hD
  rw [← range_matrix_kernel_frame_map AY BY hBY hAYBY] at hy
  rw [← range_matrix_kernel_frame_map AD BD hBD hADBD] at hd₀
  obtain ⟨u₀, hu₀⟩ := hy
  obtain ⟨v₀, hv₀⟩ := hd₀
  change (BY.map jL) *ᵥ u₀ = Y₀ at hu₀
  change (BD.map jL) *ᵥ v₀ = D₀ at hv₀
  let σ := Fin nY ⊕ Fin nD
  let R := MvPolynomial σ E
  let G := FractionRing R
  let inc := algebraMap R G
  let f := IsScalarTower.toAlgHom H E G
  let p := f ∘ point
  let L' := IntermediateField.adjoin H (Set.range p)
  have hL : L.map f = L' := by
    change (IntermediateField.adjoin H (Set.range point)).map f = _
    rw [IntermediateField.adjoin_map, ← Set.range_comp]
  let e := (L.equivMap f).trans (IntermediateField.equivOfEq hL)
  have he (x : L) : (e x : G) = f (x : E) := rfl
  let X := MvPolynomial.X (R := E) (σ := σ)
  let Ypoly : iY → R := (BY.map jL).map MvPolynomial.C *ᵥ (X ∘ Sum.inl)
  let Dpoly : iD → R := (BD.map jL).map MvPolynomial.C *ᵥ (X ∘ Sum.inr)
  let TYR : iY → Matrix rY iL R := fun j => ((TY j).map (algebraMap H E)).map MvPolynomial.C
  let TDR : iD → Matrix rD iL R := fun j => ((TD j).map (algebraMap H E)).map MvPolynomial.C
  let M := Matrix.fromRows (witnessConstraintMatrix TYR Ypoly)
    (witnessConstraintMatrix TDR Dpoly)
  let ev := MvPolynomial.eval (Sum.elim u₀ v₀ : σ → E)
  have hYev : ev ∘ Ypoly = Y₀ := by
    funext i
    change ev (((BY.map jL).map MvPolynomial.C *ᵥ (X ∘ Sum.inl)) i) = _
    rw [RingHom.map_mulVec]
    simpa only [ev, X, Matrix.map_map, Function.comp_def, MvPolynomial.eval_C, MvPolynomial.eval_X,
      Sum.elim_inl] using congrFun hu₀ i
  have hDev : ev ∘ Dpoly = D₀ := by
    funext i
    change ev (((BD.map jL).map MvPolynomial.C *ᵥ (X ∘ Sum.inr)) i) = _
    rw [RingHom.map_mulVec]
    simpa only [ev, X, Matrix.map_map, Function.comp_def, MvPolynomial.eval_C, MvPolynomial.eval_X,
      Sum.elim_inr] using congrFun hv₀ i
  have hspec : M.map ev = (pairWitnessConstraintMatrix TY TD Y₀ D₀).map
      (algebraMap (IntermediateField.adjoin H (Set.range Y₀ ∪ Set.range D₀)) E) := by
    dsimp only [M]
    rw [Matrix.fromRows_map, witnessConstraintMatrix_map, witnessConstraintMatrix_map,
      hYev, hDev, pairWitnessConstraintMatrix_map]
    have h₁ : (fun j => (TYR j).map ev) = fun j => (TY j).map (algebraMap H E) := by
      funext j
      ext i k
      simp only [TYR, ev, Matrix.map_apply, MvPolynomial.eval_C]
    have h₂ : (fun j => (TDR j).map ev) = fun j => (TD j).map (algebraMap H E) := by
      funext j
      ext i k
      simp only [TDR, ev, Matrix.map_apply, MvPolynomial.eval_C]
    rw [h₁, h₂]
  have hrank := FrobergFourMixed.specialization_rank_le_fraction_rank (F := G) M
    (RingHom.id E) (Sum.elim u₀ v₀)
  change (M.map ev).rank ≤ (M.map inc).rank at hrank
  rw [hspec, FrobergFourMixed.matrix_rank_map_fieldHom] at hrank
  let vars : σ → G := inc ∘ X
  let Y := inc ∘ Ypoly
  let D := inc ∘ Dpoly
  let BY' := BY.map e.toRingHom
  let BD' := BD.map e.toRingHom
  let KY := algebraMap L' G
  have hYraw : BY'.map KY *ᵥ (vars ∘ Sum.inl) = Y := by
    have hcoeff : BY'.map KY = ((BY.map jL).map MvPolynomial.C).map inc := by
      ext j k
      exact (he (BY j k)).trans (IsScalarTower.algebraMap_apply E R G _)
    funext i
    change _ = inc (((BY.map jL).map MvPolynomial.C *ᵥ (X ∘ Sum.inl)) i)
    rw [RingHom.map_mulVec, ← hcoeff]
    rfl
  have hDraw : BD'.map KY *ᵥ (vars ∘ Sum.inr) = D := by
    have hcoeff : BD'.map KY = ((BD.map jL).map MvPolynomial.C).map inc := by
      ext j k
      exact (he (BD j k)).trans (IsScalarTower.algebraMap_apply E R G _)
    funext i
    change _ = inc (((BD.map jL).map MvPolynomial.C *ᵥ (X ∘ Sum.inr)) i)
    rw [RingHom.map_mulVec, ← hcoeff]
    rfl
  have hnorm : ∃ i, p i = 1 := by
    obtain ⟨i, hi⟩ := hpoint
    exact ⟨i, by change f (point i) = 1; rw [hi, map_one]⟩
  let A := pairWitnessConstraintMatrix TY TD Y D
  let jW := algebraMap (IntermediateField.adjoin H (Set.range Y ∪ Set.range D)) G
  have hAmap : A.map jW = M.map inc := by
    dsimp only [A, M]
    rw [pairWitnessConstraintMatrix_map, Matrix.fromRows_map, witnessConstraintMatrix_map,
      witnessConstraintMatrix_map]
    rfl
  have hnullA : Fintype.card iL - A.rank ≤ d := by
    rw [← FrobergFourMixed.matrix_rank_map_fieldHom jW A, hAmap]
    exact (Nat.sub_le_sub_left hrank _).trans hnull
  have hAY' := map_pointConstraintMatrix f TY point e he
  have hAD' := map_pointConstraintMatrix f TD point e he
  have hAY₀ : (AY.map e.toRingHom).map KY * BY'.map KY = 0 := by
    rw [← Matrix.map_mul, ← Matrix.map_mul, hAYBY, Matrix.map_zero _ (map_zero e.toRingHom),
      Matrix.map_zero _ (map_zero KY)]
  have hAD₀ : (AD.map e.toRingHom).map KY * BD'.map KY = 0 := by
    rw [← Matrix.map_mul, ← Matrix.map_mul, hADBD, Matrix.map_zero _ (map_zero e.toRingHom),
      Matrix.map_zero _ (map_zero KY)]
  have heq : A.map jW *ᵥ p = 0 := by
    dsimp only [A, jW]
    rw [pairWitnessConstraintMatrix_map, fromRows_mulVec_eq_zero_iff,
      witnessConstraintMatrix_mulVec, witnessConstraintMatrix_mulVec,
      ← pointConstraintMatrix_map TY p, ← pointConstraintMatrix_map TD p,
      ← hAY', ← hAD', ← hYraw, ← hDraw, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    rw [hAY₀, hAD₀, Matrix.zero_mulVec, Matrix.zero_mulVec]
    exact ⟨rfl, rfl⟩
  have hiVar := (fraction_field_variables (K := E) (L := G) (σ := σ)).1
  have hfree : AlgebraicIndependent L' (Sum.elim (vars ∘ Sum.inl) (vars ∘ Sum.inr)) := by
    have hLind := hiVar.restrictScalars (algebraMap L E).injective
    have hcomm : (algebraMap L' G).comp e.toRingHom =
        (RingHom.id G).comp (algebraMap L G) := RingHom.ext fun x => by
      change (e x : G) = algebraMap L G x
      exact (he x).trans (IsScalarTower.algebraMap_apply L E G x).symm
    have h := hLind.ringHom_of_comp_eq e.toRingHom (RingHom.id G) e.surjective
      Function.injective_id hcomm
    convert! h using 1
    ext (i | i) <;> rfl
  rw [AlgEquiv.trdeg_eq e]
  exact trdeg_two_affine_annihilator_stratum_le p hnorm Y D A heq hnullA hd
    (Matrix.rank_le_card_width AY) (Matrix.rank_le_card_width AD) BY' BD'
    (matrix_cols_independent_map e.toRingHom BY hBY) (matrix_cols_independent_map e.toRingHom BD hBD)
    (vars ∘ Sum.inl) (vars ∘ Sum.inr) hfree hYraw hDraw

end FrobergFour.Mixed

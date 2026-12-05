module

public import Mathlib.FieldTheory.FinTrdeg
public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Transcendence degree under linear constraints

Linear incidence equations restrict the transcendence degree of their
parameters by at least their rank. This proof works over an arbitrary
coefficient field and applies the tower law to the field of the witness.
-/

@[expose] public section

noncomputable section

namespace FrobergFour.Mixed

open Algebra Cardinal Matrix Module
open scoped IntermediateField.algebraAdjoinAdjoin

variable {H E : Type*} [Field H] [Field E] [Algebra H E]

/-- A basis of the coefficient span generates a field containing the tuple. -/
theorem trdeg_adjoin_range_le_finrank_span {ι : Type*} [Fintype ι] (x : ι → E) :
    Algebra.trdeg H (IntermediateField.adjoin H (Set.range x)) ≤
      (finrank H (Submodule.span H (Set.range x)) : Cardinal) := by
  classical
  let W := Submodule.span H (Set.range x)
  have : FiniteDimensional H W := Module.Finite.span_of_finite H (Set.finite_range x)
  let b := Module.finBasis H W
  let y := W.subtype ∘ b
  let L := IntermediateField.adjoin H (Set.range y)
  have hspan : Submodule.span H (Set.range y) = W := by
    rw [show Set.range y = W.subtype '' Set.range b from Set.range_comp _ _,
      ← Submodule.map_span, b.span_eq, Submodule.map_top, Submodule.range_subtype]
  have hW : W ≤ L.toSubalgebra.toSubmodule := by
    rw [← hspan, Submodule.span_le]
    exact IntermediateField.subset_adjoin H _
  have hle : IntermediateField.adjoin H (Set.range x) ≤ L :=
    IntermediateField.adjoin_le_iff.mpr (fun _ hx => hW (Submodule.subset_span hx))
  let B := Algebra.adjoin H (Set.range y)
  have htr : Algebra.trdeg H L = Algebra.trdeg H B := by
    have hzero : Algebra.trdeg B L = 0 :=
      trdeg_eq_zero_iff.mpr (inferInstance : Algebra.IsAlgebraic B L)
    simpa only [hzero, add_zero] using (trdeg_add_eq H B (A := L)).symm
  have hbound : Algebra.trdeg H B ≤ (finrank H W : Cardinal) := by
    change Algebra.trdeg H (Algebra.adjoin H (Set.range y)) ≤ _
    rw [Algebra.adjoin_range_eq_range_aeval]
    have h := lift_trdeg_le_of_surjective (MvPolynomial.aeval (R := H) y).rangeRestrict
      (AlgHom.rangeRestrict_surjective _)
    apply Cardinal.lift_le.mp
    simpa only [MvPolynomial.trdeg_of_isDomain, Cardinal.mk_fin, Cardinal.lift_natCast] using h
  calc
    _ ≤ Algebra.trdeg H L := trdeg_le_of_injective
      (IntermediateField.inclusion hle) (IntermediateField.inclusion hle).injective
    _ = Algebra.trdeg H B := htr
    _ ≤ _ := hbound

/-- Linear relations among the coordinates bound their linear span by the
nullity of the matrix of relations. -/
theorem finrank_coordinate_span_le_sub_rank
    {m ι : Type*} [Finite m] [Fintype ι] (A : Matrix m ι H) (x : ι → E)
    (hx : A.map (algebraMap H E) *ᵥ x = 0) :
    finrank H (Submodule.span H (Set.range x)) ≤ Fintype.card ι - A.rank := by
  classical
  let f := Fintype.linearCombination H x
  have hker : Submodule.span H (Set.range A.row) ≤ f.ker := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    change f (A.row i) = 0
    simpa only [f, Fintype.linearCombination_apply, Algebra.smul_def, Matrix.mulVec,
      dotProduct, Matrix.map_apply, Matrix.row_apply, Pi.zero_apply] using congrFun hx i
  have hrank : A.rank ≤ finrank H f.ker := by
    rw [Matrix.rank_eq_finrank_span_row]
    exact Submodule.finrank_mono hker
  have hnull := f.finrank_range_add_finrank_ker
  rw [Module.finrank_fintype_fun_eq_card] at hnull
  rw [← Fintype.range_linearCombination]
  change finrank H f.range ≤ _
  omega

/-- A matrix of rank `r` bounds the number of algebraically independent
coordinates of any solution of its homogeneous system by `n-r`. -/
theorem trdeg_adjoin_range_le_sub_rank
    {m ι : Type*} [Finite m] [Fintype ι] (A : Matrix m ι H) (x : ι → E)
    (hx : A.map (algebraMap H E) *ᵥ x = 0) :
    Algebra.trdeg H (IntermediateField.adjoin H (Set.range x)) ≤
      ((Fintype.card ι - A.rank : ℕ) : Cardinal) :=
  (trdeg_adjoin_range_le_finrank_span x).trans
    (Nat.cast_le.mpr (finrank_coordinate_span_le_sub_rank A x hx))

/-- If the solution coordinates generate the ambient extension, the same
bound holds for that extension. -/
theorem trdeg_le_sub_rank_of_adjoin_eq_top
    {m ι : Type*} [Finite m] [Fintype ι] (A : Matrix m ι H) (x : ι → E)
    (hx : A.map (algebraMap H E) *ᵥ x = 0)
    (hgen : IntermediateField.adjoin H (Set.range x) = ⊤) :
    Algebra.trdeg H E ≤ ((Fintype.card ι - A.rank : ℕ) : Cardinal) := by
  have h := trdeg_adjoin_range_le_sub_rank A x hx
  rw [hgen, AlgEquiv.trdeg_eq (IntermediateField.topEquiv : (⊤ : IntermediateField H E) ≃ₐ[H] E)]
    at h
  exact h

section Incidence

universe v

variable {K : Type*} {F L M : Type v} [Field K] [Field F] [Field L] [Field M]
  [Algebra K F] [Algebra K L] [Algebra K M] [Algebra F M] [Algebra L M]
  [IsScalarTower K F M] [IsScalarTower K L M]

/-- Transcendence-degree form of the incidence dimension inequality. The field
`F` carries the independent parameters, `L` carries the witness coordinates,
and `M` is generated over `L` by the parameters. -/
theorem incidence_rank_add_le
    {m ι : Type*} [Finite m] [Fintype ι] (A : Matrix m ι L) (u : ι → F)
    (hind : AlgebraicIndependent K u)
    (heq : A.map (algebraMap L M) *ᵥ (algebraMap F M ∘ u) = 0)
    (hgen : IntermediateField.adjoin L (Set.range (algebraMap F M ∘ u)) = ⊤)
    {fiber dim : ℕ} (hfiber : (fiber : Cardinal) ≤ Algebra.trdeg F M)
    (hdim : Algebra.trdeg K L ≤ (dim : Cardinal)) :
    fiber + A.rank ≤ dim := by
  have hbase : (Fintype.card ι : Cardinal) ≤ Algebra.trdeg K F := by
    apply Cardinal.lift_le.mp
    simpa only [Cardinal.mk_fintype, Cardinal.lift_natCast] using hind.lift_cardinalMk_le_trdeg
  have hlin := trdeg_le_sub_rank_of_adjoin_eq_top A _ heq hgen
  have hsum :
      ((Fintype.card ι + fiber : ℕ) : Cardinal) ≤
        ((dim + (Fintype.card ι - A.rank) : ℕ) : Cardinal) := by
    calc
      _ ≤ Algebra.trdeg K F + Algebra.trdeg F M := by
        simpa only [Nat.cast_add] using add_le_add hbase hfiber
      _ = Algebra.trdeg K M := trdeg_add_eq K F (A := M)
      _ = Algebra.trdeg K L + Algebra.trdeg L M := (trdeg_add_eq K L (A := M)).symm
      _ ≤ _ := by simpa only [Nat.cast_add] using add_le_add hdim hlin
  have hsumNat := Nat.cast_le.mp hsum
  have hrank := Matrix.rank_le_card_width A
  omega

/-- Proposition 4.2's incidence count with the projective dimension bounds
stated as transcendence degrees. -/
theorem coker_le_of_projective_incidence
    {m ι : Type*} [Finite m] [Fintype ι] (A : Matrix m ι L) (u : ι → F)
    (hind : AlgebraicIndependent K u)
    (heq : A.map (algebraMap L M) *ᵥ (algebraMap F M ∘ u) = 0)
    (hgen : IntermediateField.adjoin L (Set.range (algebraMap F M ∘ u)) = ⊤)
    {c z k D : ℕ} (hD : D < z) (hc : 0 < c)
    (hrank : k - D ≤ A.rank) (hfiber : ((c - 1 : ℕ) : Cardinal) ≤ Algebra.trdeg F M)
    (hdim : Algebra.trdeg K L ≤ ((z - 1 - D : ℕ) : Cardinal)) :
    c ≤ z - k := by
  have h := incidence_rank_add_le A u hind heq hgen hfiber hdim
  omega

/-- Independent parameters cannot satisfy more independent linear constraints
than the transcendence degree of the witness field. This form of the
incidence bound is used to exclude rank-loss strata at a generic point. -/
theorem rank_le_of_independent_incidence
    {K : Type*} [Field K] [Algebra K E]
    {m ι : Type*} [Finite m] [Fintype ι]
    (L : IntermediateField K E) (A : Matrix m ι L) (u : ι → E)
    (hind : AlgebraicIndependent K u) (heq : A.map (algebraMap L E) *ᵥ u = 0)
    {d : ℕ} (hdim : Algebra.trdeg K L ≤ (d : Cardinal)) :
    A.rank ≤ d := by
  let S := IntermediateField.adjoin L (Set.range u)
  let uS : ι → S := fun i => ⟨u i, IntermediateField.subset_adjoin L _ ⟨i, rfl⟩⟩
  have huS : AlgebraicIndependent K uS :=
    AlgebraicIndependent.of_comp (S.val.restrictScalars K) hind
  have hn : (Fintype.card ι : Cardinal) ≤ Algebra.trdeg K S := by
    apply Cardinal.lift_le.mp
    simpa only [Cardinal.mk_fintype, Cardinal.lift_natCast] using huS.lift_cardinalMk_le_trdeg
  have hlin := trdeg_adjoin_range_le_sub_rank A u heq
  have h : (Fintype.card ι : Cardinal) ≤ ((d + (Fintype.card ι - A.rank) : ℕ) : Cardinal) := by
    calc
      _ ≤ Algebra.trdeg K S := hn
      _ = Algebra.trdeg K L + Algebra.trdeg L S := (trdeg_add_eq K L (A := S)).symm
      _ ≤ _ := by simpa only [Nat.cast_add] using add_le_add hdim hlin
  have hrank := Matrix.rank_le_card_width A
  have hNat := Nat.cast_le.mp h
  omega

end Incidence

section Projective

/-- A matrix with independent columns has a left inverse. -/
theorem exists_matrix_left_inverse_of_independent_cols
    {m ι : Type*} [Fintype m] [Fintype ι] [DecidableEq ι] (B : Matrix m ι H)
    (hB : LinearIndependent H B.col) :
    ∃ C : Matrix ι m H, C * B = 1 := by
  classical
  have hker : B.mulVecLin.ker = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro x hx
    ext i
    have hsum : ∑ j, x j • B.col j = 0 := by
      ext p
      have hxp : (B *ᵥ x) p = 0 := congrFun hx p
      simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.col_apply, Pi.zero_apply,
        mul_comm (x _) (B _ _), Matrix.mulVec, dotProduct] using hxp
    exact Fintype.linearIndependent_iff.mp hB x hsum i
  obtain ⟨left, hleft⟩ := B.mulVecLin.exists_leftInverse_of_injective hker
  refine ⟨left.toMatrix', ?_⟩
  apply Matrix.toLin'.injective
  rw [Matrix.toLin'_mul, Matrix.toLin'_toMatrix', Matrix.toLin'_apply',
    Matrix.toLin'_one, hleft]

/-- An independent frame and any free parameters define a point on at least
one standard projective chart. -/
theorem exists_normalized_projective_frame
    {m : Type*} [Fintype m] {c : ℕ} (B : Matrix m (Fin (c + 1)) H)
    (hB : LinearIndependent H B.col) (v : Fin c → E) :
    ∃ (point : m → E) (s : E), s ≠ 0 ∧
      point = s • (B.map (algebraMap H E) *ᵥ Fin.cons 1 v) ∧ ∃ i, point i = 1 := by
  classical
  obtain ⟨C, hC⟩ := exists_matrix_left_inverse_of_independent_cols B hB
  let f := algebraMap H E
  have hCf : C.map f * B.map f = 1 := by
    rw [← Matrix.map_mul, hC, Matrix.map_one _ (map_zero _) (map_one _)]
  let x := Fin.cons (α := fun _ => E) 1 v
  let w := B.map f *ᵥ x
  have hw : w ≠ 0 := by
    intro h
    have hx : C.map f *ᵥ w = x := by
      rw [show w = B.map f *ᵥ x from rfl, Matrix.mulVec_mulVec, hCf, Matrix.one_mulVec]
    rw [h, Matrix.mulVec_zero] at hx
    exact zero_ne_one (congrFun hx 0)
  have hn : ∃ i, w i ≠ 0 := by
    by_contra! h
    exact hw (funext h)
  obtain ⟨i, hi⟩ := hn
  refine ⟨(w i)⁻¹ • w, (w i)⁻¹, inv_ne_zero hi, rfl, i, ?_⟩
  exact inv_mul_cancel₀ hi

/-- The field of projective coordinates contains the free coordinates of the
point in any independent frame. Normalization by a nonzero scalar does not
affect recovery of those coordinates. -/
theorem adjoin_range_le_of_projective_frame
    {m : Type*} [Fintype m] {c : ℕ} (B : Matrix m (Fin (c + 1)) H)
    (hB : LinearIndependent H B.col) (v : Fin c → E) (point : m → E) (s : E)
    (hs : s ≠ 0) (hpoint : point = s • (B.map (algebraMap H E) *ᵥ Fin.cons 1 v)) :
    IntermediateField.adjoin H (Set.range v) ≤ IntermediateField.adjoin H (Set.range point) := by
  classical
  obtain ⟨C, hC⟩ := exists_matrix_left_inverse_of_independent_cols B hB
  let f := algebraMap H E
  have hCf : C.map f * B.map f = 1 := by
    rw [← Matrix.map_mul, hC, Matrix.map_one _ (map_zero _) (map_one _)]
  have hcoef : C.map f *ᵥ point = s • Fin.cons 1 v := by
    rw [hpoint, Matrix.mulVec_smul, Matrix.mulVec_mulVec, hCf, Matrix.one_mulVec]
  let L := IntermediateField.adjoin H (Set.range point)
  have hmem (i : Fin (c + 1)) : (C.map f *ᵥ point) i ∈ L := by
    apply L.sum_mem
    intro j _
    exact L.mul_mem (L.algebraMap_mem (C i j)) (IntermediateField.subset_adjoin H _ ⟨j, rfl⟩)
  have hs_mem : s ∈ L := by
    simpa only [hcoef, Pi.smul_apply, Fin.cons_zero, smul_eq_mul, mul_one] using hmem 0
  apply IntermediateField.adjoin_le_iff.mpr
  rintro _ ⟨i, rfl⟩
  have hi : s * v i ∈ L := by
    simpa only [hcoef, Pi.smul_apply, Fin.cons_succ, smul_eq_mul] using hmem i.succ
  change v i ∈ L
  simpa only [inv_mul_cancel_left₀ hs] using L.mul_mem (L.inv_mem hs_mem) hi

/-- On a coordinate chart, normalized coordinates of a framed point generate
exactly the same extension as its free parameters. -/
theorem adjoin_range_eq_of_normalized_projective_frame
    {m : Type*} [Fintype m] {c : ℕ} (B : Matrix m (Fin (c + 1)) H)
    (hB : LinearIndependent H B.col) (v : Fin c → E) (point : m → E) (s : E)
    (hs : s ≠ 0) (hpoint : point = s • (B.map (algebraMap H E) *ᵥ Fin.cons 1 v))
    (hchart : ∃ i, point i = 1) :
    IntermediateField.adjoin H (Set.range point) = IntermediateField.adjoin H (Set.range v) := by
  let L := IntermediateField.adjoin H (Set.range v)
  let w := B.map (algebraMap H E) *ᵥ Fin.cons 1 v
  have hmem (i : m) : w i ∈ L := by
    change (∑ j, algebraMap H E (B i j) * Fin.cons (α := fun _ => E) 1 v j) ∈ L
    apply L.sum_mem
    intro j _
    apply L.mul_mem (L.algebraMap_mem (B i j))
    cases j using Fin.cases with
    | zero => exact L.one_mem
    | succ j => exact IntermediateField.subset_adjoin H _ ⟨j, rfl⟩
  obtain ⟨i, hi⟩ := hchart
  have hsw : s * w i = 1 := by
    simpa only [hpoint, Pi.smul_apply, smul_eq_mul, w] using hi
  have hs_mem : s ∈ L := eq_inv_of_mul_eq_one_left hsw ▸ L.inv_mem (hmem i)
  apply le_antisymm _ (adjoin_range_le_of_projective_frame B hB v point s hs hpoint)
  apply IntermediateField.adjoin_le_iff.mpr
  rintro _ ⟨j, rfl⟩
  change point j ∈ L
  simpa only [hpoint, Pi.smul_apply, smul_eq_mul, w] using L.mul_mem hs_mem (hmem j)

/-- A point with independent ratios in an independent frame contributes one
unit of transcendence degree for each free projective coordinate. -/
theorem trdeg_projective_frame_ge
    {m : Type*} [Fintype m] {c : ℕ} (B : Matrix m (Fin (c + 1)) H)
    (hB : LinearIndependent H B.col) (v : Fin c → E) (hind : AlgebraicIndependent H v)
    (point : m → E) (s : E) (hs : s ≠ 0)
    (hpoint : point = s • (B.map (algebraMap H E) *ᵥ Fin.cons 1 v)) :
    (c : Cardinal) ≤ Algebra.trdeg H (IntermediateField.adjoin H (Set.range point)) := by
  let L := IntermediateField.adjoin H (Set.range point)
  have hle := adjoin_range_le_of_projective_frame B hB v point s hs hpoint
  let vL : Fin c → L := fun i => ⟨v i, hle (IntermediateField.subset_adjoin H _ ⟨i, rfl⟩)⟩
  have hind' : AlgebraicIndependent H vL := AlgebraicIndependent.of_comp L.val hind
  apply Cardinal.lift_le.mp
  simpa only [Cardinal.mk_fin, Cardinal.lift_natCast] using hind'.lift_cardinalMk_le_trdeg

/-- Projective coordinates on a chart of an independent frame have the
expected transcendence degree when the free parameters are independent. -/
theorem trdeg_normalized_projective_frame
    {m : Type*} [Fintype m] {c : ℕ} (B : Matrix m (Fin (c + 1)) H)
    (hB : LinearIndependent H B.col) (v : Fin c → E) (hind : AlgebraicIndependent H v)
    (point : m → E) (s : E) (hs : s ≠ 0)
    (hpoint : point = s • (B.map (algebraMap H E) *ᵥ Fin.cons 1 v))
    (hchart : ∃ i, point i = 1) :
    Algebra.trdeg H (IntermediateField.adjoin H (Set.range point)) = (c : Cardinal) := by
  apply le_antisymm _ (trdeg_projective_frame_ge B hB v hind point s hs hpoint)
  rw [adjoin_range_eq_of_normalized_projective_frame B hB v point s hs hpoint hchart]
  exact (trdeg_adjoin_range_le_finrank_span v).trans
    (Nat.cast_le.mpr (by
      simpa only [Fintype.card_fin, Set.finrank] using finrank_range_le_card (R := H) v))

end Projective

section FractionVariables

/-- The images of the variables in a rational function field form an
algebraically independent family and generate the field. -/
theorem fraction_field_variables {K L σ : Type*} [Field K] [Field L]
    [Algebra K L] [Algebra (MvPolynomial σ K) L]
    [IsScalarTower K (MvPolynomial σ K) L] [IsFractionRing (MvPolynomial σ K) L] :
    let x : σ → L := algebraMap (MvPolynomial σ K) L ∘ MvPolynomial.X
    AlgebraicIndependent K x ∧ IntermediateField.adjoin K (Set.range x) = ⊤ := by
  classical
  let f := IsScalarTower.toAlgHom K (MvPolynomial σ K) L
  let x : σ → L := f ∘ MvPolynomial.X
  let U := IntermediateField.adjoin K (Set.range x)
  change AlgebraicIndependent K x ∧ U = ⊤
  refine ⟨(f.algebraicIndependent_iff (IsFractionRing.injective _ _)).mpr
    (MvPolynomial.algebraicIndependent_X σ K), ?_⟩
  let xU : σ → U := fun i => ⟨x i, IntermediateField.subset_adjoin K _ ⟨i, rfl⟩⟩
  let e := MvPolynomial.aeval (R := K) xU
  have he : U.val.comp e = f := by
    apply MvPolynomial.algHom_ext
    intro i
    change U.val (MvPolynomial.aeval (R := K) xU (MvPolynomial.X i)) = _
    rw [MvPolynomial.aeval_X]
    rfl
  have hmem (p : MvPolynomial σ K) : f p ∈ U := by
    rw [← he]
    exact (e p).property
  apply _root_.eq_top_iff.mpr
  intro y _
  obtain ⟨a, b, _, rfl⟩ := IsFractionRing.div_surjective (MvPolynomial σ K) y
  exact U.div_mem (hmem a) (hmem b)

end FractionVariables

/-- Either coordinate set can be adjoined first when two sets generate the
ambient field together. -/
theorem adjoin_adjoin_eq_top_comm (S T : Set E)
    (h : IntermediateField.adjoin (IntermediateField.adjoin H S) T = ⊤) :
    IntermediateField.adjoin (IntermediateField.adjoin H T) S = ⊤ := by
  apply IntermediateField.restrictScalars_injective H
  rw [← IntermediateField.adjoin_adjoin_comm H S T, h]
  simp only [IntermediateField.restrictScalars_top]

/-- A generic normalized point in a dual cokernel of dimension `c+1`
realizes the fiber dimension needed in Proposition 4.2. Given the bound on
the point's rank stratum and the rank of its parameter constraints, the
cokernel dimension is at most the expected value. -/
theorem coker_le_of_normalized_generic_projective_incidence
    {K : Type*} [Field K] [Algebra K E]
    {m ι μ : Type*} [Finite m] [Fintype ι] [Fintype μ] {c z k D : ℕ}
    (u : ι → E) (hind : AlgebraicIndependent K u)
    (B : Matrix μ (Fin (c + 1)) (IntermediateField.adjoin K (Set.range u)))
    (hB : LinearIndependent (IntermediateField.adjoin K (Set.range u)) B.col)
    (v : Fin c → E)
    (hindv : AlgebraicIndependent (IntermediateField.adjoin K (Set.range u)) v)
    (hgenv : IntermediateField.adjoin (IntermediateField.adjoin K (Set.range u))
      (Set.range v) = ⊤)
    (point : μ → E) (s : E) (hs : s ≠ 0)
    (hpoint : point = s •
      (B.map (algebraMap (IntermediateField.adjoin K (Set.range u)) E) *ᵥ Fin.cons 1 v))
    (hchart : ∃ i, point i = 1)
    (A : Matrix m ι (IntermediateField.adjoin K (Set.range point)))
    (heq : A.map (algebraMap (IntermediateField.adjoin K (Set.range point)) E) *ᵥ u = 0)
    (hD : D < z) (hrank : k - D ≤ A.rank)
    (hdim : Algebra.trdeg K (IntermediateField.adjoin K (Set.range point)) ≤
      ((z - 1 - D : ℕ) : Cardinal)) :
    c + 1 ≤ z - k := by
  let F := IntermediateField.adjoin K (Set.range u)
  let uF : ι → F := fun i => ⟨u i, IntermediateField.subset_adjoin K _ ⟨i, rfl⟩⟩
  have hUF : AlgebraicIndependent K uF := AlgebraicIndependent.of_comp F.val hind
  have hF : IntermediateField.adjoin F (Set.range point) = ⊤ :=
    (adjoin_range_eq_of_normalized_projective_frame B hB v point s hs hpoint hchart).trans hgenv
  have hgen := adjoin_adjoin_eq_top_comm (H := K) (Set.range u) (Set.range point) hF
  let W := IntermediateField.adjoin F (Set.range point)
  have hfiber : (c : Cardinal) ≤ Algebra.trdeg F E :=
    (trdeg_projective_frame_ge B hB v hindv point s hs hpoint).trans
      (trdeg_le_of_injective W.val W.val.injective)
  exact coker_le_of_projective_incidence A uF hUF heq hgen hD (Nat.succ_pos c) hrank
    (by simpa only [Nat.add_sub_cancel] using hfiber) hdim

end FrobergFour.Mixed

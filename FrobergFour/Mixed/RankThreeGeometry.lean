module

public import FrobergFour.IncidenceTranscendence
public import FrobergFour.Mixed.IncidenceRank
public import FrobergFour.Mixed.GenericRank

/-! Affine-chart rank estimates for the rank-three kernel construction. -/

@[expose] public section

noncomputable section

namespace FrobergFour.Mixed.RankThreeGeometry

open Matrix MvPolynomial FrobergFour.Incidence

variable {K E : Type*} [Field K] [Field E] [Algebra K E]

/-- The allowed entries of the defining map, including degree-zero entries. -/
abbrev AllowedEntry {b : ℕ} (allowed : Fin b → Fin (b + 3) → Prop) :=
  {ij : Fin b × Fin (b + 3) // allowed ij.1 ij.2}

/-- Dehomogenized evaluation of a matrix whose allowed entries have independent
constant coefficients. The remaining coefficients are included in the ground field. -/
def bundleMatrix {b : ℕ} (allowed : Fin b → Fin (b + 3) → Prop)
    [DecidableRel allowed] (tail : AllowedEntry allowed → MvPolynomial (Fin 3) K)
    (a : AllowedEntry allowed → E) (x : Fin 3 → E) :
    Matrix (Fin b) (Fin (b + 3)) E :=
  fun i j => if h : allowed i j then a ⟨(i,j), h⟩ + aeval x (tail ⟨(i,j), h⟩) else 0

/-- The independent constants rule out a left nullvector at every affine point.
If its last nonzero entry is in row `j`, normalization leaves `j` free
entries. Together with the point coordinates they could determine at most
`j+3` of the `j+4` independent entries in that row. -/
theorem bundleMatrix_vecMul_eq_zero {b : ℕ} (allowed : Fin b → Fin (b + 3) → Prop)
    [DecidableRel allowed]
    (hallowed : ∀ (i : Fin b) (j : Fin (b + 3)), (j : ℕ) < (i : ℕ) + 4 → allowed i j)
    (tail : AllowedEntry allowed → MvPolynomial (Fin 3) K)
    (a : AllowedEntry allowed → E) (ha : AlgebraicIndependent K a) (x : Fin 3 → E)
    (w : Fin b → E) (hw : w ᵥ* bundleMatrix allowed tail a x = 0) :
    w = 0 := by
  classical
  by_contra hne
  let T := Finset.univ.filter (fun i => w i ≠ 0)
  have hT : T.Nonempty := by
    apply Finset.nonempty_iff_ne_empty.mpr
    intro hempty
    apply hne
    funext i
    change w i = 0
    by_contra hi
    have hmem : i ∈ T := by simp [T, hi]
    simp [hempty] at hmem
  let j := T.max' hT
  have hj : w j ≠ 0 := by
    have hmem : j ∈ T := T.max'_mem hT
    simpa [T] using hmem
  have hgt (i : Fin b) (hi : j < i) : w i = 0 := by
    by_contra hwi
    have hmem : i ∈ T := by simp [T, hwi]
    exact (not_le_of_gt hi) (T.le_max' i hmem)
  let col (v : Fin (j.val + 4)) : Fin (b + 3) :=
    ⟨v.val, by have := j.isLt; omega⟩
  let pick (v : Fin (j.val + 4)) : AllowedEntry allowed :=
    ⟨(j, col v), hallowed j (col v) v.isLt⟩
  have hinj : Function.Injective pick := by
    intro i i' hii
    exact Fin.ext (congrArg (fun p : AllowedEntry allowed => p.val.2.val) hii)
  let F := IntermediateField.adjoin K (a '' (Set.range pick)ᶜ)
  let u : Fin b → E := fun i => w i / w j
  let earlier (i : Fin j.val) : Fin b := ⟨i.val, i.isLt.trans j.isLt⟩
  let coords : Fin 3 ⊕ Fin j.val → E := Sum.elim x (u ∘ earlier)
  let G := IntermediateField.adjoin F (Set.range coords)
  have hAIset : AlgebraicIndependent F (fun i : Set.range pick => a i) :=
    independent_over_disjoint_coefficientField a ha disjoint_compl_left
  have hAI : AlgebraicIndependent F (fun i => a (pick i)) :=
    hAIset.comp (fun i => (⟨pick i, ⟨i, rfl⟩⟩ : Set.range pick))
      (fun i i' h => hinj (congrArg Subtype.val h))
  have hx (i : Fin 3) : x i ∈ G :=
    IntermediateField.subset_adjoin F _ ⟨Sum.inl i, rfl⟩
  have htail (p : AllowedEntry allowed) : aeval x (tail p) ∈ G := by
    rw [MvPolynomial.aeval_def]
    apply MvPolynomial.eval₂_mem (s := G) _ hx
    intro k _
    rw [IsScalarTower.algebraMap_apply K F E]
    exact G.algebraMap_mem _
  have hu (i : Fin b) : u i ∈ G := by
    rcases lt_trichotomy i j with hlt | rfl | hlt
    · exact IntermediateField.subset_adjoin F _
        ⟨Sum.inr ⟨i.val, hlt⟩, rfl⟩
    · have he : u j = 1 := div_self hj
      rw [he]
      exact G.one_mem
    · have he : u i = 0 := by simp [u, hgt i hlt]
      rw [he]
      exact G.zero_mem
  have hentry (i : Fin b) (hi : i ≠ j) (k : Fin (b + 3)) :
      bundleMatrix allowed tail a x i k ∈ G := by
    unfold bundleMatrix
    split_ifs with hk
    · apply G.add_mem _ (htail _)
      apply G.algebraMap_mem ⟨a ⟨(i, k), hk⟩, ?_⟩
      apply IntermediateField.subset_adjoin K _
      refine ⟨⟨(i, k), hk⟩, ?_, rfl⟩
      rintro ⟨v, hv⟩
      apply hi
      exact (congrArg (fun p : AllowedEntry allowed => p.val.1) hv).symm
    · exact G.zero_mem
  have heq (k : Fin (b + 3)) : (∑ i, u i * bundleMatrix allowed tail a x i k) = 0 := by
    have h := congrFun hw k
    change (∑ i, w i * bundleMatrix allowed tail a x i k) = 0 at h
    simp only [u, div_eq_mul_inv, mul_right_comm _ (w j)⁻¹, ← Finset.sum_mul, h, zero_mul]
  have hsol (v : Fin (j.val + 4)) : a (pick v) ∈ G := by
    have h := heq (col v)
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)] at h
    have huj : u j = 1 := div_self hj
    rw [huj, one_mul] at h
    have he : bundleMatrix allowed tail a x j (col v) =
        a (pick v) + aeval x (tail (pick v)) := by
      simp only [bundleMatrix, dite_eq_left (hallowed j (col v) v.isLt), pick]
    rw [he, add_assoc] at h
    rw [eq_neg_of_add_eq_zero_left h]
    apply G.neg_mem
    apply G.add_mem (htail _)
    apply G.sum_mem
    intro i hi
    exact G.mul_mem (hu i) (hentry i (Finset.ne_of_mem_erase hi) _)
  have h := independent_card_le_of_mem_fieldAdjoin (fun i => a (pick i)) coords hAI hsol
  simp only [Fintype.card_fin, Fintype.card_sum] at h
  omega

/-- The allowed degree pattern is surjective in every fibre of the chart. -/
theorem bundleMatrix_rank {b : ℕ} (allowed : Fin b → Fin (b + 3) → Prop)
    [DecidableRel allowed]
    (hallowed : ∀ (i : Fin b) (j : Fin (b + 3)), j.val < i.val + 4 → allowed i j)
    (tail : AllowedEntry allowed → MvPolynomial (Fin 3) K)
    (a : AllowedEntry allowed → E) (ha : AlgebraicIndependent K a) (x : Fin 3 → E) :
    (bundleMatrix allowed tail a x).rank = b := by
  let A := bundleMatrix allowed tail a x
  have hinj : Function.Injective A.transpose.mulVecLin := by
    apply LinearMap.ker_eq_bot.mp
    rw [LinearMap.ker_eq_bot']
    intro w hw
    apply bundleMatrix_vecMul_eq_zero allowed hallowed tail a ha x w
    simpa only [Matrix.mulVecLin_apply, Matrix.mulVec_transpose] using hw
  rw [← Matrix.rank_transpose A, Matrix.rank, LinearMap.finrank_range_of_inj hinj,
    Module.finrank_fintype_fun_eq_card, Fintype.card_fin]

section SectionPoint

open scoped IntermediateField.algebraAdjoinAdjoin

/-- The rank of the equations at a generic section point is bounded
by any upper bound on the transcendence degree of its coordinates. -/
theorem sectionPoint_rank_le_of_trdeg {n : ℕ} {r ι : Type*}
    [Fintype r] [Fintype ι]
    (M : Matrix r ι (MvPolynomial (Fin n) K))
    (a : ι → E) (ha : AlgebraicIndependent K a) (x : Fin n → E)
    (hz : (M.map (aeval x : MvPolynomial (Fin n) K →ₐ[K] E).toRingHom) *ᵥ a = 0)
    {m : ℕ} (hdim : Algebra.trdeg K (IntermediateField.adjoin K (Set.range x)) ≤ (m : Cardinal)) :
    (M.map (aeval x : MvPolynomial (Fin n) K →ₐ[K] E).toRingHom).rank ≤ m := by
  let L := IntermediateField.adjoin K (Set.range x)
  let xL : Fin n → L := fun i => ⟨x i, IntermediateField.subset_adjoin K _ ⟨i, rfl⟩⟩
  let B := M.map (aeval xL : MvPolynomial (Fin n) K →ₐ[K] L).toRingHom
  have hB : B.map (algebraMap L E) = M.map (aeval x).toRingHom := by
    have he : L.val.comp (aeval xL) = aeval x := by
      apply MvPolynomial.algHom_ext
      intro i
      simp [xL]
    funext i j
    exact DFunLike.congr_fun he (M i j)
  rw [← hB, FrobergFourMixed.matrix_rank_map_fieldHom]
  exact rank_le_of_independent_incidence L B a ha (hB ▸ hz) hdim

/-- A system imposing three independent equations in the section parameters
cannot vanish on a projective hyperplane, where a chart has two coordinates. -/
theorem sectionPoint_rank_le_coordinates {n : ℕ} {r ι : Type*}
    [Fintype r] [Fintype ι]
    (M : Matrix r ι (MvPolynomial (Fin n) K))
    (a : ι → E) (ha : AlgebraicIndependent K a) (x : Fin n → E)
    (hz : (M.map (aeval x : MvPolynomial (Fin n) K →ₐ[K] E).toRingHom) *ᵥ a = 0) :
    (M.map (aeval x : MvPolynomial (Fin n) K →ₐ[K] E).toRingHom).rank ≤ n := by
  apply sectionPoint_rank_le_of_trdeg M a ha x hz
  refine (trdeg_adjoin_range_le_finrank_span x).trans ?_
  apply Nat.cast_le.mpr
  simpa only [Fintype.card_fin, Set.finrank] using finrank_range_le_card (R := K) x

set_option maxHeartbeats 800000 in
/-- With at least as many independent section equations as spatial
coordinates, a zero of a generic section avoids every proper spatial
hypersurface defined over the field of the bundle. -/
theorem sectionPoint_algebraicIndependent {n : ℕ} {r ι : Type*}
    [Fintype r] [Fintype ι]
    (M : Matrix r ι (MvPolynomial (Fin n) K))
    (a : ι → E) (ha : AlgebraicIndependent K a) (x : Fin n → E)
    (hz : M.map (aeval x : MvPolynomial (Fin n) K →ₐ[K] E).toRingHom *ᵥ a = 0)
    (hr : n ≤ (M.map (aeval x : MvPolynomial (Fin n) K →ₐ[K] E).toRingHom).rank) :
    AlgebraicIndependent K x := by
  let L := IntermediateField.adjoin K (Set.range x)
  let xL : Fin n → L := fun i => ⟨x i, IntermediateField.subset_adjoin K _ ⟨i, rfl⟩⟩
  have hdim : (n : Cardinal) ≤ Algebra.trdeg K L := by
    rcases n with _ | n
    · exact zero_le
    · by_contra! h
      have h' : Algebra.trdeg K L ≤ (n : Cardinal) := by
        apply Cardinal.lt_natCast_add_one_iff.mp
        simpa only [Nat.cast_succ] using h
      have hbound := sectionPoint_rank_le_of_trdeg M a ha x hz h'
      omega
  have hL : IntermediateField.adjoin K (Set.range xL) = ⊤ := by
    apply (IntermediateField.lift_injective L)
    rw [IntermediateField.lift_adjoin, IntermediateField.lift_top, ← Set.range_comp]
    rfl
  let S := Algebra.adjoin K (Set.range xL)
  let W := IntermediateField.adjoin K (Set.range xL)
  let f : W →ₐ[S] L := { W.val.toRingHom with commutes' := fun _ => rfl }
  let _ : Algebra.IsAlgebraic S L := ⟨fun y => by
    have hy : y ∈ W := by rw [show W = ⊤ from hL]; trivial
    exact (Algebra.IsAlgebraic.isAlgebraic (R := S) (⟨y, hy⟩ : W)).algHom f⟩
  have hb : IsTranscendenceBasis K xL :=
    Algebra.IsAlgebraic.isTranscendenceBasis_of_lift_le_trdeg_of_finite K xL (by
      simpa only [Cardinal.mk_fin, Cardinal.lift_natCast] using Cardinal.lift_monotone hdim)
  exact hb.1.map' (f := L.val) L.val.injective

universe u

variable {F : Type u} [Field F] [Algebra K F]

/-- The section components are linear in the independent coefficients. -/
def sectionComponent {n : ℕ} {r ι : Type*} [Fintype ι]
    (M : Matrix r ι (MvPolynomial (Fin n) K)) (a : ι → F) (i : r) :
    MvPolynomial (Fin n) F :=
  ∑ j, MvPolynomial.map (algebraMap K F) (M i j) * C (a j)

def sectionIdeal {n : ℕ} {r ι : Type*} [Fintype ι]
    (M : Matrix r ι (MvPolynomial (Fin n) K)) (a : ι → F) :
    Ideal (MvPolynomial (Fin n) F) :=
  Ideal.span (Set.range (sectionComponent M a))

/-- In the generic section algebra, every nonzero spatial polynomial over
the field over which the coefficient matrix is defined becomes invertible.
This permits reduction to the section equations over the rational function
field of the spatial variables. -/
theorem sectionFibre_spatial_isUnit {n : ℕ} {r ι : Type*} [Fintype r] [Fintype ι]
    (M : Matrix r ι (MvPolynomial (Fin n) K)) (a : ι → F) (ha : AlgebraicIndependent K a)
    (hr : ∀ (L : Type u) [Field L] [Algebra K L] (x : Fin n → L),
      n ≤ (M.map (aeval x : MvPolynomial (Fin n) K →ₐ[K] L).toRingHom).rank)
    {p : MvPolynomial (Fin n) K} (hp : p ≠ 0) :
    IsUnit (Ideal.Quotient.mk (sectionIdeal M a) (MvPolynomial.map (algebraMap K F) p)) := by
  let I := sectionIdeal M a
  let Q := MvPolynomial (Fin n) F ⧸ I
  let q : Q := Ideal.Quotient.mk I (MvPolynomial.map (algebraMap K F) p)
  by_contra h
  obtain ⟨P, hP, hm⟩ := Ideal.exists_le_maximal (Ideal.span {q}) (mt Ideal.span_singleton_eq_top.mp h)
  let _ : P.IsMaximal := hP
  let L := Q ⧸ P
  let _ : Field L := Ideal.Quotient.field P
  let x : Fin n → L := fun i => Ideal.Quotient.mk P (Ideal.Quotient.mk I (X i))
  let φ : MvPolynomial (Fin n) F →ₐ[F] L :=
    (Ideal.Quotient.mkₐ F P).comp (Ideal.Quotient.mkₐ F I)
  have hφ : φ = aeval x := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [aeval_X]
    rfl
  have hEval (m : MvPolynomial (Fin n) K) :
      φ (MvPolynomial.map (algebraMap K F) m) = aeval x m := by
    rw [hφ, aeval_def, aeval_def, eval₂_map, ← IsScalarTower.algebraMap_eq K F L]
  let aL : ι → L := algebraMap F L ∘ a
  have haL : AlgebraicIndependent K aL :=
    ha.map' (f := IsScalarTower.toAlgHom K F L) (algebraMap F L).injective
  have hzero : M.map (aeval x : MvPolynomial (Fin n) K →ₐ[K] L).toRingHom *ᵥ aL = 0 := by
    funext i
    change ∑ j, aeval x (M i j) * algebraMap F L (a j) = 0
    have hφC (z : F) : φ (C z) = algebraMap F L z := by rw [hφ, aeval_C]
    have hi : φ (sectionComponent M a i) = ∑ j, aeval x (M i j) * algebraMap F L (a j) := by
      simp only [sectionComponent, map_sum, map_mul, hEval, hφC]
    rw [← hi]
    have hmem : sectionComponent M a i ∈ I := Ideal.subset_span ⟨i, rfl⟩
    change Ideal.Quotient.mk P (Ideal.Quotient.mk I (sectionComponent M a i)) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr hmem, map_zero]
  have hx := sectionPoint_algebraicIndependent M aL haL x hzero (hr L x)
  have hq : q ∈ P := hm (Ideal.subset_span (Set.mem_singleton q))
  have hp0 : aeval x p = 0 := (hEval p).symm.trans (Ideal.Quotient.eq_zero_iff_mem.mpr hq)
  exact hp (hx (hp0.trans (map_zero (aeval x)).symm))

end SectionPoint

end FrobergFour.Mixed.RankThreeGeometry

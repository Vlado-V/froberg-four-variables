module

public import FrobergFour.Mixed.CurveIncidenceBounds
public import FrobergFour.Mixed.DeformationLinear
public import FrobergFour.Mixed.GenericRank
public import FrobergFour.Mixed.PlaneMultiplication
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.LinearAlgebra.Isomorphisms
import Lean.Elab.Tactic.Omega

/-! The incidence estimate gives a maximal-rank deformation direction in
the original coefficient field. The generic cokernel point is constructed
from the actual kernel frame over the rational function field. -/

@[expose] public section

noncomputable section

namespace FrobergFour.Mixed

open Matrix Module Cardinal Algebra

universe uK uσ

variable {K : Type uK} [Field K]
variable {r x w : Type*} {σ : Type uσ} [Fintype r] [Fintype x] [Fintype w] [Fintype σ]

/-- Append the varied relation columns to the fixed retained image. -/
def directionalColumns (T : Matrix w r K) (A : σ → Matrix w x K) (u : σ → K) :
    Matrix w (r ⊕ x) K :=
  Matrix.fromCols T (∑ i, u i • A i)

omit [Fintype r] [Fintype x] [Fintype w] in
private theorem map_directionalColumns {E : Type*} [Field E] [Algebra K E]
    (T : Matrix w r K) (A : σ → Matrix w x K) (u : σ → K) :
    (directionalColumns T A u).map (algebraMap K E) =
      directionalColumns (T.map (algebraMap K E)) (fun i => (A i).map (algebraMap K E))
        (algebraMap K E ∘ u) := by
  ext i j
  cases j <;> simp [directionalColumns, Matrix.sum_apply, Matrix.smul_apply,
    Algebra.smul_def, map_mul]

omit [Fintype r] [Fintype x] in
private theorem directional_constraint_eq_zero {E : Type*} [Field E] [Algebra K E]
    (T : Matrix w r K) (A : σ → Matrix w x K) (u : σ → E) (point : w → E)
    (hpoint : point ᵥ* directionalColumns (T.map (algebraMap K E))
      (fun i => (A i).map (algebraMap K E)) u = 0) :
    (pointConstraintMatrix (fun i => (A i)ᵀ) point).map
      (algebraMap (IntermediateField.adjoin K (Set.range point)) E) *ᵥ u = 0 := by
  classical
  rw [pointConstraintMatrix_map]
  funext i
  have h := congrFun hpoint (Sum.inr i)
  simp only [directionalColumns, Matrix.vecMul, dotProduct,
    Matrix.fromCols_apply_inr, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.map_apply, Pi.zero_apply] at h
  change ∑ j, (∑ k, algebraMap K E (A j k i) * point k) * u j = (0 : E)
  calc
    ∑ j, (∑ k, algebraMap K E (A j k i) * point k) * u j =
        ∑ j, ∑ k, point k * (u j * algebraMap K E (A j k i)) := by
      apply Finset.sum_congr rfl
      intro j _
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun k _ => by ac_rfl
    _ = _ := by
      rw [Finset.sum_comm]
      simpa only [Finset.mul_sum] using h

/-- The field in which the generic normalized cokernel point is constructed.
The extra variables are the affine coordinates in a projective frame. -/
abbrev DirectionPointField (K : Type uK) [Field K] (σ : Type uσ) (b : ℕ) :=
  FractionRing (MvPolynomial (Fin b) (FractionRing (MvPolynomial σ K)))

/-- The original direction parameters inside the projective point field. -/
def genericDirectionCoordinates (K : Type uK) [Field K] (σ : Type uσ) (b : ℕ) :
    σ → DirectionPointField K σ b :=
  algebraMap (FractionRing (MvPolynomial σ K)) (DirectionPointField K σ b) ∘
    algebraMap (MvPolynomial σ K) (FractionRing (MvPolynomial σ K)) ∘ MvPolynomial.X

omit [Fintype r] [Fintype x] in
/-- A covector killing the combined image vanishes on the retained columns. -/
theorem retained_constraint_eq_zero {E : Type*} [Field E] [Algebra K E]
    (T : Matrix w r K) (A : σ → Matrix w x K) (u : σ → E) (point : w → E)
    (hpoint : point ᵥ* directionalColumns (T.map (algebraMap K E))
      (fun i => (A i).map (algebraMap K E)) u = 0) :
    Tᵀ.map (algebraMap K E) *ᵥ point = 0 := by
  funext i
  simpa [directionalColumns, Matrix.mulVec, Matrix.vecMul, dotProduct, mul_comm] using
    congrFun hpoint (Sum.inl i)

omit [Fintype x] in
/-- Killing the retained image alone bounds the dimension of the normalized
point by the projective dimension of the retained quotient. This is the
stratum bound in the absence of a contraction defect. -/
theorem normalized_retained_trdeg_bound {E : Type*} [Field E] [Algebra K E]
    (T : Matrix w r K) (A : σ → Matrix w x K) (u : σ → E) (point : w → E)
    (hchart : ∃ j, point j = 1)
    (hpoint : point ᵥ* directionalColumns (T.map (algebraMap K E))
      (fun i => (A i).map (algebraMap K E)) u = 0) :
    Algebra.trdeg K (IntermediateField.adjoin K (Set.range point)) ≤
      ((Fintype.card w - T.rank - 1 : ℕ) : Cardinal) := by
  have h := retained_constraint_eq_zero T A u point hpoint
  have hspan := finrank_coordinate_span_le_sub_rank Tᵀ point h
  rw [Matrix.rank_transpose] at hspan
  exact (trdeg_adjoin_range_le_finrank_span_sub_one point hchart).trans
    (Nat.cast_le.mpr (Nat.sub_le_sub_right hspan 1))

/-- Codimension and parameter-condition rank of every normalized generic
cokernel stratum. -/
@[irreducible] def DirectionIncidenceEstimate
    (T : Matrix w r K) (A : σ → Matrix w x K) (z k : ℕ) : Prop :=
    ∀ b : ℕ, let E := DirectionPointField K σ b
      let u := genericDirectionCoordinates K σ b
      ∀ (_ : AlgebraicIndependent K u) (point : w → E)
      (_ : ∃ j, point j = 1), point ᵥ* directionalColumns
        (T.map (algebraMap K E)) (fun i => (A i).map (algebraMap K E)) u = 0 →
      ∃ D : ℕ, D < z ∧ k - D ≤ (pointConstraintMatrix (fun i => (A i)ᵀ) point).rank ∧
        Algebra.trdeg K (IntermediateField.adjoin K (Set.range point)) ≤
          ((z - 1 - D : ℕ) : Cardinal)

/-- Existence of a direction with the required combined rank. -/
@[irreducible] def DirectionRankWitness
    (T : Matrix w r K) (A : σ → Matrix w x K) (z k : ℕ) : Prop :=
  ∃ u : σ → K, Fintype.card w - (z - k) ≤ (directionalColumns T A u).rank

/-- If the normalized cokernel strata have the stated codimensions and
the parameter constraints lose at most those codimensions in rank, some
direction over the ground field has the expected combined rank. -/
theorem exists_directionalColumns_rank_of_incidence [Infinite K]
    (T : Matrix w r K) (A : σ → Matrix w x K) (z k : ℕ)
    (hstratum : DirectionIncidenceEstimate T A z k) :
    DirectionRankWitness T A z k := by
  unfold DirectionIncidenceEstimate at hstratum
  unfold DirectionRankWitness
  classical
  let R := MvPolynomial σ K
  let F := FractionRing R
  let φ := algebraMap R F
  let u : σ → F := φ ∘ MvPolynomial.X
  let pmat : Matrix w (r ⊕ x) R :=
    Matrix.fromCols (T.map MvPolynomial.C) (affineMatrix 0 A)
  let M := pmat.map φ
  have hM : M = directionalColumns (T.map (algebraMap K F))
      (fun i => (A i).map (algebraMap K F)) u := by
    have hC (a : K) : φ (MvPolynomial.C a) = algebraMap K F a :=
      (IsScalarTower.algebraMap_apply K R F a).symm
    ext i j
    cases j <;> simp [M, pmat, directionalColumns, affineMatrix, Matrix.sum_apply,
      Matrix.smul_apply, map_sum, map_mul, u, smul_eq_mul, hC]
  suffices hrank : Fintype.card w - (z - k) ≤ M.rank by
    obtain ⟨D, hD, hspec⟩ := FrobergFourMixed.matrix_rank_principal_open pmat (F := F)
    have hnonzero : ∃ a : σ → K, MvPolynomial.eval a D ≠ 0 := by
      by_contra! h
      exact hD (MvPolynomial.funext (by simpa only [map_zero] using h))
    obtain ⟨a, ha⟩ := hnonzero
    refine ⟨a, hrank.trans_eq ?_⟩
    have ha' : MvPolynomial.eval₂ (RingHom.id K) a D ≠ 0 := ha
    have hspec' := hspec (RingHom.id K) a ha'
    rw [← hspec']
    congr 1
    ext i j
    cases j <;> simp [pmat, directionalColumns, affineMatrix, Matrix.sum_apply,
      Matrix.smul_apply, smul_eq_mul]
  let Lker := Mᵀ.mulVecLin.ker
  let c := finrank F Lker
  have hc : M.rank + c = Fintype.card w := by
    have h := Mᵀ.mulVecLin.finrank_range_add_finrank_ker
    change Mᵀ.rank + c = finrank F (w → F) at h
    rwa [Matrix.rank_transpose, Module.finrank_fintype_fun_eq_card] at h
  by_cases hc0 : c = 0
  · omega
  obtain ⟨b, hb⟩ : ∃ b, c = b + 1 := ⟨c - 1, by omega⟩
  let E := FractionRing (MvPolynomial (Fin b) F)
  let v : Fin b → E := algebraMap (MvPolynomial (Fin b) F) E ∘ MvPolynomial.X
  let η := IsScalarTower.toAlgHom K F E
  let uE := algebraMap F E ∘ u
  have hU : AlgebraicIndependent K u ∧ IntermediateField.adjoin K (Set.range u) = ⊤ :=
    fraction_field_variables
  have hV : AlgebraicIndependent F v ∧ IntermediateField.adjoin F (Set.range v) = ⊤ :=
    fraction_field_variables
  have hUE : AlgebraicIndependent K uE := hU.1.map' (f := η) η.injective
  let e : Basis (Fin (b + 1)) F Lker :=
    (Module.finBasis F Lker).reindex (finCongr hb)
  let B : Matrix w (Fin (b + 1)) F := fun i j => (e j).val i
  have hB : LinearIndependent F B.col :=
    e.linearIndependent.map' Lker.subtype Lker.ker_subtype
  have hMB : Mᵀ * B = 0 := by
    ext i j
    exact congrFun (LinearMap.mem_ker.mp (e j).property) i
  obtain ⟨point, s, hs, hp, hchart⟩ := exists_normalized_projective_frame B hB v
  have hP : point ᵥ* M.map (algebraMap F E) = 0 := by
    rw [← Matrix.mulVec_transpose, hp, Matrix.mulVec_smul, Matrix.mulVec_mulVec]
    have h : (M.map (algebraMap F E))ᵀ * B.map (algebraMap F E) = 0 := by
      ext i j
      simpa [Matrix.mul_apply, map_sum, map_mul] using congrArg (algebraMap F E) (congrFun
        (congrFun hMB i) j)
    rw [h, Matrix.zero_mulVec, smul_zero]
  have hP' : point ᵥ* directionalColumns (T.map (algebraMap K E))
      (fun i => (A i).map (algebraMap K E)) uE = 0 := by
    rw [hM, map_directionalColumns] at hP
    simpa [Matrix.map_map, Function.comp_def, uE, ← IsScalarTower.algebraMap_apply] using hP
  obtain ⟨D, hD, hconstraints, hdim⟩ := hstratum b hUE point hchart hP'
  let L := IntermediateField.adjoin K (Set.range point)
  have hfield : IntermediateField.adjoin K (Set.range uE) = η.fieldRange := by
    rw [show Set.range uE = η '' Set.range u from Set.range_comp _ _,
      ← IntermediateField.adjoin_map, hU.2, ← AlgHom.fieldRange_eq_map]
  have hgenF : IntermediateField.adjoin F (Set.range point) = ⊤ :=
    (adjoin_range_eq_of_normalized_projective_frame B hB v point s hs hp hchart).trans hV.2
  have hgen : IntermediateField.adjoin L (Set.range uE) = ⊤ := by
    let S := IntermediateField.adjoin L (Set.range uE)
    let SK := S.restrictScalars K
    have hF : η.fieldRange ≤ SK := by
      rw [← hfield]
      exact IntermediateField.adjoin_le_iff.mpr (IntermediateField.subset_adjoin L _)
    let SF : IntermediateField F E :=
      { SK.toSubfield with algebraMap_mem' := fun x => hF (AlgHom.mem_fieldRange.mpr ⟨x, rfl⟩) }
    have hSF : IntermediateField.adjoin F (Set.range point) ≤ SF :=
      IntermediateField.adjoin_le_iff.mpr fun p hp =>
        S.algebraMap_mem ⟨p, IntermediateField.subset_adjoin K _ hp⟩
    rw [hgenF] at hSF
    exact top_le_iff.mp fun p _ => hSF (show p ∈ (⊤ : IntermediateField F E) from trivial)
  have hfiber : (b : Cardinal) ≤ Algebra.trdeg F E := by
    let S := IntermediateField.adjoin F (Set.range point)
    exact (trdeg_projective_frame_ge B hB v hV.1 point s hs hp).trans
      (trdeg_le_of_injective S.val S.val.injective)
  have hbound := coker_le_of_projective_incidence (pointConstraintMatrix (fun i => (A i)ᵀ) point)
    u hU.1 (directional_constraint_eq_zero T A uE point hP') hgen hD
    (Nat.succ_pos b) hconstraints (by simpa only [Nat.succ_sub_one] using hfiber) hdim
  omega

section LinearMaps

variable {U V W : Type*} [AddCommGroup U] [Module K U]
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W] [DecidableEq r] [DecidableEq x]

/-- Coordinates of the retained columns and the directional relation columns. -/
theorem directionalColumns_eq_toMatrix
    (S : Submodule K W) (bs : Basis r K S) (bu : Basis σ K U)
    (bx : Basis x K V) (bw : Basis w K W) (B : U →ₗ[K] V →ₗ[K] W) (u : σ → K) :
    directionalColumns (LinearMap.toMatrix bs bw S.subtype)
      (fun i => LinearMap.toMatrix bx bw (B (bu i))) u =
        LinearMap.toMatrix (bs.prod bx) bw (S.subtype.coprod (B (∑ i, u i • bu i))) := by
  classical
  ext i j
  cases j with
  | inl j => simp [directionalColumns, LinearMap.toMatrix_apply]
  | inr j => simp [directionalColumns, LinearMap.toMatrix_apply, Matrix.sum_apply,
      Matrix.smul_apply, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]

omit [DecidableEq r] [DecidableEq x] in
/-- The rank of the combined matrix of retained columns and directional
relation columns is the ambient rank needed for maximal rank in the quotient. -/
theorem maximal_rank_direction_of_coprod_rank [FiniteDimensional K W]
    [DecidableEq (r ⊕ x)]
    (S : Submodule K W) (bs : Basis r K S) (bx : Basis x K V) (bw : Basis w K W)
    (f : V →ₗ[K] W)
    (h : Fintype.card w - (finrank K (W ⧸ S) - finrank K V) ≤
      (LinearMap.toMatrix (bs.prod bx) bw (S.subtype.coprod f)).rank) :
    min (finrank K V) (finrank K (W ⧸ S)) ≤ finrank K (S.mkQ.comp f).range := by
  let i := S.subtype.coprod f
  have hi : LinearMap.range i = S ⊔ f.range := by simp [i, LinearMap.range_coprod]
  rw [Matrix.rank_eq_finrank_range_toLin _ bw (bs.prod bx),
    Matrix.toLin_toMatrix, hi, ← Module.finrank_eq_card_basis bw] at h
  let R := (S.mkQ.comp f).range
  have hR : R = f.range.map S.mkQ := LinearMap.range_comp _ _
  have hquot : finrank K ((W ⧸ S) ⧸ R) = finrank K (W ⧸ (S ⊔ f.range)) := by
    rw [hR]
    exact (Submodule.quotientQuotientEquivQuotientSup S f.range).finrank_eq
  have hdim := (S ⊔ f.range).finrank_quotient_add_finrank
  have hRdim := R.finrank_quotient_add_finrank
  rw [← hquot] at hdim
  change finrank K W - (finrank K (W ⧸ S) - finrank K V) ≤
    finrank K ↥(S ⊔ f.range) at h
  change finrank K ((W ⧸ S) ⧸ R) + finrank K R = finrank K (W ⧸ S) at hRdim
  change min (finrank K V) (finrank K (W ⧸ S)) ≤ finrank K R
  omega

set_option maxHeartbeats 600000 in
/-- A directional incidence estimate on the retained target and the given
relation space produces the maximal-rank map to the retained quotient. -/
theorem exists_maximal_rank_direction_of_incidence [Infinite K] [FiniteDimensional K W]
    (S : Submodule K W) (bs : Basis r K S) (bu : Basis σ K U)
    (bx : Basis x K V) (bw : Basis w K W) (B : U →ₗ[K] V →ₗ[K] W) :
    let T := LinearMap.toMatrix bs bw S.subtype
    let A := fun i => LinearMap.toMatrix bx bw (B (bu i))
    let z := finrank K (W ⧸ S)
    let k := finrank K V
    DirectionIncidenceEstimate T A z k →
    ∃ u : U, min (finrank K V) (finrank K (W ⧸ S)) ≤
      finrank K (S.mkQ.comp (B u)).range := by
  intro T A z k hstratum
  have h := exists_directionalColumns_rank_of_incidence T A z k hstratum
  obtain ⟨u, hu⟩ := (show ∃ u : σ → K,
    Fintype.card w - (z - k) ≤ (directionalColumns T A u).rank from by
      unfold DirectionRankWitness at h
      exact h)
  refine ⟨∑ i, u i • bu i, maximal_rank_direction_of_coprod_rank S bs bx bw _ ?_⟩
  rw [← directionalColumns_eq_toMatrix S bs bu bx bw B u]
  exact hu

end LinearMaps

section Grading

variable {A : Type*} [CommRing A] [Algebra K A]
variable {J : Type*} [Fintype J] (G : ℕ → Submodule K A) [GradedAlgebra G]

/-- The actual perturbation directions act on the subspace of restricted
lowered relation cofactors by graded multiplication. -/
def gradedDirectionalFamily {e b : J → ℕ} {t : ℕ}
    (hg : ∀ j, e j + b j = t) (X : Submodule K (∀ j, G (b j))) :
    (∀ j, G (e j)) →ₗ[K] X →ₗ[K] G t where
  toFun u := (gradedFamilyMultiplication G u hg).domRestrict X
  map_add' u v := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    change (gradedFamilyMultiplication G (u + v) hg x.val).val =
      (gradedFamilyMultiplication G u hg x.val).val +
        (gradedFamilyMultiplication G v hg x.val).val
    simp [add_mul, Finset.sum_add_distrib]
  map_smul' c u := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    change (gradedFamilyMultiplication G (c • u) hg x.val).val =
      c • (gradedFamilyMultiplication G u hg x.val).val
    simp [Finset.smul_sum]

end Grading

end FrobergFour.Mixed

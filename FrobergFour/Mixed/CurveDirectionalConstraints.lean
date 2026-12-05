module

public import FrobergFour.Mixed.CurveDirectionalRank
public import FrobergFour.Mixed.CurveDirectionDefect
public import FrobergFour.Mixed.CurveIncidenceGraded
import Mathlib.LinearAlgebra.Matrix.Block
import Lean.Elab.Tactic.Omega

/-! The equations on the independent deformation parameters are restricted
block-diagonal contractions. Their rank is the number of relation directions
minus at most the sum of the individual contraction defects. -/

@[expose] public section

noncomputable section

namespace FrobergFour.Mixed

open Matrix Module

private theorem rank_mul_add_nullity {K m n p : Type*} [Field K]
    [Fintype m] [Fintype n] [Fintype p] (A : Matrix m n K) (B : Matrix n p K) :
    B.rank ≤ (A * B).rank + (Fintype.card n - A.rank) := by
  let a := A.mulVecLin
  let b := B.mulVecLin
  let f := a.domRestrict b.range
  have hr : f.range = (A * B).mulVecLin.range := by
    rw [LinearMap.range_domRestrict, Matrix.mulVecLin_mul, LinearMap.range_comp]
  let incl : f.ker →ₗ[K] a.ker :=
    (b.range.subtype.comp f.ker.subtype).codRestrict _ fun v => v.property
  have hi : Function.Injective incl := fun v w h =>
    Subtype.ext (Subtype.ext (congrArg (fun z : a.ker => z.val) h))
  have hk := LinearMap.finrank_le_finrank_of_injective hi
  have ha := a.finrank_range_add_finrank_ker
  have hf := f.finrank_range_add_finrank_ker
  rw [hr] at hf
  change (A * B).rank + finrank K f.ker = B.rank at hf
  change A.rank + finrank K a.ker = finrank K (n → K) at ha
  rw [Module.finrank_fintype_fun_eq_card] at ha
  omega

section GradedCoordinates

variable {K A E J x w : Type*} [Field K] [Field E] [Algebra K E]
  [CommRing A] [Algebra K A] [Fintype J] [Fintype x] [Fintype w] [DecidableEq x]
  (G : ℕ → Submodule K A) [GradedAlgebra G]
  {ι κ : J → Type*} [∀ j, Fintype (ι j)] [∀ j, Fintype (κ j)]
  {e b : J → ℕ} {t : ℕ} (hg : ∀ j, e j + b j = t)
  (X : Submodule K (∀ j, G (b j)))
  (bu : ∀ j, Basis (ι j) K (G (e j))) (bc : ∀ j, Basis (κ j) K (G (b j)))
  (bx : Basis x K X) (bw : Basis w K (G t))

/-- The specified coefficients really are independent directions in every
graded multiplier space. -/
def gradedDirectionMatrices [DecidableEq J] (s : Σ j, ι j) : Matrix w x K :=
  LinearMap.toMatrix bx bw (gradedDirectionalFamily G hg X (Pi.basis bu s))

private def cofactorInclusionMatrix : Matrix (Σ j, κ j) x K :=
  fun s q => (bc s.1).repr ((bx q).val s.1) s.2

omit [GradedAlgebra G] in
private theorem rank_cofactorInclusionMatrix :
    (cofactorInclusionMatrix G X bc bx).rank = Fintype.card x := by
  classical
  let M := cofactorInclusionMatrix G X bc bx
  have hM : M = LinearMap.toMatrix bx (Pi.basis bc) X.subtype := by
    ext ⟨j, s⟩ q
    simp [M, cofactorInclusionMatrix, LinearMap.toMatrix_apply, Pi.basis_repr]
  rw [show cofactorInclusionMatrix G X bc bx = M from rfl, hM,
    Matrix.rank_eq_finrank_range_toLin _ (Pi.basis bc) bx, Matrix.toLin_toMatrix,
    LinearMap.finrank_range_of_inj X.injective_subtype, Module.finrank_eq_card_basis bx]

omit [∀ j, Fintype (ι j)] in
private theorem gradedDirectionMatrix_entry [DecidableEq J] (i : J) (s : ι i)
    (j : w) (q : x) :
    gradedDirectionMatrices G hg X bu bx bw ⟨i, s⟩ j q =
      ∑ k, basisMultiplicationTable (gradedBilinearProduct G (hg i)) (bu i) (bc i) bw s k j *
        cofactorInclusionMatrix G X bc bx ⟨i, k⟩ q := by
  have hspecial :
      gradedDirectionalFamily G hg X (Pi.basis bu ⟨i, s⟩) (bx q) =
        gradedBilinearProduct G (hg i) (bu i s) ((bx q).val i) := by
    apply Subtype.ext
    change (gradedFamilyMultiplication G (Pi.basis bu ⟨i, s⟩) hg (bx q).val).val = _
    rw [gradedFamilyMultiplication_val, Finset.sum_eq_single i]
    · simp [Pi.basis_apply, gradedBilinearProduct]
    · intro j _ hji
      simp [Pi.basis_apply, Pi.single_eq_of_ne hji]
    · simp
  rw [gradedDirectionMatrices, LinearMap.toMatrix_apply, hspecial]
  have h := congrArg (fun v : G (b i) =>
    bw.repr (gradedBilinearProduct G (hg i) (bu i s) v) j) ((bc i).sum_repr ((bx q).val i))
  simpa only [basisMultiplicationTable, cofactorInclusionMatrix, map_sum, map_smul,
    Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul, mul_comm] using h.symm

/-- The independent direction equations have rank at least the dimension of
the actual relation space minus the sum of the curve contraction defects. -/
theorem gradedDirectionConstraint_rank_add_defects [DecidableEq J] (point : w → E) :
    Fintype.card x ≤
      (pointConstraintMatrix (fun s => (gradedDirectionMatrices G hg X bu bx bw s)ᵀ) point).rank +
      ∑ i, (Fintype.card (κ i) -
        (pointConstraintMatrix (basisMultiplicationTable (gradedBilinearProduct G (hg i))
          (bu i) (bc i) bw) point).rank) := by
  classical
  let P := cofactorInclusionMatrix G X bc bx
  let A := gradedDirectionMatrices G hg X bu bx bw
  let L := IntermediateField.adjoin K (Set.range point)
  let C (i : J) : Matrix (κ i) (ι i) L :=
    pointConstraintMatrix (basisMultiplicationTable (gradedBilinearProduct G (hg i))
      (bu i) (bc i) bw) point
  let D := Matrix.blockDiagonal' C
  let f := algebraMap K L
  have hmatrix : pointConstraintMatrix (fun s => (A s)ᵀ) point = (P.map f)ᵀ * D := by
    apply Matrix.ext
    intro q
    rintro ⟨i, s⟩
    change (∑ j, f (A ⟨i, s⟩ j q) *
      (⟨point j, IntermediateField.subset_adjoin K _ ⟨j, rfl⟩⟩ : L)) =
      ∑ k : (Σ j, κ j), f (P k q) * D k ⟨i, s⟩
    have hsigma : (∑ k : (Σ j, κ j), f (P k q) * D k ⟨i, s⟩) =
        ∑ j, ∑ k : κ j, f (P ⟨j, k⟩ q) * D ⟨j, k⟩ ⟨i, s⟩ :=
      Fintype.sum_sigma' (fun j k => f (P ⟨j, k⟩ q) * D ⟨j, k⟩ ⟨i, s⟩)
    rw [hsigma]
    calc
      _ = ∑ j, ∑ k : κ i,
          f (basisMultiplicationTable (gradedBilinearProduct G (hg i)) (bu i) (bc i)
            bw s k j) * f (P ⟨i, k⟩ q) *
              (⟨point j, IntermediateField.subset_adjoin K _ ⟨j, rfl⟩⟩ : L) := by
        apply Finset.sum_congr rfl
        intro j _
        rw [show A ⟨i, s⟩ j q = ∑ k,
          basisMultiplicationTable (gradedBilinearProduct G (hg i)) (bu i) (bc i) bw s k j *
            P ⟨i, k⟩ q from gradedDirectionMatrix_entry G hg X bu bc bx bw i s j q]
        rw [map_sum, Finset.sum_mul]
        simp only [map_mul]
      _ = ∑ k : κ i, f (P ⟨i, k⟩ q) * C i k s := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro k _
        change _ = f (P ⟨i, k⟩ q) * (∑ j, _)
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        change _ = f (P ⟨i, k⟩ q) *
          (f (basisMultiplicationTable (gradedBilinearProduct G (hg i)) (bu i) (bc i) bw s k j) *
            (⟨point j, IntermediateField.subset_adjoin K _ ⟨j, rfl⟩⟩ : L))
        ac_rfl
      _ = _ := by
        symm
        rw [Finset.sum_eq_single i]
        · simp [D]
        · intro j _ hji
          simp [D, Matrix.blockDiagonal'_apply_ne _ _ _ hji]
        · simp
  rw [show gradedDirectionMatrices G hg X bu bx bw = A from rfl, hmatrix]
  have hr := rank_mul_add_nullity Dᵀ (P.map f)
  have hmul : Dᵀ * P.map f = ((P.map f)ᵀ * D)ᵀ := by
    rw [Matrix.transpose_mul, Matrix.transpose_transpose]
  rw [hmul, Matrix.rank_transpose, Matrix.rank_transpose,
    FrobergFourMixed.matrix_rank_map_fieldHom, show P = cofactorInclusionMatrix G X bc bx from rfl,
    rank_cofactorInclusionMatrix, show D = Matrix.blockDiagonal' C from rfl,
    rank_blockDiagonal_conditions, Fintype.card_sigma] at hr
  have hrsum : (∑ i, Fintype.card (κ i)) - ∑ i, (C i).rank =
      ∑ i, (Fintype.card (κ i) - (C i).rank) := by
    symm
    exact Finset.sum_tsub_distrib _ fun i _ => Matrix.rank_le_card_height (C i)
  rw [hrsum] at hr
  exact hr

set_option maxHeartbeats 450000 in
/-- The actual graded deformation map on the restricted relation space has
maximal rank for some choice of its permitted coefficient directions.
Only the positive-defect curve strata require a projective dimension bound. -/
theorem exists_graded_rank_direction_of_positive_defect [Infinite K] [DecidableEq J]
    [FiniteDimensional K (G t)] [FiniteDimensional K X] {r : Type*} [Fintype r] [DecidableEq r]
    (S : Submodule K (G t)) (bs : Basis r K S) (hz : 0 < finrank K (G t ⧸ S)) :
    let T := LinearMap.toMatrix bs bw S.subtype
    let z := finrank K (G t ⧸ S)
    (∀ q : ℕ, let E := DirectionPointField K (Σ j, ι j) q
      ∀ (point : w → E), (∃ j, point j = 1) →
        Tᵀ.map (algebraMap K E) *ᵥ point = 0 →
        let D := gradedDirectionDefect G hg bu bc bw point
        0 < D → D < z ∧ Algebra.trdeg K (IntermediateField.adjoin K (Set.range point)) ≤
          ((z - 1 - D : ℕ) : Cardinal)) →
    ∃ u : (∀ j, G (e j)), min (finrank K X) (finrank K (G t ⧸ S)) ≤
      finrank K ((S.mkQ.comp (gradedFamilyMultiplication G u hg)).domRestrict X).range := by
  intro T z hpositive
  let : Module.Free K X := Module.Free.of_divisionRing K X
  let bx := Module.finBasis K X
  let A := gradedDirectionMatrices G hg X bu bx bw
  have hz' : Fintype.card w - T.rank = z := by
    have hT : T.rank = finrank K S := by
      change (LinearMap.toMatrix bs bw S.subtype).rank = _
      rw [Matrix.rank_eq_finrank_range_toLin _ bw bs, Matrix.toLin_toMatrix,
        LinearMap.finrank_range_of_inj S.injective_subtype]
    rw [← Module.finrank_eq_card_basis bw, hT]
    have h := S.finrank_quotient_add_finrank
    change finrank K (G t ⧸ S) + finrank K S = finrank K (G t) at h
    change finrank K (G t) - finrank K S = finrank K (G t ⧸ S)
    rw [← h, Nat.add_sub_cancel]
  have hinc : DirectionIncidenceEstimate T A z (finrank K X) := by
    unfold DirectionIncidenceEstimate
    intro q E u _ point hchart hpoint
    let D := gradedDirectionDefect G hg bu bc bw point
    have hcoeff : finrank K X ≤
        (pointConstraintMatrix (fun s => (A s)ᵀ) point).rank + D := by
      simpa only [A, D, gradedDirectionDefect, Fintype.card_fin] using
        gradedDirectionConstraint_rank_add_defects G hg X bu bc bx bw point
    have hrank : finrank K X - D ≤
        (pointConstraintMatrix (fun s => (A s)ᵀ) point).rank :=
      Nat.sub_le_iff_le_add.mpr hcoeff
    have hb : D < z ∧ Algebra.trdeg K (IntermediateField.adjoin K (Set.range point)) ≤
        ((z - 1 - D : ℕ) : Cardinal) := by
      by_cases hD : 0 < D
      · exact hpositive q point hchart (retained_constraint_eq_zero T A u point hpoint) hD
      · have hD0 : D = 0 := Nat.eq_zero_of_not_pos hD
        refine ⟨by simpa only [hD0] using hz, ?_⟩
        have hbound := normalized_retained_trdeg_bound T A u point hchart hpoint
        rw [hD0, Nat.sub_zero]
        rwa [hz'] at hbound
    exact ⟨D, hb.1, hrank, hb.2⟩
  let bu' : Basis (Σ j, ι j) K (∀ j, G (e j)) := Pi.basis bu
  let B : (∀ j, G (e j)) →ₗ[K] X →ₗ[K] G t := gradedDirectionalFamily G hg X
  have hA : A = fun i => LinearMap.toMatrix bx bw (B (bu' i)) := by
    funext i
    rfl
  have hsc := exists_maximal_rank_direction_of_incidence (K := K)
    (U := (∀ j, G (e j))) (V := ↥X) (W := ↥(G t))
    (σ := Σ j, ι j) (x := Fin (finrank K X)) S bs bu' bx bw B
  dsimp only at hsc
  rw [hA] at hinc
  obtain ⟨u, hu⟩ := hsc hinc
  refine ⟨u, ?_⟩
  have hcomp : S.mkQ.comp (B u) =
      (S.mkQ.comp (gradedFamilyMultiplication G u hg)).domRestrict X := by
    apply LinearMap.ext
    intro v
    rfl
  exact hu.trans_eq (congrArg (fun l : X →ₗ[K] (G t ⧸ S) => finrank K l.range) hcomp)

end GradedCoordinates

end FrobergFour.Mixed

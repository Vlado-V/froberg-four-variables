module

public import FrobergFour.Mixed.CurvePlaneSection
public import FrobergFour.Mixed.CurveBasisBaseChange
import Lean.Elab.Tactic.Omega

/-! Transport the deformation matrices from the actual graded section to its
presentation as a principal plane curve. -/

@[expose] public section

noncomputable section

namespace FrobergFour.Mixed

open Matrix Module

private theorem gradedMultiplyAt_eq_gradedBilinearProduct
    {K A : Type*} [Field K] [CommRing A] [Algebra K A]
    (G : ℕ → Submodule K A) [GradedAlgebra G] {i j t : ℕ}
    (h : i + j = t) (x : G i) (y : G j) :
    gradedMultiplyAt G x h y = gradedBilinearProduct G h x y := by
  subst t
  rfl

section Graded

variable {K A B : Type*} [Field K] [CommRing A] [CommRing B] [Algebra K A] [Algebra K B]
  {G : ℕ → Submodule K A} {P : ℕ → Submodule K B} [GradedAlgebra G] [GradedAlgebra P]
  (φ : ∀ u, G u ≃ₗ[K] P u)
  (hφ : ∀ {i j t : ℕ} (h : i + j = t) (x : G i) (y : G j),
    φ t (gradedBilinearProduct G h x y) = gradedBilinearProduct P h (φ i x) (φ j y))

include hφ in
/-- The graded product tables keep the same entries in corresponding bases. -/
theorem basisMultiplicationTable_gradedEquiv {i j t : ℕ} (h : i + j = t)
    {ι κ w : Type*} [Fintype ι] [Fintype κ] [Fintype w]
    (bu : Basis ι K (P i)) (bc : Basis κ K (P j)) (bw : Basis w K (P t)) :
    basisMultiplicationTable (gradedBilinearProduct G h)
      (bu.map (φ i).symm) (bc.map (φ j).symm) (bw.map (φ t).symm) =
    basisMultiplicationTable (gradedBilinearProduct P h) bu bc bw := by
  funext s
  ext l r
  change bw.repr (φ t (gradedBilinearProduct G h ((φ i).symm (bu s))
    ((φ j).symm (bc l)))) r = _
  rw [hφ]
  simp only [LinearEquiv.apply_symm_apply, basisMultiplicationTable]

include hφ in
/-- Pointwise contraction ranks and their total defect are invariant under
the simultaneous transport of all graded bases. -/
theorem gradedDirectionDefect_gradedEquiv
    {E J w : Type*} [Field E] [Algebra K E] [Fintype J] [Fintype w]
    {ι κ : J → Type*} [∀ j, Fintype (ι j)] [∀ j, Fintype (κ j)]
    {e b : J → ℕ} {t : ℕ} (h : ∀ j, e j + b j = t)
    (bu : ∀ j, Basis (ι j) K (P (e j))) (bc : ∀ j, Basis (κ j) K (P (b j)))
    (bw : Basis w K (P t)) (point : w → E) :
    gradedDirectionDefect G h (fun j => (bu j).map (φ (e j)).symm)
      (fun j => (bc j).map (φ (b j)).symm) (bw.map (φ t).symm) point =
    gradedDirectionDefect P h bu bc bw point := by
  unfold gradedDirectionDefect
  apply Finset.sum_congr rfl
  intro j _
  rw [basisMultiplicationTable_gradedEquiv φ hφ (h j)]

include hφ in
/-- The retained relation image is preserved under the product-compatible
graded equivalences. -/
theorem gradedFamilyMultiplication_range_map {I : Type*} [Fintype I]
    {d c : I → ℕ} {t : ℕ} (h : ∀ i, d i + c i = t) (f : ∀ i, G (d i)) :
    (gradedFamilyMultiplication G f h).range.map (φ t).toLinearMap =
      (gradedFamilyMultiplication P (fun i => φ (d i) (f i)) h).range := by
  have hcomm (x : ∀ i, G (c i)) :
      φ t (gradedFamilyMultiplication G f h x) =
        gradedFamilyMultiplication P (fun i => φ (d i) (f i)) h
          (fun i => φ (c i) (x i)) := by
    simp only [gradedFamilyMultiplication, LinearMap.sum_apply, LinearMap.comp_apply,
      LinearMap.proj_apply, map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [gradedMultiplyAt_eq_gradedBilinearProduct, gradedMultiplyAt_eq_gradedBilinearProduct, hφ]
  ext z
  constructor
  · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
    exact ⟨_, (hcomm x).symm⟩
  · rintro ⟨x, rfl⟩
    let y := fun i => (φ (c i)).symm (x i)
    refine ⟨_, ⟨y, rfl⟩, ?_⟩
    change φ t (gradedFamilyMultiplication G f h y) = _
    rw [hcomm]
    congr 1
    funext i
    exact (φ (c i)).apply_symm_apply (x i)

end Graded

/-- The transpose encoding annihilation of a retained subspace is preserved
in the bases induced by a linear equivalence of the target. -/
theorem toMatrix_subtype_transpose_map_equiv {K U V r w : Type*} [Field K]
    [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V]
    [Fintype r] [DecidableEq r] [Fintype w] (L : U ≃ₗ[K] V) (S : Submodule K U) (T : Submodule K V)
    (h : S.map L.toLinearMap = T) (bs : Basis r K T) (bw : Basis w K V) :
    (LinearMap.toMatrix (bs.map (L.ofSubmodules S T h).symm) (bw.map L.symm) S.subtype)ᵀ =
      (LinearMap.toMatrix bs bw T.subtype)ᵀ := by
  ext i j
  simp only [Matrix.transpose_apply, LinearMap.toMatrix_apply, Basis.map_apply,
    Submodule.subtype_apply, LinearEquiv.ofSubmodules_symm_apply]
  change bw.repr (L (L.symm (bs i).val)) j = bw.repr (bs i).val j
  rw [LinearEquiv.apply_symm_apply]

end FrobergFour.Mixed

namespace FrobergFourMixed.PlaneInductionTuple

open FrobergFour.Mixed Module Matrix Cardinal

attribute [local instance] MvPolynomial.gradedAlgebra principalQuotientGradedAlgebra

variable {m k : ℕ} (d : Fin 1 → ℕ) (a : Fin m → ℕ) (e : Fin k → ℕ)
  {c : Fin m → ℕ} {b : Fin k → ℕ} {t : ℕ}

/-- The image of graded multiplication by the retained equations in the
principal plane-curve presentation. -/
abbrev curvePrincipalRetainedImage (p : Forms (F d a e) 3 (d 0))
    (g : ∀ i, principalGrade p (a i)) (hf : ∀ i, a i + c i = t) :
    Submodule (F d a e) (principalGrade p (1 + t)) :=
  let hf' : ∀ i, a i + (1 + c i) = 1 + t := fun i => by rw [← hf i]; omega
  (gradedFamilyMultiplication (principalGrade p) g hf').range

variable {p : Forms (F d a e) 3 (d 0)}
  (φ : ∀ u, sectionGrade d a e u ≃ₗ[F d a e] principalGrade p u)
  (hφ : ∀ {i j w : ℕ} (h : i + j = w) (x : sectionGrade d a e i) (y : sectionGrade d a e j),
    φ w (gradedBilinearProduct (sectionGrade d a e) h x y) =
      gradedBilinearProduct (principalGrade p) h (φ i x) (φ j y))

include hφ in
/-- The retained image of the actual section maps onto the retained image
of the projected generators on the principal curve. -/
theorem curveRetainedImage_map_principal (hf : ∀ i, a i + c i = t)
    {g : ∀ i, principalGrade p (a i)}
    (hret : ∀ i, φ (a i) (quotientGradeMap (grade d a e) (sectionIdeal d a e) (a i)
      (f d a e i)) = g i) :
    (curveRetainedImage d a e hf).map (φ (1 + t)).toLinearMap =
      curvePrincipalRetainedImage d a e p g hf := by
  let hf' : ∀ i, a i + (1 + c i) = 1 + t := fun i => by rw [← hf i]; omega
  let f' := fun i => quotientGradeMap (grade d a e) (sectionIdeal d a e) (a i) (f d a e i)
  change (gradedFamilyMultiplication (sectionGrade d a e) f' hf').range.map
      (φ (1 + t)).toLinearMap = (gradedFamilyMultiplication (principalGrade p) g hf').range
  rw [gradedFamilyMultiplication_range_map φ hφ hf' f', funext hret]

set_option maxHeartbeats 1000000 in
include hφ in
/-- The geometric strata bound for the principal curve gives the exact
strata condition of the original section, in the transported bases. -/
theorem curvePositiveStrata_of_principal
    (hf : ∀ i, a i + c i = t) (hg : ∀ j, e j + b j = t)
    {g : ∀ i, principalGrade p (a i)}
    (hret : ∀ i, φ (a i) (quotientGradeMap (grade d a e) (sectionIdeal d a e) (a i)
      (f d a e i)) = g i)
    {r w : Type*} [Fintype r] [Fintype w] [DecidableEq r]
    {ι κ : Fin k → Type*} [∀ j, Fintype (ι j)] [∀ j, Fintype (κ j)]
    (bs : Basis r (F d a e) (curvePrincipalRetainedImage d a e p g hf))
    (bu : ∀ j, Basis (ι j) (F d a e) (principalGrade p (1 + e j)))
    (bc : ∀ j, Basis (κ j) (F d a e) (principalGrade p (b j)))
    (bw : Basis w (F d a e) (principalGrade p (1 + t))) :
    let S := curveRetainedImage d a e hf
    let T := curvePrincipalRetainedImage d a e p g hf
    let ψ := (φ (1 + t)).ofSubmodules S T (curveRetainedImage_map_principal d a e φ hφ hf hret)
    let z := finrank (F d a e) (principalGrade p (1 + t) ⧸ T)
    (∀ q : ℕ, let E := DirectionPointField (F d a e) (Σ j, ι j) q
      ∀ (point : w → E), (∃ j, point j = 1) →
        (LinearMap.toMatrix bs bw T.subtype)ᵀ.map (algebraMap (F d a e) E) *ᵥ point = 0 →
        let D := gradedDirectionDefect (principalGrade p) (curveRaisedCofactorDegree hg) bu bc bw point
        0 < D → D < z ∧ Algebra.trdeg (F d a e)
          (IntermediateField.adjoin (F d a e) (Set.range point)) ≤ ((z - 1 - D : ℕ) : Cardinal)) →
    CurvePositiveStrata d a e hf hg (bs.map ψ.symm) (fun j => (bu j).map (φ _).symm)
      (fun j => (bc j).map (φ _).symm) (bw.map (φ _).symm) := by
  intro S T ψ z hstrata q E point hchart hann
  have hST : S.map (φ (1 + t)).toLinearMap = T :=
    curveRetainedImage_map_principal d a e φ hφ hf hret
  have hz : finrank (F d a e) (sectionGrade d a e (1 + t) ⧸ S) = z :=
    (Submodule.Quotient.equiv S T (φ (1 + t)) hST).finrank_eq
  have hmatrix : (LinearMap.toMatrix (bs.map ψ.symm) (bw.map (φ (1 + t)).symm) S.subtype)ᵀ =
      (LinearMap.toMatrix bs bw T.subtype)ᵀ :=
    toMatrix_subtype_transpose_map_equiv (φ (1 + t)) S T hST bs bw
  rw [hmatrix] at hann
  have hD := gradedDirectionDefect_gradedEquiv φ hφ (curveRaisedCofactorDegree hg) bu bc bw point
  dsimp only
  rw [hD, hz]
  exact hstrata q point hchart hann

end FrobergFourMixed.PlaneInductionTuple

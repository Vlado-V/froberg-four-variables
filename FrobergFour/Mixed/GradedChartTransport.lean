module

public import FrobergFour.Mixed.AffineChart
public import Mathlib.Algebra.Field.Equiv

/-! Transport the finite point chart and its degree stabilization along a
graded algebra equivalence. -/

@[expose] public section

namespace FrobergFour.Mixed

open FrobergFourMixed (dehomogenize dehomogeneousPiece homogeneousAwayAlgebra reductionMap)
open HomogeneousLocalization

attribute [local instance] homogeneousAwayAlgebra

noncomputable section

variable {K A B : Type*} [Field K] [CommRing A] [CommRing B] [Algebra K A] [Algebra K B]

def principalQuotientEquiv (e : A ≃ₐ[K] B) {s : A} {t : B} (h : e s = t) :
    (A ⧸ Ideal.span {s}) ≃ₐ[K] (B ⧸ Ideal.span {t}) :=
  Ideal.quotientEquivAlg _ _ e (by
    rw [Ideal.map_span, Set.image_singleton]
    change (Ideal.span {t} : Ideal B) = Ideal.span {e s}
    rw [h])

@[simp] theorem principalQuotientEquiv_apply_mk (e : A ≃ₐ[K] B) {s : A} {t : B}
    (h : e s = t) (x : A) :
    principalQuotientEquiv e h (Ideal.Quotient.mk _ x) = Ideal.Quotient.mk _ (e x) := rfl

variable (G : ℕ → Submodule K A) (D : ℕ → Submodule K B)
  [GradedAlgebra G] [GradedAlgebra D] (e : A ≃ₐ[K] B)

/-- The chart evaluation agrees with the coefficient embedding. -/
def chartEvalAlgHom {L : A} (hL : L ∈ G 1) : A →ₐ[K] Away G L where
  toRingHom := chartEval G hL
  commutes' r := by
    let u : G 0 := ⟨1, SetLike.GradedOne.one_mem⟩
    have hu : ((r • u : G 0) : A) = algebraMap K A r := by
      simp [u, Algebra.smul_def]
    change chartEval G hL (algebraMap K A r) = _
    rw [← hu, chartEval_homogeneous]
    calc
      dehomogenize G hL 0 (r • u) =
          algebraMap K (Away G L) r * dehomogenize G hL 0 u := by
        simpa only [Algebra.smul_def] using (dehomogenize G hL 0).map_smul r u
      _ = algebraMap K (Away G L) r := by
        rw [show u = ⟨1, SetLike.GradedOne.one_mem⟩ from rfl, dehomogenize_one G hL, mul_one]

@[simp] theorem chartEvalAlgHom_homogeneous {L : A} (hL : L ∈ G 1) {i : ℕ} (x : G i) :
    chartEvalAlgHom G hL x.val = dehomogenize G hL i x :=
  chartEval_homogeneous G hL x

/-- The affine section model of the degree-zero chart, with its coefficient action. -/
def awayEquivAffineSectionAlg {L : A} (hL : L ∈ G 1) :
    Away G L ≃ₐ[K] SectionAtOne L :=
  { awayEquivAffineSection G hL with
    commutes' := fun r => by
      let u : G 0 := ⟨1, SetLike.GradedOne.one_mem⟩
      have hu : ((r • u : G 0) : A) = algebraMap K A r := by
        simp [u, Algebra.smul_def]
      have h := (chartEvalAlgHom G hL).commutes r
      rw [← hu, chartEvalAlgHom_homogeneous G hL (r • u)] at h
      rw [← h]
      change chartToAffine G L (dehomogenize G hL 0 (r • u)) = _
      rw [chartToAffine_dehomogenize G hL, hu]
      rfl }

theorem awayEquivAffineSectionAlg_dehomogenize {L : A} (hL : L ∈ G 1) (i : ℕ) (x : G i) :
    awayEquivAffineSectionAlg G hL (dehomogenize G hL i x) = Ideal.Quotient.mk _ x.val :=
  chartToAffine_dehomogenize G hL i x

@[simp] theorem awayEquivAffineSectionAlg_chartEval {L : A} (hL : L ∈ G 1) (x : A) :
    awayEquivAffineSectionAlg G hL (chartEvalAlgHom G hL x) = Ideal.Quotient.mk _ x :=
  (awayEquivAffineSection G hL).apply_symm_apply (Ideal.Quotient.mk _ x)

/-- A compatible algebra equivalence induces an equivalence of point charts. -/
def gradedChartEquiv {L : A} {L' : B} (he : e L = L') (hL : L ∈ G 1) (hL' : L' ∈ D 1) :
    Away G L ≃ₐ[K] Away D L' :=
  (awayEquivAffineSectionAlg G hL).trans
    ((principalQuotientEquiv e (show e (L - 1) = L' - 1 by simp [he])).trans
      (awayEquivAffineSectionAlg D hL').symm)

theorem gradedChartEquiv_chartEval {L : A} {L' : B} (he : e L = L')
    (hL : L ∈ G 1) (hL' : L' ∈ D 1) (x : A) :
    gradedChartEquiv G D e he hL hL' (chartEvalAlgHom G hL x) = chartEvalAlgHom D hL' (e x) := by
  apply (awayEquivAffineSectionAlg D hL').injective
  rw [awayEquivAffineSectionAlg_chartEval, gradedChartEquiv, AlgEquiv.trans_apply,
    AlgEquiv.trans_apply, AlgEquiv.apply_symm_apply, awayEquivAffineSectionAlg_chartEval,
    principalQuotientEquiv_apply_mk]

theorem gradedChartEquiv_dehomogenize {L : A} {L' : B} (he : e L = L')
    (hL : L ∈ G 1) (hL' : L' ∈ D 1) (hgraded : ∀ i, (G i).map e.toLinearMap = D i)
    (i : ℕ) (x : G i) :
    gradedChartEquiv G D e he hL hL' (dehomogenize G hL i x) =
      dehomogenize D hL' i ⟨e x.val, hgraded i ▸ Submodule.mem_map_of_mem x.property⟩ := by
  apply (awayEquivAffineSectionAlg D hL').injective
  rw [awayEquivAffineSectionAlg_dehomogenize, gradedChartEquiv, AlgEquiv.trans_apply,
    AlgEquiv.trans_apply, AlgEquiv.apply_symm_apply, awayEquivAffineSectionAlg_dehomogenize,
    principalQuotientEquiv_apply_mk]

/-- The point-chart equivalence carries each piece of the evaluation filtration
onto the piece in the same degree. -/
theorem gradedChartEquiv_map_piece {L : A} {L' : B} (he : e L = L')
    (hL : L ∈ G 1) (hL' : L' ∈ D 1) (hgraded : ∀ i, (G i).map e.toLinearMap = D i)
    (v : ℤ) :
    (dehomogeneousPiece G hL v).map (gradedChartEquiv G D e he hL hL').toLinearMap =
      dehomogeneousPiece D hL' v := by
  by_cases hv : 0 ≤ v
  · simp only [dehomogeneousPiece, ite_eq_left hv]
    let i := v.toNat
    let e_i := e.toLinearEquiv.ofSubmodules _ _ (hgraded i)
    ext x
    constructor
    · rintro ⟨_, ⟨u, rfl⟩, rfl⟩
      exact ⟨e_i u, (gradedChartEquiv_dehomogenize G D e he hL hL' hgraded i u).symm⟩
    · rintro ⟨w, rfl⟩
      obtain ⟨u, rfl⟩ := e_i.surjective w
      exact ⟨_, ⟨u, rfl⟩, gradedChartEquiv_dehomogenize G D e he hL hL' hgraded i u⟩
  · simp [dehomogeneousPiece, hv]

theorem gradedChartData_of_equiv (hgraded : ∀ i, (G i).map e.toLinearMap = D i)
    {L : A} {L' : B} (he : e L = L') (hL : L ∈ G 1) (hL' : L' ∈ D 1) (s : ℕ)
    (hField : IsField (Away D L')) (hreg : L' ∈ nonZeroDivisors B)
    (stable : ∀ i : ℕ, s < i → reductionMap D L' i = 0) :
    IsField (Away G L) ∧ L ∈ nonZeroDivisors A ∧
      (∀ i : ℕ, s < i → reductionMap G L i = 0) := by
  refine ⟨?_, ?_, ?_⟩
  · exact (gradedChartEquiv G D e he hL hL').toMulEquiv.isField hField
  · subst L'
    apply mem_nonZeroDivisors_iff_left.mpr
    intro x hx
    apply e.injective
    rw [map_zero]
    apply mem_nonZeroDivisors_iff_left.mp hreg
    rw [← map_mul, hx, map_zero]
  · subst L'
    intro i hi
    apply LinearMap.ext
    intro x
    let f := principalQuotientEquiv e (show e L = e L from rfl)
    let y : D i := ⟨e x.val, hgraded i ▸ Submodule.mem_map_of_mem x.property⟩
    have hy := LinearMap.congr_fun (stable i hi) y
    apply f.injective
    change f (Ideal.Quotient.mk _ x.val) = f 0
    rw [principalQuotientEquiv_apply_mk, map_zero]
    exact hy

end

end FrobergFour.Mixed

module

public import FrobergFour.Mixed.EarlyDirectional
public import FrobergFour.Mixed.EarlyRankDimension
public import FrobergFour.Mixed.EarlyGenericCovector
public import FrobergFour.Mixed.EarlyScalarExtension
public import FrobergFour.Mixed.EarlyDualPi
public import FrobergFour.Mixed.GenericFibre
import Lean.Elab.Tactic.Omega

/-! Appendix A.2 for the actual generic mixed-degree tuple. -/

@[expose] public section

noncomputable section

open scoped BigOperators

namespace FrobergFourMixed.Early

open Module Matrix

variable {K : Type*} [Field K] {r t : ℕ}

def dualCoordinates {I T : Type*} [AddCommGroup T] [Module K T] (b : Basis I K T) :
    Module.Dual K T ≃ₗ[K] (I → K) where
  toFun φ i := φ (b i)
  invFun a := b.constr K a
  left_inv φ := b.constr_self K φ
  right_inv a := by funext i; exact b.constr_basis K a i
  map_add' φ ψ := by rfl
  map_smul' a φ := by rfl

@[simp] theorem dualCoordinates_apply {I T : Type*} [AddCommGroup T] [Module K T]
    (b : Basis I K T) (φ : Module.Dual K T) (i : I) :
    dualCoordinates b φ i = φ (b i) := rfl

theorem mem_dualKernel_iff_vecMul_eq_zero {I J V T : Type*}
    [AddCommGroup V] [Module K V] [AddCommGroup T] [Module K T]
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (b : Basis I K V) (c : Basis J K T) (f : V →ₗ[K] T) (φ : Module.Dual K T) :
    φ ∈ f.dualMap.ker ↔ dualCoordinates c φ ᵥ* LinearMap.toMatrix b c f = 0 := by
  have h : dualCoordinates c φ ᵥ* LinearMap.toMatrix b c f = dualCoordinates b (f.dualMap φ) := by
    funext i
    have h := congrArg φ (c.sum_repr (f (b i)))
    simp only [map_sum, map_smul, smul_eq_mul] at h
    simpa only [vecMul, dotProduct, dualCoordinates_apply, LinearMap.toMatrix_apply,
      LinearMap.dualMap_apply, mul_comm] using h
  rw [h, LinearMap.mem_ker]
  exact (map_eq_zero_iff (dualCoordinates b) (dualCoordinates b).injective).symm

section Directions

variable {k : Type*} [Field k] [Algebra k K]

set_option maxHeartbeats 1000000 in
/-- The lower dimension bound comes from all independent coefficient directions
at once, despite the complementary degrees being different. -/
theorem hilbertFunction_of_independent_directions {d : Fin r → ℕ}
    (a : CoefficientIndex 4 d → K) (Φ : Module.Dual K (Forms K 4 t))
    (hΦ : Φ ∈ (multiplication (coefficientForms K 4 d a) t).dualMap.ker)
    (partials : CoefficientIndex 4 d → Derivation k K K)
    (hpartials : ∀ c c', partials c (a c') = if c = c' then 1 else 0)
    (haux : (multiplication (coefficientForms K 4 d a) t).dualMap.ker ≤
      (differentiatedFunctionalMap (k := k) Φ).range)
    (hgap : ∀ i, 0 < t - d i → 3 ≤ d i - (t - d i)) :
    hilbertFunction K 4 (degreeIdeal K 4 d (coefficientForms K 4 d a)) t =
      (4 + t - 1).choose t - ∑ i,
        if d i ≤ t then (4 + (t - d i) - 1).choose (t - d i) else 0 := by
  classical
  let V := fun i : Fin r => Multipliers K 4 (d i) t
  let μ := multiplication (coefficientForms K 4 d a) t
  let L := (differentiatedFunctionalMap (k := k) Φ).range
  let F := LinearMap.pi (fun i : Fin r =>
    (contraction Φ (d i)).comp (LinearMap.proj i))
  let e := (dualPiEquiv (K := K) (V := fun i : Fin r => ↥(V i))).symm
  let W := F.range.map e.toLinearMap
  have hW : W ≤ L.map μ.dualMap := by
    rintro _ ⟨ψ, ⟨f, rfl⟩, rfl⟩
    let η : CoefficientIndex 4 d → K := fun c =>
      (formsBasis K 4 (d c.1)).equivFun (f c.1) c.2
    let δ : Derivation k K K := ∑ c, η c • partials c
    have hδ : δ ∘ a = η := by
      funext c
      simp [δ, hpartials, Finset.sum_ite_eq']
    have hf (i : Fin r) : coefficientForms K 4 d η i = f i := by
      apply (formsBasis K 4 (d i)).equivFun.injective
      funext j
      exact coefficientForms_coordinates η i j
    have hm : differentiatedFunctional δ Φ ∈ L := ⟨δ, rfl⟩
    refine ⟨-differentiatedFunctional δ Φ, L.neg_mem hm, ?_⟩
    change (multiplication (coefficientForms K 4 d a) t).dualMap
      (-differentiatedFunctional δ Φ) = e (F f)
    rw [map_neg, differentiatedFunctional_identity δ Φ a hΦ, neg_neg, hδ]
    apply LinearMap.ext
    intro v
    change (∑ i, (contraction Φ (d i) (coefficientForms K 4 d η i)).comp
      (LinearMap.proj i)) v = e (F f) v
    rw [show e = (dualPiEquiv (K := K) (V := fun i : Fin r => ↥(V i))).symm from rfl,
      dualPiEquiv_symm_apply]
    simp only [F, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply,
      LinearMap.pi_apply, hf]
  have hWdim : finrank K W = ∑ i, finrank K (contraction Φ (d i)).range := by
    rw [show W = F.range.map e.toLinearMap from rfl, e.finrank_map_eq]
    exact finrank_range_pi_proj (fun i : Fin r => contraction Φ (d i))
  have hL := finrank_ker_add_le_of_le_map μ.dualMap haux hW
  rw [hWdim] at hL
  have hweighted (i : Fin r) : finrank K (V i) * finrank K L ≤
      finrank K (Forms K 4 t) * finrank K (contraction Φ (d i)).range := by
    have hl : finrank K L ≤ finrank K (Forms K 4 t ⧸ kernelProduct Φ (d i)) := by
      rw [(Subspace.quotEquivAnnihilator (kernelProduct Φ (d i))).finrank_eq]
      exact Submodule.finrank_mono (differentiatedFunctionalMap_range_le Φ (d i))
    exact (Nat.mul_le_mul_left _ hl).trans (kernelProduct_codim_mul_le Φ (d i) (hgap i))
  have hrank (i : Fin r) : finrank K (contraction Φ (d i)).range ≤ finrank K (V i) := by
    simpa only [Subspace.dual_finrank_eq] using Submodule.finrank_le (contraction Φ (d i)).range
  have hnull := μ.dualMap.finrank_range_add_finrank_ker
  rw [LinearMap.finrank_range_dualMap_eq_finrank_range, Subspace.dual_finrank_eq] at hnull
  have hc : finrank K μ.dualMap.ker ≤ finrank K (Forms K 4 t) := by omega
  have hdim := cokernel_le_of_weighted_dimension_bounds (fun i => finrank K (V i))
    (fun i => finrank K (contraction Φ (d i)).range) hc hrank hL hweighted
  have hsource := μ.finrank_range_le
  rw [Module.finrank_pi_fintype] at hsource
  have heq : finrank K μ.dualMap.ker = finrank K (Forms K 4 t) - ∑ i, finrank K (V i) := by
    change finrank K μ.range ≤ ∑ i, finrank K (V i) at hsource
    omega
  have hh := hilbertFunction_add_rank (coefficientForms K 4 d a) t
  change _ + finrank K μ.range = _ at hh
  have hh' := finrank_forms (K := K) (n := 4) t
  have h := calc
      hilbertFunction K 4 (degreeIdeal K 4 d (coefficientForms K 4 d a)) t =
        finrank K μ.dualMap.ker := by omega
      _ = _ := heq
  simpa only [V, finrank_multipliers, finrank_forms] using h

end Directions

open FrobergFour.GenericCovector

/-- Generic multiplication in Appendix A.2 attains maximal rank in its
actual homogeneous quotient. Degrees above the target have zero source. -/
theorem genericHilbertFunction_early {d : Fin r → ℕ} (a : ℕ)
    (ha : ∀ i, a ≤ d i) (ht : t ≤ 2 * a - 3) :
    genericHilbertFunction 4 d t =
      (4 + t - 1).choose t - ∑ i,
        if d i ≤ t then (4 + (t - d i) - 1).choose (t - d i) else 0 := by
  classical
  let K := GenericField 4 d
  let A := LinearMap.toMatrix (sourceBasis K 4 d t) (formsBasis K 4 t)
    (multiplication (coefficientForms K 4 d (genericCoefficients 4 d)) t)
  let C := (Matrix.vecMulLinear A).ker
  let ι := Fin (finrank K C)
  let b : Basis ι K C := Module.finBasis K C
  let E := ParameterField K ι
  let g := algebraMap K E ∘ genericCoefficients 4 d
  let μ := multiplication (coefficientForms E 4 d g) t
  let B := LinearMap.toMatrix (sourceBasis E 4 d t) (formsBasis E 4 t) μ
  have hB : B = A.map (algebraMap K E) :=
    multiplicationMatrix_coefficient_extension (algebraMap K E) (genericCoefficients 4 d) t
  let φ : ι → Sym (Fin 4) t → K := fun i => (b i).val
  let f := covector K φ
  let ec := dualCoordinates (formsBasis E 4 t)
  let Φ := ec.symm f
  have hΦcoordinates : ec Φ = f := ec.apply_symm_apply f
  have hΦ : Φ ∈ μ.dualMap.ker := by
    rw [mem_dualKernel_iff_vecMul_eq_zero (sourceBasis E 4 d t) (formsBasis E 4 t) μ Φ]
    change ec Φ ᵥ* B = 0
    rw [hΦcoordinates, hB]
    exact covector_vecMul_eq_zero K A φ (fun i => (b i).property)
  let partials : CoefficientIndex 4 d → Derivation ℚ E E :=
    fun c => coefficientExtension K ℚ (ι := ι)
      (FrobergFour.coefficientPartialDerivation ℚ K c)
  have hp : ∀ c c', partials c (g c') = if c = c' then 1 else 0 := by
    intro c c'
    change coefficientExtension K ℚ (FrobergFour.coefficientPartialDerivation ℚ K c)
      (algebraMap K E (genericCoefficients 4 d c')) = _
    rw [coefficientExtension_algebraMap]
    change algebraMap K E (FrobergFour.coefficientPartialDerivation ℚ K c
      (algebraMap (MvPolynomial (CoefficientIndex 4 d) ℚ) K (MvPolynomial.X c'))) = _
    rw [FrobergFour.coefficientPartialDerivation_X]
    split_ifs <;> simp
  have haux : μ.dualMap.ker ≤ (differentiatedFunctionalMap (k := ℚ) Φ).range := by
    intro ψ hψ
    have hs := span_parameterDerivatives_basis_eq_leftKernel K A b
    have hψcoord : ec ψ ∈ Submodule.span E
        (Set.range fun i : ι => parameterPartial K i ∘ f) := by
      rw [hs]
      change ec ψ ᵥ* A.map (algebraMap K E) = 0
      rw [← hB]
      exact (mem_dualKernel_iff_vecMul_eq_zero (sourceBasis E 4 d t)
        (formsBasis E 4 t) μ ψ).mp hψ
    have hspan : Submodule.span E (Set.range fun i : ι => parameterPartial K i ∘ f) ≤
        ((differentiatedFunctionalMap (k := ℚ) Φ).range).comap ec.symm.toLinearMap := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i, rfl⟩
      change ec.symm (parameterPartial K i ∘ f) ∈
        (differentiatedFunctionalMap (k := ℚ) Φ).range
      refine ⟨(parameterPartial K i).restrictScalars ℚ, ?_⟩
      apply ec.injective
      rw [ec.apply_symm_apply]
      funext j
      change differentiatedFunctional ((parameterPartial K i).restrictScalars ℚ) Φ
          (formsBasis E 4 t j) = _
      rw [differentiatedFunctional_basis]
      change parameterPartial K i (ec Φ j) = parameterPartial K i (f j)
      rw [hΦcoordinates]
    have h := hspan hψcoord
    change ec.symm (ec ψ) ∈ (differentiatedFunctionalMap (k := ℚ) Φ).range at h
    simpa only [ec.symm_apply_apply] using h
  have hgap (i : Fin r) (hi : 0 < t - d i) : 3 ≤ d i - (t - d i) := by
    have hd := ha i
    omega
  have hh := hilbertFunction_of_independent_directions g Φ hΦ partials hp haux hgap
  rw [hilbertFunction_coefficient_extension (algebraMap K E) (genericCoefficients 4 d) t] at hh
  exact hh

end FrobergFourMixed.Early

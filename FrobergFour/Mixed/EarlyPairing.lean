module

public import FrobergFour.Mixed.CoefficientMatrix
public import FrobergFour.Mixed.EarlyParityProduct
public import FrobergFour.Mixed.EarlyDerivationKernel
public import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic.Ring

/-! Pairing kernels for an actual mixed-degree multiplication map. -/

@[expose] public section

noncomputable section

open scoped BigOperators

namespace FrobergFourMixed.Early

open Module Matrix MvPolynomial

variable {K : Type*} [Field K] {t : ℕ}

/-- The pairing `Φ(wu)` formed from the actual complementary degree. -/
def contraction (Φ : Module.Dual K (Forms K 4 t)) (d : ℕ) :
    Forms K 4 d →ₗ[K] Module.Dual K (Multipliers K 4 d t) where
  toFun w := Φ.comp (multiplyForm w)
  map_add' w v := by
    ext u
    change Φ (multiplyForm (w + v) u) = Φ (multiplyForm w u) + Φ (multiplyForm v u)
    rw [← map_add]
    exact congrArg Φ (Subtype.ext (add_mul w.val v.val u.val))
  map_smul' a w := by
    ext u
    change Φ (multiplyForm (a • w) u) = a • Φ (multiplyForm w u)
    rw [← map_smul]
    exact congrArg Φ (Subtype.ext (smul_mul_assoc a w.val u.val))

@[simp] theorem contraction_apply (Φ : Module.Dual K (Forms K 4 t)) {d : ℕ}
    (w : Forms K 4 d) (u : Multipliers K 4 d t) :
    contraction Φ d w u = Φ (multiplyForm w u) := rfl

abbrev multiplierKernel (Φ : Module.Dual K (Forms K 4 t)) (d : ℕ) :=
  (contraction Φ d).flip.ker

abbrev formKernel (Φ : Module.Dual K (Forms K 4 t)) (d : ℕ) :=
  (contraction Φ d).ker

theorem mem_multiplierKernel_iff (Φ : Module.Dual K (Forms K 4 t)) {d : ℕ}
    (u : Multipliers K 4 d t) :
    u ∈ multiplierKernel Φ d ↔ ∀ w : Forms K 4 d, Φ (multiplyForm w u) = 0 := by
  simp [LinearMap.ext_iff]

theorem mem_formKernel_iff (Φ : Module.Dual K (Forms K 4 t)) {d : ℕ} (w : Forms K 4 d) :
    w ∈ formKernel Φ d ↔ ∀ u : Multipliers K 4 d t, Φ (multiplyForm w u) = 0 := by
  simp [LinearMap.ext_iff]

/-- Span of the products of the two kernels in the target piece. -/
def kernelProduct (Φ : Module.Dual K (Forms K 4 t)) (d : ℕ) :
    Submodule K (Forms K 4 t) :=
  Submodule.span K (Set.range fun p : formKernel Φ d × multiplierKernel Φ d =>
    multiplyForm p.1.val p.2.val)

theorem kernelProduct_map_subtype (Φ : Module.Dual K (Forms K 4 t)) (d : ℕ) :
    (kernelProduct Φ d).map (Forms K 4 t).subtype =
      (formKernel Φ d).map (Forms K 4 d).subtype *
      (multiplierKernel Φ d).map (Multipliers K 4 d t).subtype := by
  apply le_antisymm
  · apply Submodule.map_le_iff_le_comap.mpr
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨w, u⟩, rfl⟩
    exact Submodule.mul_mem_mul ⟨w.val, w.property, rfl⟩ ⟨u.val, u.property, rfl⟩
  · apply Submodule.mul_le.mpr
    rintro _ ⟨w, hw, rfl⟩ _ ⟨u, hu, rfl⟩
    exact ⟨multiplyForm w u,
      Submodule.subset_span ⟨(⟨w, hw⟩, ⟨u, hu⟩), rfl⟩, rfl⟩

theorem multiplierKernel_mul_le_formKernel (Φ : Module.Dual K (Forms K 4 t))
    {d : ℕ} (hd : d ≤ t) (hm : t - d ≤ d) :
    (multiplierKernel Φ d).map (Multipliers K 4 d t).subtype * Forms K 4 (d - (t - d)) ≤
      (formKernel Φ d).map (Forms K 4 d).subtype := by
  apply Submodule.mul_le.mpr
  rintro _ ⟨u, hu, rfl⟩ a ha
  have hmem (v : Multipliers K 4 d t) : v.val.IsHomogeneous (t - d) := by
    have hv := v.property
    have hM : Multipliers K 4 d t = Forms K 4 (t - d) := ite_eq_left hd
    exact Eq.mp (congrArg (fun S : Submodule K (Poly K 4) => v.val ∈ S) hM) hv
  let au : Forms K 4 d := ⟨u.val * a, by
    have hh := (hmem u).mul (show a.IsHomogeneous (d - (t - d)) from ha)
    rwa [Nat.add_sub_of_le hm] at hh⟩
  refine ⟨au, (mem_formKernel_iff Φ _).mpr fun v => ?_, rfl⟩
  let av : Forms K 4 d := ⟨a * v.val, by
    have hh := (show a.IsHomogeneous (d - (t - d)) from ha).mul (hmem v)
    rwa [Nat.sub_add_cancel hm] at hh⟩
  have he : multiplyForm au v = multiplyForm av u := by
    apply Subtype.ext
    change (u.val * a) * v.val = (a * v.val) * u.val
    ring
  rw [he]
  exact (mem_multiplierKernel_iff Φ u).mp hu av

/-- The codimension of the multiplier kernel is the contraction rank. -/
theorem finrank_quotient_multiplierKernel (Φ : Module.Dual K (Forms K 4 t)) (d : ℕ) :
    finrank K (Multipliers K 4 d t ⧸ multiplierKernel Φ d) =
      finrank K (contraction Φ d).range := by
  rw [(contraction Φ d).flip.quotKerEquivRange.finrank_eq]
  have hflip : (contraction Φ d).flip = (contraction Φ d).dualMap.comp
      (Module.evalEquiv K (Multipliers K 4 d t)).toLinearMap := by
    ext u w
    rfl
  rw [hflip, LinearMap.range_comp, LinearEquiv.range, Submodule.map_top,
    LinearMap.finrank_range_dualMap_eq_finrank_range]

/-- The denominator-cleared rank-stratum estimate from Appendix A. -/
theorem kernelProduct_codim_mul_le (Φ : Module.Dual K (Forms K 4 t)) (d : ℕ)
    (hgap : 0 < t - d → 3 ≤ d - (t - d)) :
    finrank K (Multipliers K 4 d t) * finrank K (Forms K 4 t ⧸ kernelProduct Φ d) ≤
      finrank K (Forms K 4 t) * finrank K (contraction Φ d).range := by
  by_cases hd : d ≤ t
  · by_cases hq : t - d = 0
    · -- Degree-zero multipliers are constants. A nonzero functional pairs
      -- with some form, then the contraction is onto the one-dimensional dual.
      have hdt : d = t := by omega
      subst d
      have hb : finrank K (Multipliers K 4 t t) = 1 := by simp [finrank_multipliers]
      by_cases hΦ : Φ = 0
      · subst Φ
        -- Full pairing kernels give every target form as a product with 1.
        have hP : kernelProduct (0 : Module.Dual K (Forms K 4 t)) t = ⊤ := by
          apply top_unique
          intro v _
          let u : Multipliers K 4 t t := ⟨1, by
            simp only [Multipliers, le_refl, ite_eq_left, Nat.sub_self]
            exact isHomogeneous_one (Fin 4) K⟩
          have hu : u ∈ multiplierKernel (0 : Module.Dual K (Forms K 4 t)) t :=
            (mem_multiplierKernel_iff 0 _).mpr fun _ => LinearMap.zero_apply _
          have hw : v ∈ formKernel (0 : Module.Dual K (Forms K 4 t)) t :=
            (mem_formKernel_iff 0 _).mpr fun _ => LinearMap.zero_apply _
          exact Submodule.subset_span ⟨(⟨v, hw⟩, ⟨u, hu⟩), Subtype.ext (mul_one _)⟩
        rw [hP]
        simp [Submodule.finrank_quotient]
      · have hr : 0 < finrank K (contraction Φ t).range := by
          by_contra! hzero
          have hz : (contraction Φ t).range = ⊥ :=
            Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero hzero)
          apply hΦ
          ext w
          let u : Multipliers K 4 t t := ⟨1, by
            simp only [Multipliers, le_refl, ite_eq_left, Nat.sub_self]
            exact isHomogeneous_one (Fin 4) K⟩
          have hmem : contraction Φ t w ∈ (contraction Φ t).range := ⟨w, rfl⟩
          rw [hz, Submodule.mem_bot] at hmem
          have he : multiplyForm w u = w := Subtype.ext (mul_one _)
          simpa only [contraction_apply, he, LinearMap.zero_apply] using LinearMap.congr_fun hmem u
        rw [hb, one_mul]
        exact (Submodule.finrank_quotient_le _).trans (by simpa using Nat.mul_le_mul_left _ hr)
    · let q := t - d
      let U := (multiplierKernel Φ d).map (Multipliers K 4 d t).subtype
      let W := (formKernel Φ d).map (Forms K 4 d).subtype
      have hM : Multipliers K 4 d t = Forms K 4 q := ite_eq_left hd
      have hU : U ≤ Forms K 4 q := by
        rw [← hM]
        exact Submodule.map_le_iff_le_comap.mpr (fun v _ => v.property)
      have hW : W ≤ Forms K 4 d := Submodule.map_le_iff_le_comap.mpr (fun v _ => v.property)
      have hgap' : 3 ≤ d - q := hgap (Nat.pos_of_ne_zero hq)
      have hprod := parity_product_dimension_bound U W hU hW hgap'
        (multiplierKernel_mul_le_formKernel Φ hd (by omega))
      have ht : d + q = t := Nat.add_sub_of_le hd
      rw [ht, mul_comm U W, ← kernelProduct_map_subtype] at hprod
      rw [Submodule.finrank_map_subtype_eq, ← finrank_forms (K := K) (n := 4),
        ← finrank_forms (K := K) (n := 4),
        ← Submodule.finrank_quotient] at hprod
      have hu : finrank K U = finrank K (multiplierKernel Φ d) :=
        Submodule.finrank_map_subtype_eq _ _
      have hB : finrank K (Multipliers K 4 d t) = finrank K (Forms K 4 q) := by rw [hM]
      rw [← hB, hu, ← Submodule.finrank_quotient, finrank_quotient_multiplierKernel] at hprod
      exact hprod
  · rw [finrank_multipliers, ite_eq_right hd, zero_mul]
    exact Nat.zero_le _

/-- The catalecticant matrix in the monomial bases. -/
def contractionMatrix (Φ : Module.Dual K (Forms K 4 t)) (d : ℕ) :
    Matrix (Sym (Fin 4) d) (MultiplierMonomial 4 d t) K := fun i j =>
  Φ (multiplyForm (formsBasis K 4 d i) (multiplierBasis K 4 d t j))

theorem contraction_eq_dotProduct (Φ : Module.Dual K (Forms K 4 t)) {d : ℕ}
    (w : Forms K 4 d) (u : Multipliers K 4 d t) :
    contraction Φ d w u = (formsBasis K 4 d).equivFun w ⬝ᵥ
      (contractionMatrix Φ d *ᵥ (multiplierBasis K 4 d t).equivFun u) := by
  classical
  conv_lhs => rw [← (formsBasis K 4 d).sum_repr w, ← (multiplierBasis K 4 d t).sum_repr u]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
    smul_eq_mul, Basis.equivFun_apply, dotProduct, mulVec, contractionMatrix,
    contraction_apply]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem multiplierKernel_mulVec_eq_zero (Φ : Module.Dual K (Forms K 4 t))
    {d : ℕ} (u : Multipliers K 4 d t) (hu : u ∈ multiplierKernel Φ d) :
    contractionMatrix Φ d *ᵥ (multiplierBasis K 4 d t).equivFun u = 0 := by
  funext i
  have h : contraction Φ d (formsBasis K 4 d i) u = 0 :=
    (mem_multiplierKernel_iff Φ u).mp hu _
  rw [contraction_eq_dotProduct] at h
  simpa [dotProduct, Finsupp.single_apply] using h

theorem formKernel_vecMul_eq_zero (Φ : Module.Dual K (Forms K 4 t))
    {d : ℕ} (w : Forms K 4 d) (hw : w ∈ formKernel Φ d) :
    (formsBasis K 4 d).equivFun w ᵥ* contractionMatrix Φ d = 0 := by
  funext j
  have h : contraction Φ d w (multiplierBasis K 4 d t j) = 0 :=
    (mem_formKernel_iff Φ w).mp hw _
  rw [contraction_eq_dotProduct] at h
  simpa [mulVec, dotProduct, vecMul, Finsupp.single_apply] using h

variable {k : Type*} [CommRing k] [Algebra k K]

def differentiatedFunctional (δ : Derivation k K K) (Φ : Module.Dual K (Forms K 4 t)) :
    Module.Dual K (Forms K 4 t) :=
  (formsBasis K 4 t).constr K (fun i => δ (Φ (formsBasis K 4 t i)))

@[simp] theorem differentiatedFunctional_basis (δ : Derivation k K K)
    (Φ : Module.Dual K (Forms K 4 t)) (i : Sym (Fin 4) t) :
    differentiatedFunctional δ Φ (formsBasis K 4 t i) = δ (Φ (formsBasis K 4 t i)) := by
  simp [differentiatedFunctional]

theorem multiplyForm_basis_basis {d : ℕ} (i : Sym (Fin 4) d) (j : MultiplierMonomial 4 d t) :
    ∃ a : Sym (Fin 4) t,
      multiplyForm (formsBasis K 4 d i) (multiplierBasis K 4 d t j) = formsBasis K 4 t a := by
  let a := monomialExponent 4 d i + monomialExponent 4 (t - d) j.val
  have ha : a.degree = t := by
    change (monomialExponent 4 d i + monomialExponent 4 (t - d) j.val).degree = t
    have hi : (monomialExponent 4 d i).degree = d := (Sym.equivNatSum (Fin 4) d i).property
    have hj : (monomialExponent 4 (t - d) j.val).degree = t - d :=
      (Sym.equivNatSum (Fin 4) (t - d) j.val).property
    rw [map_add, hi, hj, Nat.add_sub_of_le j.property]
  let m := (Sym.equivNatSum (Fin 4) t).symm ⟨a, ha⟩
  have hm : monomialExponent 4 t m = a :=
    congrArg Subtype.val ((Sym.equivNatSum (Fin 4) t).apply_symm_apply ⟨a, ha⟩)
  refine ⟨m, Subtype.ext ?_⟩
  change (formsBasis K 4 d i).val * (multiplierBasis K 4 d t j).val = _
  rw [formsBasis_val, multiplierBasis_val, monomial_mul_monomial, formsBasis_val, hm, one_mul]

theorem differentiatedFunctional_contractionMatrix (δ : Derivation k K K)
    (Φ : Module.Dual K (Forms K 4 t)) (d : ℕ) :
    contractionMatrix (differentiatedFunctional δ Φ) d = (contractionMatrix Φ d).map δ := by
  ext i j
  obtain ⟨a, h⟩ := multiplyForm_basis_basis (K := K) i j
  simp [contractionMatrix, h]

theorem differentiatedFunctional_mem_annihilator (δ : Derivation k K K)
    (Φ : Module.Dual K (Forms K 4 t)) (d : ℕ) :
    differentiatedFunctional δ Φ ∈ (kernelProduct Φ d).dualAnnihilator := by
  rw [Submodule.mem_dualAnnihilator]
  have hle : kernelProduct Φ d ≤ (differentiatedFunctional δ Φ).ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨w, u⟩, rfl⟩
    change contraction (differentiatedFunctional δ Φ) d w.val u.val = 0
    rw [contraction_eq_dotProduct, differentiatedFunctional_contractionMatrix]
    exact FrobergFour.vecMul_derivation_mulVec_eq_zero δ (contractionMatrix Φ d)
      ((multiplierBasis K 4 d t).equivFun u.val) ((formsBasis K 4 d).equivFun w.val)
      (multiplierKernel_mulVec_eq_zero Φ u.val u.property)
      (formKernel_vecMul_eq_zero Φ w.val w.property)
  exact fun v hv => hle hv

end FrobergFourMixed.Early

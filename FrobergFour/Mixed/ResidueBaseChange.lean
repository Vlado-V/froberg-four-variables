module

public import FrobergFour.Mixed.ResidueMaximalRank
public import FrobergFour.Mixed.ResiduePairing
public import FrobergFour.Mixed.TranscendentalBaseChange
public import Mathlib.LinearAlgebra.Dual.BaseChange
public import Mathlib.RingTheory.Flat.Basic

/-! # Residue orthogonals after adjoining independent parameters -/

@[expose] public section

namespace FrobergFour.Mixed

open scoped TensorProduct

variable {k E : Type*} [Field k] [Field E] [Algebra k E] [FiniteDimensional k E]

omit [FiniteDimensional k E] in
/-- A nonzero residue functional remains nonzero after extending coefficients. -/
theorem residueBaseChange_ne_zero {L : Type*} [Field L] [Algebra k L]
    (ρ : Module.Dual k E) (hρ : ρ ≠ 0) : Module.Dual.baseChange L ρ ≠ 0 := by
  intro h
  apply hρ
  ext e
  have he := DFunLike.congr_fun h ((1 : L) ⊗ₜ[k] e)
  change (Module.Dual.baseChange L ρ) ((1 : L) ⊗ₜ[k] e) = 0 at he
  have he' : algebraMap k L (ρ e) = 0 := by simpa [Algebra.smul_def] using he
  exact (map_eq_zero_iff _ (RingHom.injective (algebraMap k L))).mp he'

/-- Every nonzero functional on the extended point field is represented by
a nonzero residue multiplier. -/
theorem exists_baseChange_residue_multiplier {L : Type*} [Field L] [Algebra k L]
    [IsDomain (L ⊗[k] E)] (ρ : Module.Dual k E) (hρ : ρ ≠ 0)
    (φ : Module.Dual L (L ⊗[k] E)) (hφ : φ ≠ 0) :
    ∃ x : L ⊗[k] E, x ≠ 0 ∧ ∀ z, φ z = (Module.Dual.baseChange L ρ) (x * z) := by
  let _ : Field (L ⊗[k] E) := (IsField.of_isDomain_of_finite L (L ⊗[k] E)).toField
  exact exists_residue_multiplier _ _ (residueBaseChange_ne_zero ρ hρ) hφ

/-- Extension of the coefficient field preserves residue orthogonals whenever
the scalar extension of the finite point field is a domain. -/
theorem residueOrthogonal_baseChange_of_isDomain {L : Type*} [Field L] [Algebra k L]
    [IsDomain (L ⊗[k] E)] (ρ : E →ₗ[k] k) (hρ : ρ ≠ 0) (V : Submodule k E) :
    letI : Field (L ⊗[k] E) := (IsField.of_isDomain_of_finite L (L ⊗[k] E)).toField
    residueOrthogonal (Module.Dual.baseChange L ρ) (V.baseChange L) =
      (residueOrthogonal ρ V).baseChange L := by
  let T := L ⊗[k] E
  let _ : Field T := (IsField.of_isDomain_of_finite L T).toField
  let ρL := Module.Dual.baseChange L ρ
  have hρL : ρL ≠ 0 := residueBaseChange_ne_zero ρ hρ
  have hle : (residueOrthogonal ρ V).baseChange L ≤ residueOrthogonal ρL (V.baseChange L) := by
    rw [Submodule.baseChange_eq_span, Submodule.span_le]
    rintro _ ⟨w, hw, rfl⟩
    rw [SetLike.mem_coe, mem_residueOrthogonal]
    let f := ρL.comp (LinearMap.mul L T ((1 : L) ⊗ₜ[k] w))
    have hker : V.baseChange L ≤ f.ker := by
      rw [Submodule.baseChange_eq_span, Submodule.span_le]
      rintro _ ⟨v, hv, rfl⟩
      change ρL (((1 : L) ⊗ₜ[k] w) * ((1 : L) ⊗ₜ[k] v)) = 0
      have hzero := (mem_residueOrthogonal ρ V w).mp hw v hv
      simp [ρL, Algebra.TensorProduct.tmul_mul_tmul, mul_comm w v, hzero]
    intro z hz
    change ρL (z * ((1 : L) ⊗ₜ[k] w)) = 0
    rw [mul_comm]
    exact hker hz
  have hdim (U : Submodule k E) : Module.finrank L (U.baseChange L) = Module.finrank k U :=
    (Submodule.toBaseChange.toLinearEquiv L U).finrank_eq.symm.trans
      (Module.finrank_baseChange (R := L))
  have hn : Module.finrank L T = Module.finrank k E := Module.finrank_baseChange
  apply (Submodule.eq_of_le_of_finrank_eq hle ?_).symm
  have hbase := finrank_add_finrank_residueOrthogonal ρ hρ V
  have hext := finrank_add_finrank_residueOrthogonal ρL hρL (V.baseChange L)
  rw [hdim] at hext ⊢
  change _ = _ at hext
  rw [show Module.finrank L (L ⊗[k] E) = Module.finrank k E from hn] at hext
  exact Nat.add_left_cancel (hbase.trans hext.symm)

/-- The annihilator of a piece under the scalar-extended residue pairing is the
scalar extension of the original annihilator. -/
theorem residuePairing_orthogonal_baseChange {L : Type*} [Field L] [Algebra k L]
    [IsDomain (L ⊗[k] E)] (ρ : E →ₗ[k] k) (hρ : ρ ≠ 0) (V : Submodule k E) :
    (V.baseChange L).dualAnnihilator.comap
      (FrobergFourMixed.residuePairing (Module.Dual.baseChange L ρ)) =
        (V.dualAnnihilator.comap (FrobergFourMixed.residuePairing ρ)).baseChange L := by
  let _ : Field (L ⊗[k] E) := (IsField.of_isDomain_of_finite L (L ⊗[k] E)).toField
  have h (V') : V'.dualAnnihilator.comap
      (FrobergFourMixed.residuePairing (Module.Dual.baseChange L ρ)) =
        residueOrthogonal (Module.Dual.baseChange L ρ) V' := by
    ext x
    simp [Submodule.mem_dualAnnihilator, mul_comm x]
  have h' : V.dualAnnihilator.comap (FrobergFourMixed.residuePairing ρ) =
      residueOrthogonal ρ V := by
    ext x
    simp [Submodule.mem_dualAnnihilator, mul_comm x]
  rw [h, h', residueOrthogonal_baseChange_of_isDomain ρ hρ V]

/-- Extending a finite point field by independent parameters preserves its
residue orthogonals. In particular it preserves the orthogonal identity for
the dehomogenized degree filtration. -/
theorem residueOrthogonal_rational_function_baseChange (σ : Type*)
    (ρ : E →ₗ[k] k) (hρ : ρ ≠ 0) (V : Submodule k E) :
    let L := FractionRing (MvPolynomial σ k)
    letI : Field (L ⊗[k] E) := (rational_function_tensor_isField k E σ).toField
    residueOrthogonal (Module.Dual.baseChange L ρ) (V.baseChange L) =
      (residueOrthogonal ρ V).baseChange L := by
  let L := FractionRing (MvPolynomial σ k)
  let _ : Field (L ⊗[k] E) := (rational_function_tensor_isField k E σ).toField
  exact residueOrthogonal_baseChange_of_isDomain ρ hρ V

omit [FiniteDimensional k E] in
/-- An inclusion of products between filtration pieces survives extension of scalars. -/
theorem baseChange_mul_mem {L : Type*} [Field L] [Algebra k L]
    (P Q R : Submodule k E) (hmul : ∀ x ∈ P, ∀ y ∈ Q, x * y ∈ R)
    {x y : L ⊗[k] E} (hx : x ∈ P.baseChange L) (hy : y ∈ Q.baseChange L) :
    x * y ∈ R.baseChange L := by
  let T := L ⊗[k] E
  let W := R.baseChange L
  have hleft (a : E) (ha : a ∈ P) :
      Q.baseChange L ≤ W.comap (LinearMap.mul L T (1 ⊗ₜ[k] a)) := by
    rw [Submodule.baseChange_eq_span, Submodule.span_le]
    rintro _ ⟨b, hb, rfl⟩
    change ((1 : L) ⊗ₜ[k] a) * ((1 : L) ⊗ₜ[k] b) ∈ R.baseChange L
    simpa only [Algebra.TensorProduct.tmul_mul_tmul, one_mul] using
      Submodule.tmul_mem_baseChange_of_mem (1 : L) (hmul a ha b hb)
  have hright : P.baseChange L ≤ W.comap (LinearMap.mul L T y) := by
    rw [Submodule.baseChange_eq_span, Submodule.span_le]
    rintro _ ⟨a, ha, rfl⟩
    change y * ((1 : L) ⊗ₜ[k] a) ∈ W
    rw [mul_comm]
    exact hleft a ha hy
  simpa only [mul_comm x y] using
    (show y * x ∈ W from hright hx)

omit [FiniteDimensional k E] in
/-- Scalar extension of a generating filtration piece still generates the point algebra. -/
theorem adjoin_baseChange_eq_top {L : Type*} [Field L] [Algebra k L]
    (G : Submodule k E) (hG : Algebra.adjoin k (G : Set E) = ⊤) :
    Algebra.adjoin L (G.baseChange L : Set (L ⊗[k] E)) = ⊤ := by
  let T := L ⊗[k] E
  let B := Algebra.adjoin L (G.baseChange L : Set T)
  let incl : E →ₐ[k] T := Algebra.TensorProduct.includeRight
  have hsub : Algebra.adjoin k (G : Set E) ≤ (B.restrictScalars k).comap incl := by
    apply Algebra.adjoin_le
    intro a ha
    change ((1 : L) ⊗ₜ[k] a) ∈ B
    exact Algebra.subset_adjoin (Submodule.tmul_mem_baseChange_of_mem (1 : L) ha)
  have hinc (a : E) : ((1 : L) ⊗ₜ[k] a) ∈ B := hsub (hG ▸ Algebra.mem_top)
  suffices all : ∀ w : T, w ∈ B from top_unique fun w _ => all w
  intro w
  induction w using TensorProduct.inductionOn with
  | tmul a b =>
    have h := B.toSubmodule.smul_mem a (hinc b)
    change ((a * (1 : L)) ⊗ₜ[k] b) ∈ B at h
    simpa only [mul_one] using h
  | add x y hx hy => exact B.add_mem hx hy

end FrobergFour.Mixed

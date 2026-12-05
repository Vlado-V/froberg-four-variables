module

public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.Dimension.Constructions

/-! Duals and block diagonal linear maps for a finite dependent product.
The identification of the dual adapts the earlier equal-degree Fröberg proof. -/

@[expose] public section

noncomputable section

open scoped BigOperators

namespace FrobergFourMixed.Early

variable {ι K : Type*} [Fintype ι] [Field K]
  {V W : ι → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)]
  [∀ i, AddCommGroup (W i)] [∀ i, Module K (W i)]

/-- A functional on a finite product is a tuple of component functionals,
obtained by inserting one argument into one factor. -/
def dualPiEquiv [DecidableEq ι] :
    Module.Dual K ((i : ι) → V i) ≃ₗ[K] ((i : ι) → Module.Dual K (V i)) where
  toFun φ i := φ.comp (LinearMap.single K V i)
  invFun ψ := ∑ i, (ψ i).comp (LinearMap.proj i)
  left_inv φ := by
    apply LinearMap.pi_ext
    intro i v
    simp only [LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.single_apply,
      LinearMap.proj_apply]
    rw [← map_sum, Finset.univ_sum_single]
  right_inv ψ := by
    funext i
    ext v
    simp only [LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.single_apply,
      LinearMap.proj_apply]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      simp [hji]
    · simp
  map_add' φ ψ := by
    funext i
    ext v
    rfl
  map_smul' a φ := by
    funext i
    ext v
    rfl

@[simp] theorem dualPiEquiv_apply [DecidableEq ι]
    (φ : Module.Dual K ((i : ι) → V i)) (i : ι) (v : V i) :
    dualPiEquiv φ i v = φ (Pi.single i v) := rfl

@[simp] theorem dualPiEquiv_symm_apply [DecidableEq ι]
    (ψ : (i : ι) → Module.Dual K (V i)) (v : (i : ι) → V i) :
    dualPiEquiv.symm ψ v = ∑ i, ψ i (v i) := by
  simp [dualPiEquiv]

/-- A tuple in a product submodule is a tuple of elements in each factor. -/
def piSubmoduleEquiv (P : (i : ι) → Submodule K (V i)) :
    (Submodule.pi Set.univ P) ≃ₗ[K] ((i : ι) → P i) where
  toFun v i := ⟨v.val i, v.property i trivial⟩
  invFun v := ⟨fun i => (v i).val, fun i _ => (v i).property⟩
  left_inv v := by rfl
  right_inv v := by rfl
  map_add' v w := by rfl
  map_smul' a v := by rfl

omit [Fintype ι] in
theorem range_piMap_eq_pi_ranges (f : (i : ι) → V i →ₗ[K] W i) :
    (LinearMap.piMap f).range = Submodule.pi Set.univ (fun i => (f i).range) := by
  ext y
  constructor
  · rintro ⟨x, rfl⟩ i _
    exact ⟨x i, rfl⟩
  · intro hy
    have hh : ∀ i, ∃ x : V i, f i x = y i := fun i => hy i trivial
    choose x hx using hh
    exact ⟨x, funext hx⟩

/-- The rank of a dependent block diagonal family is the sum of its component ranks. -/
theorem finrank_range_piMap [∀ i, Module.Finite K (W i)]
    (f : (i : ι) → V i →ₗ[K] W i) :
    Module.finrank K (LinearMap.piMap f).range = ∑ i, Module.finrank K (f i).range := by
  rw [range_piMap_eq_pi_ranges, (piSubmoduleEquiv (fun i => (f i).range)).finrank_eq,
    Module.finrank_pi_fintype]

theorem finrank_range_pi_proj [∀ i, Module.Finite K (W i)]
    (f : (i : ι) → V i →ₗ[K] W i) :
    Module.finrank K (LinearMap.pi (fun i => (f i).comp (LinearMap.proj i))).range =
      ∑ i, Module.finrank K (f i).range :=
  finrank_range_piMap f

end FrobergFourMixed.Early

module

public import Mathlib.Algebra.Algebra.Bilinear
public import Mathlib.Data.Nat.Find
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! The filtered algebra argument in the residue-pairing lemma. The hypothesis on
complementary levels expresses nondegeneracy of the top pairing on the associated graded. -/

@[expose] public section

namespace FrobergFourMixed

variable {K A : Type*} [Field K] [CommRing A] [Algebra K A]

/-- The bilinear pairing induced by multiplication and a residue functional. -/
def residuePairing (η : Module.Dual K A) : A →ₗ[K] Module.Dual K A :=
  (LinearMap.mul K A).compr₂ η

@[simp] theorem residuePairing_apply (η : Module.Dual K A) (x y : A) :
    residuePairing η x y = η (x * y) := rfl

/-- A codimension-one subspace is the kernel of a nonzero scalar functional. -/
theorem exists_residueFunctional (P : Submodule K A)
    (hcodim : Module.finrank K (A ⧸ P) = 1) :
    ∃ η : Module.Dual K A, η ≠ 0 ∧ η.ker = P := by
  obtain ⟨e⟩ := Module.nonempty_linearEquiv_of_finrank_eq_one hcodim
  let η := e.symm.toLinearMap.comp P.mkQ
  have hsurj : Function.Surjective η := e.symm.surjective.comp P.mkQ_surjective
  refine ⟨η, ?_, ?_⟩
  · intro h
    obtain ⟨x, hx⟩ := hsurj 1
    rw [h, LinearMap.zero_apply] at hx
    exact zero_ne_one hx
  · have he : e.symm.toLinearMap.ker = ⊥ := LinearMap.ker_eq_bot.mpr e.symm.injective
    simp [η, LinearMap.ker_comp, he, Submodule.comap_bot]

private theorem ker_eq_of_codim_one [FiniteDimensional K A]
    (P : Submodule K A) (η : Module.Dual K A) (hne : η ≠ 0)
    (hcodim : Module.finrank K (A ⧸ P) = 1) (hvanish : P ≤ LinearMap.ker η) :
    LinearMap.ker η = P := by
  have hnonzero : ∃ x, η x ≠ 0 := by
    by_contra! hall
    exact hne (LinearMap.ext fun x => hall x)
  obtain ⟨x, hx⟩ := hnonzero
  have hsurj : Function.Surjective η := by
    intro c
    refine ⟨(c / η x) • x, ?_⟩
    simp [div_mul_cancel₀ c hx]
  have hker := LinearMap.finrank_range_add_finrank_ker η
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self] at hker
  have hP := P.finrank_quotient_add_finrank
  rw [hcodim] at hP
  exact (Submodule.eq_of_le_of_finrank_eq hvanish (Nat.add_left_cancel (hP.trans hker.symm))).symm

private theorem exists_first_filtration_level (F : ℤ → Submodule K A) (s : ℕ)
    (hneg : F (-1) = ⊥) (htop : F s = ⊤) {x : A} (hx : x ≠ 0) :
    ∃ i : ℕ, i ≤ s ∧ x ∈ F i ∧ x ∉ F ((i : ℤ) - 1) := by
  classical
  have hs : x ∈ F s := by simp [htop]
  have hex : ∃ i : ℕ, x ∈ F i := ⟨s, hs⟩
  refine ⟨Nat.find hex, Nat.find_min' hex hs, Nat.find_spec hex, ?_⟩
  generalize hfind : Nat.find hex = i
  cases i with
  | zero => simpa [hneg] using hx
  | succ i =>
    have hlt : i < Nat.find hex := by omega
    simpa using Nat.find_min hex hlt

/-- In a finite multiplicative filtration with one-dimensional top associated graded piece,
a nonzero top residue functional gives a perfect pairing. The orthogonal complement of
filtration level `v` is precisely filtration level `s - 1 - v`. -/
theorem residuePairing_perfect [FiniteDimensional K A]
    (F : ℤ → Submodule K A) (s : ℕ) (hmono : Monotone F)
    (hneg : F (-1) = ⊥) (htop : F s = ⊤)
    (hmul : ∀ ⦃i j : ℤ⦄ ⦃x y : A⦄, x ∈ F i → y ∈ F j → x * y ∈ F (i + j))
    (hcodim : Module.finrank K (A ⧸ F ((s : ℤ) - 1)) = 1)
    (hgraded : ∀ (i : ℕ), i ≤ s → ∀ (x : A), x ∈ F i → x ∉ F ((i : ℤ) - 1) →
      ∃ y ∈ F ((s : ℤ) - i), x * y ∉ F ((s : ℤ) - 1))
    (η : Module.Dual K A) (hne : η ≠ 0) (hvanish : F ((s : ℤ) - 1) ≤ LinearMap.ker η) :
    Function.Bijective (residuePairing η) ∧
      ∀ v : ℤ, (F v).dualAnnihilator.comap (residuePairing η) = F ((s : ℤ) - 1 - v) := by
  have hker := ker_eq_of_codim_one _ η hne hcodim hvanish
  have hnondeg : ∀ {x : A}, x ≠ 0 →
      ∃ i : ℕ, x ∈ F i ∧ ∃ y ∈ F ((s : ℤ) - i), residuePairing η x y ≠ 0 := by
    intro x hx
    obtain ⟨i, his, hxi, hprev⟩ := exists_first_filtration_level F s hneg htop hx
    obtain ⟨y, hy, hxy⟩ := hgraded i his x hxi hprev
    refine ⟨i, hxi, y, hy, fun hz => hxy ?_⟩
    rw [← hker]
    exact hz
  have hinj : Function.Injective (residuePairing η) := by
    apply LinearMap.ker_eq_bot.mp
    apply le_antisymm _ bot_le
    intro x hx
    by_contra hx'
    obtain ⟨i, _, y, _, hy⟩ := hnondeg (by simpa using hx')
    exact hy (LinearMap.congr_fun (LinearMap.mem_ker.mp hx) y)
  refine ⟨⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (Subspace.dual_finrank_eq.symm : Module.finrank K A = Module.finrank K (Module.Dual K A))).mp hinj⟩,
    ?_⟩
  intro v
  ext x
  change residuePairing η x ∈ (F v).dualAnnihilator ↔ x ∈ F ((s : ℤ) - 1 - v)
  rw [Submodule.mem_dualAnnihilator]
  constructor
  · intro hx
    by_contra hx'
    have hx0 : x ≠ 0 := fun h => hx' (h ▸ Submodule.zero_mem _)
    obtain ⟨i, hi, y, hy, hxy⟩ := hnondeg hx0
    have hle : (s : ℤ) - i ≤ v := by
      by_contra! hgt
      exact hx' (hmono (by omega : (i : ℤ) ≤ (s : ℤ) - 1 - v) hi)
    exact hxy (hx y (hmono hle hy))
  · intro hx y hy
    have hxy := hmul hx hy
    rw [show (s : ℤ) - 1 - v + v = (s : ℤ) - 1 by omega] at hxy
    exact hvanish hxy

/-- Every functional is represented by multiplication with a unique residue multiplier. -/
theorem existsUnique_residue_multiplier (η φ : Module.Dual K A)
    (hη : Function.Bijective (residuePairing η)) :
    ∃! μ : A, ∀ z : A, φ z = η (μ * z) := by
  obtain ⟨μ, hμ⟩ := hη.2 φ
  refine ⟨μ, fun z => (LinearMap.congr_fun hμ z).symm, ?_⟩
  intro ν hν
  apply hη.1
  rw [hμ]
  exact LinearMap.ext fun z => (hν z).symm

/-- Contraction by the functional represented by `μ`, restricted to the two indicated
subspaces. -/
def residueContraction (η : Module.Dual K A) (μ : A) (P Q : Submodule K A) :
    P →ₗ[K] Module.Dual K Q :=
  Q.dualRestrict.comp ((residuePairing η).comp ((LinearMap.mul K A μ).comp P.subtype))

@[simp] theorem residueContraction_apply (η : Module.Dual K A) (μ : A)
    (P Q : Submodule K A) (x : P) (y : Q) :
    residueContraction η μ P Q x y = η (μ * (x : A) * (y : A)) := rfl

/-- A contraction kernel consists of the elements whose residue-multiplied values lie in
the orthogonal complement of the second subspace. -/
theorem residueContraction_ker (η : Module.Dual K A) (μ : A) (P Q W : Submodule K A)
    (horth : Q.dualAnnihilator.comap (residuePairing η) = W) :
    LinearMap.ker (residueContraction η μ P Q) =
      W.comap ((LinearMap.mul K A μ).comp P.subtype) := by
  rw [← horth]
  rfl

/-- A unit multiplier has full contraction rank when the second subspace is the whole algebra. -/
theorem residueContraction_injective_of_isUnit (η : Module.Dual K A)
    (hη : Function.Injective (residuePairing η)) (μ : A) (hμ : IsUnit μ)
    (P : Submodule K A) : Function.Injective (residueContraction η μ P ⊤) := by
  intro x y hxy
  apply Subtype.ext
  apply hμ.mul_left_cancel
  apply hη
  ext z
  exact LinearMap.congr_fun hxy ⟨z, Submodule.mem_top⟩

end FrobergFourMixed

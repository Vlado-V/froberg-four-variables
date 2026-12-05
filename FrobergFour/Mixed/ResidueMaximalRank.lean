module

public import Mathlib.Algebra.Algebra.Subalgebra.Lattice
public import Mathlib.Algebra.Algebra.Bilinear
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import FrobergFour.Mixed.DeformationLinear

/-! # Maximal rank over a finite point field

For the multiplication map arising from a point scheme, the directional
pairing puts a nonzero scalar multiple of the kernel in the residue
orthogonals. Stability under the degree-one coordinates then forces the
kernel to be linear over the point field.
-/

@[expose] public section

namespace FrobergFour.Mixed

variable {K E ι : Type*} [Field K] [Field E] [Algebra K E]
  [FiniteDimensional K E] [Finite ι]

/-- The multiplication pairing of a nonzero functional identifies a finite
point field with its dual. -/
noncomputable def residueDualEquiv (ρ : E →ₗ[K] K) (hρ : ρ ≠ 0) :
    E ≃ₗ[K] Module.Dual K E := by
  let T : E →ₗ[K] Module.Dual K E := (LinearMap.mul K E).compr₂ ρ
  have hT (b z : E) : T b z = ρ (b * z) := rfl
  have hinj : Function.Injective T := by
    apply (injective_iff_map_eq_zero T).mpr
    intro β hβ
    by_contra hβne
    apply hρ
    ext z
    have hz := DFunLike.congr_fun hβ (β⁻¹ * z)
    simpa [hT, ← mul_assoc, hβne] using hz
  have hsurj :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := T) (by rw [Subspace.dual_finrank_eq])).mp hinj
  exact LinearEquiv.ofBijective T ⟨hinj, hsurj⟩

@[simp]
theorem residueDualEquiv_apply (ρ : E →ₗ[K] K) (hρ : ρ ≠ 0) (β z : E) :
    residueDualEquiv ρ hρ β z = ρ (β * z) := rfl

/-- Every nonzero functional on a finite extension is multiplication by a
nonzero scalar followed by any fixed nonzero residue functional. -/
theorem exists_residue_multiplier (ρ ell : E →ₗ[K] K) (hρ : ρ ≠ 0) (hell : ell ≠ 0) :
    ∃ β : E, β ≠ 0 ∧ ∀ z, ell z = ρ (β * z) := by
  obtain ⟨β, hβ⟩ := (residueDualEquiv ρ hρ).surjective ell
  refine ⟨β, ?_, fun z => ?_⟩
  · rintro rfl
    exact hell (by simpa using hβ.symm)
  · simpa using DFunLike.congr_fun hβ.symm z

/-- The orthogonal to a space under the pairing `(x, y) ↦ ρ (x * y)`. -/
def residueOrthogonal (ρ : E →ₗ[K] K) (V : Submodule K E) : Submodule K E where
  carrier := {x | ∀ y ∈ V, ρ (y * x) = 0}
  zero_mem' := by simp
  add_mem' := by
    intro x z hx hz y hy
    rw [mul_add, map_add, hx y hy, hz y hy, add_zero]
  smul_mem' := by
    intro a x hx y hy
    rw [mul_smul_comm, map_smul, hx y hy, smul_zero]

omit [FiniteDimensional K E] in
@[simp]
theorem mem_residueOrthogonal (ρ : E →ₗ[K] K) (V : Submodule K E) (x : E) :
    x ∈ residueOrthogonal ρ V ↔ ∀ y ∈ V, ρ (y * x) = 0 := Iff.rfl

theorem finrank_add_finrank_residueOrthogonal (ρ : E →ₗ[K] K) (hρ : ρ ≠ 0)
    (V : Submodule K E) :
    Module.finrank K V + Module.finrank K (residueOrthogonal ρ V) = Module.finrank K E := by
  have hW : residueOrthogonal ρ V = V.dualAnnihilator.map (residueDualEquiv ρ hρ).symm.toLinearMap := by
    ext x
    rw [Submodule.mem_map_equiv, LinearEquiv.symm_symm, V.mem_dualAnnihilator]
    simp [mul_comm]
  rw [hW, LinearEquiv.finrank_map_eq]
  exact Subspace.finrank_add_finrank_dualAnnihilator_eq V

/-- If a scalar multiple of the restricted kernel lands in a subspace with
proper coordinate projections, stability under algebra generators rules out
a nonzero kernel. -/
theorem restricted_kernel_eq_zero_of_residue
    (F : (ι → E) →ₗ[E] E) (U W : Submodule K (ι → E))
    (G : Set E) (hG : Algebra.adjoin K G = ⊤)
    (hWU : W ≤ U) (hGW : ∀ a ∈ G, ∀ w ∈ W, a • w ∈ U)
    (hW : ∀ i : ι, W.map (LinearMap.proj i : (ι → E) →ₗ[K] E) ≠ ⊤)
    {β : E} (hβ : β ≠ 0)
    (hβW : ∀ x ∈ U, F x = 0 → β • x ∈ W)
    {x : ι → E} (hxU : x ∈ U) (hxF : F x = 0) : x = 0 := by
  let N := U ⊓ (F.restrictScalars K).ker
  have hN (w : ι → E) : w ∈ N ↔ w ∈ U ∧ F w = 0 := by
    simp [N, LinearMap.mem_ker]
  let e := (LinearEquiv.smulOfNeZero E (ι → E) β hβ).restrictScalars K
  have he (w : ι → E) : e w = β • w := rfl
  have hβN : N.map e.toLinearMap ≤ N := by
    rintro _ ⟨w, hw, rfl⟩
    obtain ⟨hwU, hwF⟩ := (hN w).1 hw
    rw [LinearEquiv.coe_coe, he, hN]
    exact ⟨hWU (hβW w hwU hwF), by simp [hwF]⟩
  have hβN_eq : N.map e.toLinearMap = N :=
    Submodule.eq_of_le_of_finrank_eq hβN (LinearEquiv.finrank_map_eq e N)
  have hNW : N ≤ W := by
    intro v hv
    rw [← hβN_eq] at hv
    obtain ⟨w, hw, rfl⟩ := hv
    obtain ⟨hwU, hwF⟩ := (hN w).1 hw
    exact hβW w hwU hwF
  have hstab (a : E) : ∀ w ∈ N, a • w ∈ N := by
    have ha : a ∈ Algebra.adjoin K G := by rw [hG]; trivial
    induction ha using Algebra.adjoin_induction with
    | mem a ha =>
        intro w hw
        rw [hN]
        exact ⟨hGW a ha w (hNW hw), by simp [((hN w).1 hw).2]⟩
    | algebraMap r =>
        intro w hw
        simpa only [IsScalarTower.algebraMap_smul] using N.smul_mem r hw
    | add a b _ _ ha hb =>
        intro w hw
        rw [add_smul]
        exact N.add_mem (ha w hw) (hb w hw)
    | mul a b _ _ ha hb =>
        intro w hw
        rw [mul_smul]
        exact ha _ (hb w hw)
  by_contra hne
  classical
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by
    by_contra hn
    push Not at hn
    exact hne (funext hn)
  apply hW i
  apply eq_top_iff.mpr
  intro y _
  have hxN := (hN x).2 ⟨hxU, hxF⟩
  refine ⟨(y / x i) • x, hNW (hstab (y / x i) x hxN), ?_⟩
  simp [div_mul_cancel₀ _ hi]

/-- A family has maximal rank when each nonzero cokernel functional supplies
a nonzero multiplier satisfying the residue-kernel hypothesis. -/
theorem injective_or_surjective_of_residue
    (F : (ι → E) →ₗ[E] E) (U W : Submodule K (ι → E))
    (G : Set E) (hG : Algebra.adjoin K G = ⊤)
    (hWU : W ≤ U) (hGW : ∀ a ∈ G, ∀ w ∈ W, a • w ∈ U)
    (hW : ∀ i : ι, W.map (LinearMap.proj i : (ι → E) →ₗ[K] E) ≠ ⊤)
    (hresidue : ∀ ell : E →ₗ[K] K, ell ≠ 0 → (∀ x ∈ U, ell (F x) = 0) →
      ∃ β : E, β ≠ 0 ∧ ∀ x ∈ U, F x = 0 → β • x ∈ W) :
    Function.Injective ((F.restrictScalars K).comp U.subtype) ∨
    Function.Surjective ((F.restrictScalars K).comp U.subtype) := by
  let T := (F.restrictScalars K).comp U.subtype
  by_cases hT : Function.Surjective T
  · exact Or.inr hT
  left
  have hproper : LinearMap.range T < ⊤ := lt_top_iff_ne_top.mpr
    (fun h => hT (LinearMap.range_eq_top.mp h))
  obtain ⟨ell, hell, hzero⟩ := (LinearMap.range T).exists_dual_map_eq_bot_of_lt_top hproper inferInstance
  have hellF (x : ι → E) (hx : x ∈ U) : ell (F x) = 0 := by
    have hxT : F x ∈ LinearMap.range T := ⟨⟨x, hx⟩, rfl⟩
    have hmem := Submodule.mem_map_of_mem (f := ell) hxT
    simpa [hzero] using hmem
  obtain ⟨β, hβ, hβW⟩ := hresidue ell hell hellF
  intro x y hxy
  apply Subtype.ext
  apply sub_eq_zero.mp
  exact restricted_kernel_eq_zero_of_residue F U W G hG hWU hGW hW hβ hβW
    (U.sub_mem x.property y.property) (by
      simpa [T, map_sub] using sub_eq_zero.mpr hxy)

/-- For a point-field multiplication map with product domain, the directional
pairing proves maximal rank whenever the coordinate residue orthogonals and
their products with the algebra generators land in the domain. -/
theorem injective_or_surjective_of_directional_residue
    (F : (ι → E) →ₗ[E] E) (X V : ι → Submodule K E)
    (ρ : E →ₗ[K] K) (hρ : ρ ≠ 0) (hV : ∀ i, 1 ∈ V i)
    (G : Set E) (hG : Algebra.adjoin K G = ⊤)
    (hWX : ∀ i, residueOrthogonal ρ (V i) ≤ X i)
    (hGW : ∀ a ∈ G, ∀ i, ∀ w ∈ residueOrthogonal ρ (V i), a * w ∈ X i)
    (hpair : ∀ ell : E →ₗ[K] K,
      (∀ x ∈ Submodule.pi Set.univ X, ell (F x) = 0) →
      ∀ x ∈ Submodule.pi Set.univ X, F x = 0 → ∀ i e, e ∈ V i → ell (e * x i) = 0) :
    Function.Injective ((F.restrictScalars K).comp (Submodule.pi Set.univ X).subtype) ∨
    Function.Surjective ((F.restrictScalars K).comp (Submodule.pi Set.univ X).subtype) := by
  let W := Submodule.pi Set.univ fun i => residueOrthogonal ρ (V i)
  have hmem {w : ι → E} (hw : w ∈ W) (i : ι) : w i ∈ residueOrthogonal ρ (V i) :=
    Submodule.mem_pi.mp hw i (Set.mem_univ _)
  apply injective_or_surjective_of_residue F (Submodule.pi Set.univ X) W G hG
  · intro x hx
    exact Submodule.mem_pi.mpr fun i _ => hWX i (hmem hx i)
  · intro a ha w hw
    exact Submodule.mem_pi.mpr fun i _ => hGW a ha i (w i) (hmem hw i)
  · intro i htop
    apply hρ
    ext z
    have hz : z ∈ W.map (LinearMap.proj i : (ι → E) →ₗ[K] E) := by rw [htop]; trivial
    obtain ⟨w, hw, rfl⟩ := hz
    simpa using (mem_residueOrthogonal ρ (V i) (w i)).mp (hmem hw i) 1 (hV i)
  · intro ell hell hellF
    obtain ⟨β, hβ, hβell⟩ := exists_residue_multiplier ρ ell hρ hell
    refine ⟨β, hβ, fun x hx hxF => Submodule.mem_pi.mpr fun i _ => ?_⟩
    apply (mem_residueOrthogonal ρ (V i) _).mpr
    intro e he
    simpa [hβell, Pi.smul_apply, mul_left_comm] using hpair ell hellF x hx hxF i e he

section Generic

open Matrix MvPolynomial

variable {k σ m n : Type*} [Field k] [Fintype n] [Fintype σ]
  [Algebra (MvPolynomial σ k) K] [IsFractionRing (MvPolynomial σ k) K]

/-- The point-field maximal rank argument for a generic affine matrix of
multiplication maps. The matrix directions come from independent scalar
parameters, grouped by the coordinate of the multiplier that they vary. -/
theorem injective_or_surjective_of_generic_residue_matrix
    (F : (ι → E) →ₗ[E] E) (X V : ι → Submodule K E)
    (ρ : E →ₗ[K] K) (hρ : ρ ≠ 0) (hV : ∀ i, 1 ∈ V i)
    (G : Set E) (hG : Algebra.adjoin K G = ⊤)
    (hWX : ∀ i, residueOrthogonal ρ (V i) ≤ X i)
    (hGW : ∀ a ∈ G, ∀ i, ∀ w ∈ residueOrthogonal ρ (V i), a * w ∈ X i)
    (domain : (n → K) ≃ₗ[K] Submodule.pi Set.univ X)
    (target : (m → K) ≃ₗ[K] E)
    (A₀ : Matrix m n k) (A : σ → Matrix m n k)
    (index : σ → ι) (coefficient : σ → E)
    (hMatrix : ∀ z : n → K,
      target ((affineMatrix A₀ A).map (algebraMap (MvPolynomial σ k) K) *ᵥ z) =
        F (domain z : ι → E))
    (hDirection : ∀ p z,
      target ((((A p).map C).map (algebraMap (MvPolynomial σ k) K)) *ᵥ z) =
        coefficient p * (domain z : ι → E) (index p))
    (hSpanning : ∀ i, V i ≤ Submodule.span K (coefficient '' {p | index p = i})) :
    Function.Injective ((F.restrictScalars K).comp (Submodule.pi Set.univ X).subtype) ∨
    Function.Surjective ((F.restrictScalars K).comp (Submodule.pi Set.univ X).subtype) := by
  apply injective_or_surjective_of_directional_residue F X V ρ hρ hV G hG hWX hGW
  intro ell hellF x hx hxF i e he
  let z := domain.symm ⟨x, hx⟩
  have hz : (domain z : ι → E) = x := congrArg Subtype.val (domain.apply_symm_apply ⟨x, hx⟩)
  have hzker : (affineMatrix A₀ A).map (algebraMap (MvPolynomial σ k) K) *ᵥ z = 0 := by
    apply target.injective
    rw [hMatrix, hz, hxF, map_zero]
  have hellGeneric : ∀ y : n → K,
      (ell.comp target.toLinearMap)
        ((affineMatrix A₀ A).map (algebraMap (MvPolynomial σ k) K) *ᵥ y) = 0 := by
    intro y
    change ell (target _) = 0
    rw [hMatrix]
    exact hellF _ (domain y).property
  have hbasis (p : σ) : ell (coefficient p * x (index p)) = 0 := by
    have hp := affineMatrix_direction_pairing_eq_zero A₀ A p z
      (ell.comp target.toLinearMap) hzker hellGeneric
    change ell (target _) = 0 at hp
    rwa [hDirection, hz] at hp
  let contraction := ell.comp ((LinearMap.mul K E (x i)))
  have hspan : Submodule.span K (coefficient '' {p | index p = i}) ≤ contraction.ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨p, hp, rfl⟩
    change index p = i at hp
    change ell (x i * coefficient p) = 0
    rw [mul_comm, ← hp]
    exact hbasis p
  have hmem := hspan (hSpanning i he)
  simpa [contraction, mul_comm] using hmem

end Generic

end FrobergFour.Mixed

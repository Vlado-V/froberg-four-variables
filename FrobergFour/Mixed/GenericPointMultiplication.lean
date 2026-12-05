module

public import FrobergFour.Mixed.ResidueBaseChange
public import FrobergFour.Mixed.GenericRank
public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import Mathlib.LinearAlgebra.TensorProduct.Pi

/-! # The multiplication matrix over a generic point field -/

@[expose] public section

noncomputable section

namespace FrobergFour.Mixed

open Matrix MvPolynomial Module
open scoped TensorProduct

variable {k E ι σ : Type*} [Field k] [Field E] [Algebra k E]

abbrev ParameterField (σ k : Type*) [Field k] := FractionRing (MvPolynomial σ k)

abbrev ExtendedPointAlgebra (σ k E : Type*) [Field k] [Field E] [Algebra k E] :=
  ParameterField σ k ⊗[k] E

/-- Multiply a single component of a tuple by a fixed coefficient. -/
def pointCoordinateMul {T : Type*} [CommRing T] (i : ι) (c : T) : (ι → T) →ₗ[T] T :=
  (LinearMap.mul T T c).comp (LinearMap.proj i)

@[simp]
theorem pointCoordinateMul_apply {T : Type*} [CommRing T] (i : ι) (c : T) (x : ι → T) :
    pointCoordinateMul i c x = c * x i := rfl

/-- Each multiplier coefficient is paired with its own independent scalar parameter. -/
def genericPointMultiplication [Fintype σ] (index : σ → ι) (coefficient : σ → E) :
    (ι → ExtendedPointAlgebra σ k E) →ₗ[ExtendedPointAlgebra σ k E] ExtendedPointAlgebra σ k E :=
  ∑ p, pointCoordinateMul (index p)
    (algebraMap (MvPolynomial σ k) (ParameterField σ k) (X p) ⊗ₜ[k] coefficient p)

/-- Specialize the independent coefficient parameters to the ground field. -/
def specializedPointMultiplication [Fintype σ] (index : σ → ι) (coefficient : σ → E)
    (a : σ → k) : (ι → E) →ₗ[E] E :=
  ∑ p, pointCoordinateMul (index p) (a p • coefficient p)

section Coordinates

open scoped Classical

variable [Fintype ι] [Fintype σ] {m n : Type*} [Fintype m] [Fintype n]

private def piSubmoduleEquiv {L T : Type*} [Field L] [AddCommGroup T] [Module L T]
    (P : ι → Submodule L T) : ((i : ι) → P i) ≃ₗ[L] Submodule.pi Set.univ P where
  toFun x := ⟨fun i => x i, fun i _ => (x i).property⟩
  invFun x i := ⟨x.val i, x.property i (Set.mem_univ i)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def liftedProductBasis {L : Type*} [Field L] [Algebra k L]
    (P : ι → Submodule k E) (b : Basis n k ((i : ι) → P i)) :
    Basis n L (Submodule.pi Set.univ fun i => (P i).baseChange L) :=
  (b.baseChange L).map <|
    TensorProduct.piRight k L L (fun i => ↥(P i)) ≪≫ₗ
      LinearEquiv.piCongrRight (fun i => Submodule.toBaseChange.toLinearEquiv L (P i)) ≪≫ₗ
      piSubmoduleEquiv (fun i => (P i).baseChange L)

omit [Fintype n] in
private theorem liftedProductBasis_apply {L : Type*} [Field L] [Algebra k L]
    (P : ι → Submodule k E) (b : Basis n k ((i : ι) → P i)) (j : n) (i : ι) :
    (liftedProductBasis (L := L) P b j).val i = (1 : L) ⊗ₜ[k] (b j i).val := by
  simp [liftedProductBasis, piSubmoduleEquiv]

/-- The constant matrix measuring variation of parameter `p` over the point field. -/
def pointMultiplicationDirections (P : ι → Submodule k E)
    (source : Basis n k ((i : ι) → P i)) (target : Basis m k E)
    (index : σ → ι) (coefficient : σ → E) (p : σ) : Matrix m n k :=
  LinearMap.toMatrix source target <|
    (LinearMap.mul k E (coefficient p)).comp ((P (index p)).subtype.comp (LinearMap.proj (index p)))

omit [Fintype σ] in
private theorem direction_coordinates_cross_base_change
    (P : ι → Submodule k E) (source : Basis n k ((i : ι) → P i)) (target : Basis m k E)
    (index : σ → ι) (coefficient : σ → E) (p : σ) (z : n → ParameterField σ k) :
    let L := ParameterField σ k
    let T := ExtendedPointAlgebra σ k E
    let domain := (liftedProductBasis (L := L) P source).equivFun.symm
    let codomain := (target.baseChange L).equivFun.symm
    let A := pointMultiplicationDirections P source target index coefficient
    codomain ((((A p).map C).map (algebraMap (MvPolynomial σ k) L)) *ᵥ z) =
      ((1 : L) ⊗ₜ[k] coefficient p : T) * (domain z).val (index p) := by
  dsimp only
  let L := ParameterField σ k
  let T := ExtendedPointAlgebra σ k E
  let U := Submodule.pi Set.univ (fun i => (P i).baseChange L)
  let A := pointMultiplicationDirections P source target index coefficient
  let b := liftedProductBasis (L := L) P source
  let c := target.baseChange L
  let D : U →ₗ[L] T :=
    (LinearMap.mul L T ((1 : L) ⊗ₜ[k] coefficient p)).comp ((LinearMap.proj (index p)).comp U.subtype)
  have hD (x : U) : D x = ((1 : L) ⊗ₜ[k] coefficient p : T) * x.val (index p) := rfl
  change c.equivFun.symm ((((A p).map C).map (algebraMap (MvPolynomial σ k) L)) *ᵥ z) =
    D (b.equivFun.symm z)
  have hm : ((A p).map C).map (algebraMap (MvPolynomial σ k) L) =
      LinearMap.toMatrix b c D := by
    ext i j
    simp only [Matrix.map_apply, A, pointMultiplicationDirections]
    rw [LinearMap.toMatrix_apply, LinearMap.toMatrix_apply, hD, liftedProductBasis_apply,
      Algebra.TensorProduct.tmul_mul_tmul, one_mul]
    simp [c, Algebra.smul_def]
    rw [← MvPolynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply]
  apply c.equivFun.injective
  rw [hm, LinearEquiv.apply_symm_apply]
  have hb : (b.repr (b.equivFun.symm z) : n → L) = z := by
    rw [← Basis.equivFun_apply, LinearEquiv.apply_symm_apply]
  have h := LinearMap.toMatrix_mulVec_repr b c D (b.equivFun.symm z)
  rwa [hb, ← Basis.equivFun_apply] at h

private theorem generic_coordinates_cross_base_change
    (P : ι → Submodule k E) (source : Basis n k ((i : ι) → P i)) (target : Basis m k E)
    (index : σ → ι) (coefficient : σ → E) (z : n → ParameterField σ k) :
    let L := ParameterField σ k
    let domain := (liftedProductBasis (L := L) P source).equivFun.symm
    let codomain := (target.baseChange L).equivFun.symm
    let A := pointMultiplicationDirections P source target index coefficient
    codomain ((affineMatrix 0 A).map (algebraMap (MvPolynomial σ k) L) *ᵥ z) =
      genericPointMultiplication index coefficient (domain z).val := by
  dsimp only
  let L := ParameterField σ k
  let φ := algebraMap (MvPolynomial σ k) L
  let domain := (liftedProductBasis (L := L) P source).equivFun.symm
  let codomain := (target.baseChange L).equivFun.symm
  let A := pointMultiplicationDirections P source target index coefficient
  change codomain ((affineMatrix 0 A).map φ *ᵥ z) =
    genericPointMultiplication index coefficient (domain z).val
  have hmatrix : (affineMatrix 0 A).map φ = ∑ p, (φ (X p)) • (((A p).map C).map φ) := by
    ext i j
    simp only [affineMatrix, Matrix.map_apply, Matrix.sum_apply, Matrix.add_apply,
      Matrix.zero_apply, Matrix.smul_apply, smul_eq_mul, map_zero, zero_add, map_sum, map_mul]
  rw [hmatrix, Matrix.sum_mulVec, map_sum]
  simp only [Matrix.smul_mulVec, map_smul, genericPointMultiplication,
    LinearMap.sum_apply, pointCoordinateMul_apply]
  apply Finset.sum_congr rfl
  intro p _
  have hd := direction_coordinates_cross_base_change P source target index coefficient p z
  change codomain ((((A p).map C).map φ) *ᵥ z) = _ at hd
  rw [hd, Algebra.smul_def, ← mul_assoc]
  congr 1
  change ((φ (X p)) ⊗ₜ[k] (1 : E)) * ((1 : L) ⊗ₜ[k] coefficient p) = _
  rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]

omit [Fintype ι] in
private theorem specialized_coordinates
    (P : ι → Submodule k E) (source : Basis n k ((i : ι) → P i)) (target : Basis m k E)
    (index : σ → ι) (coefficient : σ → E) (a : σ → k) (z : n → k) :
    let domain := source.equivFun.symm ≪≫ₗ piSubmoduleEquiv P
    let codomain := target.equivFun.symm
    let A := pointMultiplicationDirections P source target index coefficient
    codomain ((affineMatrix 0 A).map (eval a) *ᵥ z) =
      specializedPointMultiplication index coefficient a (domain z).val := by
  dsimp only
  let A := pointMultiplicationDirections P source target index coefficient
  let domain := source.equivFun.symm ≪≫ₗ piSubmoduleEquiv P
  let codomain := target.equivFun.symm
  change codomain ((affineMatrix 0 A).map (eval a) *ᵥ z) =
    specializedPointMultiplication index coefficient a (domain z).val
  have hmatrix : (affineMatrix 0 A).map (eval a) = ∑ p, a p • A p := by
    ext i j
    simp only [affineMatrix, Matrix.map_apply, Matrix.sum_apply, Matrix.add_apply,
      Matrix.zero_apply, Matrix.smul_apply, smul_eq_mul, map_zero, zero_add, map_sum, map_mul,
      eval_X, eval_C]
  rw [hmatrix, Matrix.sum_mulVec, map_sum]
  simp only [Matrix.smul_mulVec, map_smul, specializedPointMultiplication,
    LinearMap.sum_apply, pointCoordinateMul_apply]
  apply Finset.sum_congr rfl
  intro p _
  let D : ((i : ι) → P i) →ₗ[k] E := (LinearMap.mul k E (coefficient p)).comp
    ((P (index p)).subtype.comp (LinearMap.proj (index p)))
  have hd : codomain (A p *ᵥ z) = D (source.equivFun.symm z) := by
    apply target.equivFun.injective
    change target.equivFun (target.equivFun.symm (A p *ᵥ z)) = _
    rw [LinearEquiv.apply_symm_apply]
    have hb : (source.repr (source.equivFun.symm z) : n → k) = z := by
      rw [← Basis.equivFun_apply, LinearEquiv.apply_symm_apply]
    have h := LinearMap.toMatrix_mulVec_repr source target D (source.equivFun.symm z)
    rwa [hb, ← Basis.equivFun_apply] at h
  rw [hd]
  change a p • (coefficient p * (source.equivFun.symm z (index p)).val) = _
  rw [smul_mul_assoc]
  rfl

omit [Fintype m] in
private theorem rank_eq_finrank_range_of_coordinates
    {L U T : Type*} [Field L] [AddCommGroup U] [Module L U] [AddCommGroup T] [Module L T]
    (M : Matrix m n L) (domain : (n → L) ≃ₗ[L] U) (codomain : (m → L) ≃ₗ[L] T)
    (f : U →ₗ[L] T) (h : ∀ z, codomain (M *ᵥ z) = f (domain z)) :
    M.rank = finrank L f.range := by
  have hrange : f.range = M.mulVecLin.range.map codomain.toLinearMap := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      refine ⟨M *ᵥ domain.symm x, ⟨domain.symm x, rfl⟩, ?_⟩
      change codomain (M *ᵥ domain.symm x) = f x
      rw [h, LinearEquiv.apply_symm_apply]
    · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
      exact ⟨domain x, (h x).symm⟩
  rw [hrange, LinearEquiv.finrank_map_eq]
  rfl

/-- A generic point-field multiplication map has maximal rank if the residue
orthogonals, and their products with algebra generators, lie in its domains. The
coefficient directions are explicitly modeled by independent indeterminates. -/
theorem genericPointMultiplication_maximalRank [FiniteDimensional k E]
    (P V : ι → Submodule k E) (G : Submodule k E)
    (ρ : E →ₗ[k] k) (hρ : ρ ≠ 0) (hV : ∀ i, 1 ∈ V i)
    (hG : Algebra.adjoin k (G : Set E) = ⊤)
    (hWP : ∀ i, residueOrthogonal ρ (V i) ≤ P i)
    (hGWP : ∀ a ∈ G, ∀ i, ∀ w ∈ residueOrthogonal ρ (V i), a * w ∈ P i)
    (source : Basis n k ((i : ι) → P i)) (target : Basis m k E)
    (index : σ → ι) (coefficient : σ → E)
    (hspan : ∀ i, V i = Submodule.span k (coefficient '' {p | index p = i})) :
    let L := ParameterField σ k
    let U := Submodule.pi Set.univ fun i => (P i).baseChange L
    let F := (genericPointMultiplication (k := k) index coefficient).restrictScalars L
    Function.Injective (F.comp U.subtype) ∨ Function.Surjective (F.comp U.subtype) := by
  dsimp only
  let L := ParameterField σ k
  let T := ExtendedPointAlgebra σ k E
  let _ : Field T := (rational_function_tensor_isField k E σ).toField
  let P' i := (P i).baseChange L
  let V' i := (V i).baseChange L
  let ρ' := Module.Dual.baseChange L ρ
  let F := genericPointMultiplication (k := k) index coefficient
  let domain := (liftedProductBasis (L := L) P source).equivFun.symm
  let codomain := (target.baseChange L).equivFun.symm
  let A := pointMultiplicationDirections P source target index coefficient
  let c p : T := (1 : L) ⊗ₜ[k] coefficient p
  have hρ' : ρ' ≠ 0 := by
    intro h
    apply hρ
    ext e
    have he := DFunLike.congr_fun h ((1 : L) ⊗ₜ[k] e)
    change ρ' ((1 : L) ⊗ₜ[k] e) = 0 at he
    exact (map_eq_zero_iff _ (RingHom.injective (algebraMap k L))).mp
      (by simpa [ρ', Algebra.smul_def] using he)
  apply injective_or_surjective_of_generic_residue_matrix F P' V' ρ' hρ'
    (G := G.baseChange L) (hG := adjoin_baseChange_eq_top G hG) (domain := domain)
    (target := codomain) (A₀ := 0) (A := A) (index := index) (coefficient := c)
  · intro i
    change ((1 : L) ⊗ₜ[k] (1 : E)) ∈ V' i
    exact Submodule.tmul_mem_baseChange_of_mem (1 : L) (hV i)
  · intro i
    rw [residueOrthogonal_rational_function_baseChange σ ρ hρ (V i)]
    exact Submodule.baseChange_mono L (hWP i)
  · intro a ha i w hw
    rw [residueOrthogonal_rational_function_baseChange σ ρ hρ (V i)] at hw
    exact baseChange_mul_mem G (residueOrthogonal ρ (V i)) (P i) (fun x hx y hy => hGWP x hx i y hy) ha hw
  · exact generic_coordinates_cross_base_change P source target index coefficient
  · exact direction_coordinates_cross_base_change P source target index coefficient
  · intro i
    change (V i).baseChange L ≤ Submodule.span L (c '' {p | index p = i})
    rw [hspan i, Submodule.baseChange_span, Set.image_image]
    exact le_rfl

end Coordinates

/-- At or beyond the socle index, residue orthogonality forces maximal rank
for multiplication by the independently generic forms. The formula here is
the dimension of the cokernel on the point field, before the comparison with
the polynomial quotient. -/
theorem finrank_cokernel_genericPointMultiplication_of_filtration
    [Fintype ι] [Fintype σ] [FiniteDimensional k E]
    (G : ℤ → Submodule k E) (hmono : Monotone G) (hone : 1 ∈ G 0)
    (hmul : ∀ v w : ℤ, ∀ x ∈ G v, ∀ y ∈ G w, x * y ∈ G (v + w))
    (hgen : Algebra.adjoin k (G 1 : Set E) = ⊤)
    (ρ : E →ₗ[k] k) (hρ : ρ ≠ 0) (s t : ℤ) (hst : s ≤ t)
    (horth : ∀ v : ℕ, residueOrthogonal ρ (G v) = G (s - 1 - v))
    (d : ι → ℕ) (index : σ → ι) (coefficient : σ → E)
    (hspan : ∀ i, G (d i) = Submodule.span k (coefficient '' {p | index p = i})) :
    let L := ParameterField σ k
    let T := ExtendedPointAlgebra σ k E
    let U := Submodule.pi Set.univ fun i => (G (t - d i)).baseChange L
    let F := (genericPointMultiplication (k := k) index coefficient).restrictScalars L
    finrank L (T ⧸ (F.comp U.subtype).range) =
      finrank k E - ∑ i, finrank k (G (t - d i)) := by
  dsimp only
  let L := ParameterField σ k
  let T := ExtendedPointAlgebra σ k E
  let P (i : ι) := G (t - d i)
  let V (i : ι) := G (d i)
  let U : Submodule L (ι → T) := Submodule.pi Set.univ fun i => (P i).baseChange L
  let f : U →ₗ[L] T :=
    ((genericPointMultiplication (k := k) index coefficient).restrictScalars L).comp U.subtype
  change finrank L (T ⧸ f.range) = finrank k E - ∑ i, finrank k (P i)
  have hPV : ∀ i, residueOrthogonal ρ (V i) ≤ P i := by
    intro i
    change residueOrthogonal ρ (G (d i)) ≤ G (t - d i)
    rw [horth]
    exact hmono (by omega)
  have hGPV : ∀ a ∈ G 1, ∀ i, ∀ w ∈ residueOrthogonal ρ (V i), a * w ∈ P i := by
    intro a ha i w hw
    change w ∈ residueOrthogonal ρ (G (d i)) at hw
    rw [horth] at hw
    exact hmono (by omega) (hmul _ _ a ha w hw)
  have hV (i : ι) : 1 ∈ V i := hmono (by exact_mod_cast Nat.zero_le (d i)) hone
  have hmax : Function.Injective f ∨ Function.Surjective f :=
    genericPointMultiplication_maximalRank P V (G 1) ρ hρ hV hgen hPV hGPV
      (finBasis k _) (finBasis k E) index coefficient hspan
  have hfinrank (Q : Submodule k E) : finrank L (Q.baseChange L) = finrank k Q :=
    (Submodule.toBaseChange.toLinearEquiv L Q).finrank_eq.symm.trans
      (Module.finrank_baseChange (R := L))
  have hU : finrank L U = ∑ i, finrank k (P i) := by
    let _ : ∀ i : ι, Module.Free L ↥((P i).baseChange L) :=
      fun i => Module.Free.of_basis (Basis.ofVectorSpace L ↥((P i).baseChange L))
    let _ : ∀ i : ι, Module.Finite L ↥((P i).baseChange L) := fun _ => inferInstance
    rw [← (piSubmoduleEquiv (fun i => (P i).baseChange L)).finrank_eq,
      Module.finrank_pi_fintype]
    exact Finset.sum_congr rfl fun i _ => hfinrank (P i)
  have hT : finrank L T = finrank k E := Module.finrank_baseChange
  have hcoker := f.range.finrank_quotient_add_finrank
  rw [← hT, ← hU]
  rcases hmax with hinj | hsurj
  · rw [LinearMap.finrank_range_of_inj hinj] at hcoker
    omega
  · have hrange := LinearMap.range_eq_top.mpr hsurj
    have hrank := LinearMap.finrank_le_finrank_of_surjective hsurj
    have hdim : finrank L f.range = finrank L T := by rw [hrange, finrank_top]
    rw [hdim] at hcoker
    omega

section Specialization

open scoped Classical

/-- A finite point chart admits an actual tuple of prescribed degree-space
coefficients attaining the generic quotient dimension. The coefficients can
be lifted back to homogeneous forms before specialization of the first forms. -/
theorem exists_finrank_cokernel_specializedPointMultiplication_of_filtration
    [Infinite k] [Fintype ι] [Fintype σ] [FiniteDimensional k E]
    (G : ℤ → Submodule k E) (hmono : Monotone G) (hone : 1 ∈ G 0)
    (hmul : ∀ v w : ℤ, ∀ x ∈ G v, ∀ y ∈ G w, x * y ∈ G (v + w))
    (hgen : Algebra.adjoin k (G 1 : Set E) = ⊤)
    (ρ : E →ₗ[k] k) (hρ : ρ ≠ 0) (s t : ℤ) (hst : s ≤ t)
    (horth : ∀ v : ℕ, residueOrthogonal ρ (G v) = G (s - 1 - v))
    (d : ι → ℕ) (index : σ → ι) (coefficient : σ → E)
    (hspan : ∀ i, G (d i) = Submodule.span k (coefficient '' {p | index p = i})) :
    ∃ a : σ → k,
      let U := Submodule.pi Set.univ fun i => G (t - d i)
      let F := (specializedPointMultiplication index coefficient a).restrictScalars k
      finrank k (E ⧸ (F.comp U.subtype).range) =
        finrank k E - ∑ i, finrank k (G (t - d i)) := by
  let L := ParameterField σ k
  let T := ExtendedPointAlgebra σ k E
  let P (i : ι) := G (t - d i)
  let src := finBasis k ((i : ι) → P i)
  let tgt := finBasis k E
  let A := pointMultiplicationDirections P src tgt index coefficient
  let M := affineMatrix 0 A
  obtain ⟨D, hD, hrank⟩ := FrobergFourMixed.matrix_rank_principal_open (F := L) M
  have hex : ∃ a : σ → k, eval a D ≠ 0 := by
    by_contra! h
    apply hD
    apply MvPolynomial.funext
    intro a
    simpa only [map_zero] using h a
  obtain ⟨a, ha⟩ := hex
  refine ⟨a, ?_⟩
  let U : Submodule k (ι → E) := Submodule.pi Set.univ P
  let U' : Submodule L (ι → T) := Submodule.pi Set.univ fun i => (P i).baseChange L
  let f : U →ₗ[k] E := ((specializedPointMultiplication index coefficient a).restrictScalars k).comp U.subtype
  let f' : U' →ₗ[L] T := ((genericPointMultiplication (k := k) index coefficient).restrictScalars L).comp U'.subtype
  change finrank k (E ⧸ f.range) = finrank k E - ∑ i, finrank k (P i)
  have hspec := rank_eq_finrank_range_of_coordinates (M.map (eval a))
    (src.equivFun.symm ≪≫ₗ piSubmoduleEquiv P) tgt.equivFun.symm f
    (specialized_coordinates P src tgt index coefficient a)
  have hgen' := rank_eq_finrank_range_of_coordinates (M.map (algebraMap (MvPolynomial σ k) L))
    (liftedProductBasis (L := L) P src).equivFun.symm (tgt.baseChange L).equivFun.symm f'
    (generic_coordinates_cross_base_change P src tgt index coefficient)
  have hmain := hrank (RingHom.id k) a (by simpa using ha)
  rw [show eval₂ (RingHom.id k) a = eval a from rfl, hspec, hgen'] at hmain
  change finrank k f.range = finrank L f'.range at hmain
  have hc := finrank_cokernel_genericPointMultiplication_of_filtration
    G hmono hone hmul hgen ρ hρ s t hst horth d index coefficient hspan
  change finrank L (T ⧸ f'.range) = finrank k E - ∑ i, finrank k (P i) at hc
  have hd' := f'.range.finrank_quotient_add_finrank
  have hd := f.range.finrank_quotient_add_finrank
  have hT : finrank L T = finrank k E := Module.finrank_baseChange
  change finrank L (T ⧸ f'.range) + finrank L f'.range = finrank L T at hd'
  rw [hT, ← hmain] at hd'
  exact (Nat.add_right_cancel (hd.trans hd'.symm)).trans hc

end Specialization

end FrobergFour.Mixed

module

public import FrobergFour.Mixed.CurveIncidenceBounds
public import FrobergFour.Mixed.ApolarMonotonicity
public import FrobergFour.Mixed.CoefficientMatrix
public import FrobergFour.Mixed.ResidueBaseChange
public import FrobergFour.Mixed.ResiduePairing
public import Mathlib.RingTheory.TensorProduct.MvPolynomial
public import Mathlib.LinearAlgebra.TensorProduct.Basis

/-! Projective numerator and denominator coordinates in the plane-section
rank-loss argument. -/

@[expose] public section

noncomputable section

open Algebra Module Cardinal
open scoped TensorProduct
open Matrix

namespace FrobergFour.Mixed

open FrobergFourMixed

variable {k F D ι : Type*} [Field k] [Field F] [Field D]
  [Algebra k F] [Algebra k D]

/-- Coordinates in the base change of a fixed point-algebra basis. -/
def pointBasisCoordinates (b : Basis ι k D) (x : F ⊗[k] D) : ι → F :=
  (b.baseChange F).repr x

private def pointTensorInclusion (H : IntermediateField k F) :
    H ⊗[k] D →ₐ[k] F ⊗[k] D :=
  Algebra.TensorProduct.map H.val (AlgHom.id k D)

private theorem pointTensorInclusion_injective (H : IntermediateField k F) :
    Function.Injective (pointTensorInclusion (D := D) H) := by
  change Function.Injective (TensorProduct.map H.val.toLinearMap
    (AlgHom.id k D).toLinearMap)
  exact TensorProduct.map_injective_of_flat_flat _ _ H.val.injective (fun _ _ h => h)

private theorem pointBasisCoordinates_tensorInclusion (b : Basis ι k D)
    (H : IntermediateField k F) (z : H ⊗[k] D) (i : ι) :
    pointBasisCoordinates b (pointTensorInclusion H z) i =
      algebraMap H F (pointBasisCoordinates (F := H) b z i) := by
  induction z using TensorProduct.inductionOn with
  | tmul a w =>
    simp only [pointBasisCoordinates, pointTensorInclusion, Algebra.TensorProduct.map_tmul,
      AlgHom.id_apply, Basis.baseChange_repr_tmul, Algebra.smul_def, map_mul]
    rw [← IsScalarTower.algebraMap_apply k H F]
    rfl
  | add z w hz hw =>
    simp only [pointBasisCoordinates] at hz hw ⊢
    simp only [map_add, Finsupp.add_apply, hz, hw]

private theorem pointTensorInclusion_exists_preimage [Fintype ι]
    (b : Basis ι k D) (H : IntermediateField k F) (x : F ⊗[k] D)
    (hx : ∀ i, pointBasisCoordinates b x i ∈ H) :
    ∃ z : H ⊗[k] D, pointTensorInclusion H z = x := by
  classical
  let z := (b.baseChange H).equivFun.symm (fun i => ⟨pointBasisCoordinates b x i, hx i⟩)
  refine ⟨z, (b.baseChange F).equivFun.injective ?_⟩
  funext i
  change pointBasisCoordinates b (pointTensorInclusion H z) i = pointBasisCoordinates b x i
  rw [pointBasisCoordinates_tensorInclusion]
  have h := congrFun ((b.baseChange H).equivFun.apply_symm_apply
    (fun i => (⟨pointBasisCoordinates b x i, hx i⟩ : H))) i
  exact congrArg Subtype.val h

/-- A unit denominator determines normalized multiplier coordinates over
the field of the numerator and denominator coordinates. -/
theorem adjoin_pointBasisCoordinates_le_of_projective_quotient [Fintype ι]
    [IsDomain (F ⊗[k] D)] [FiniteDimensional k D]
    (b : Basis ι k D) (x y u : F ⊗[k] D) (s : F) (hy : y ≠ 0)
    (hmul : x * y = s • u) (hx : ∃ i, pointBasisCoordinates b x i = 1) :
    IntermediateField.adjoin k (Set.range (pointBasisCoordinates b x)) ≤
      IntermediateField.adjoin k
        (Set.range (pointBasisCoordinates b y) ∪ Set.range (pointBasisCoordinates b u)) := by
  let H := IntermediateField.adjoin k
    (Set.range (pointBasisCoordinates b y) ∪ Set.range (pointBasisCoordinates b u))
  let f := pointTensorInclusion (D := D) H
  obtain ⟨Y, hY⟩ := pointTensorInclusion_exists_preimage b H y (fun i =>
    IntermediateField.subset_adjoin k _ (Or.inl ⟨i, rfl⟩))
  obtain ⟨U, hU⟩ := pointTensorInclusion_exists_preimage b H u (fun i =>
    IntermediateField.subset_adjoin k _ (Or.inr ⟨i, rfl⟩))
  let l := LinearMap.mul H (H ⊗[k] D) Y
  have hi : Function.Injective l := by
    intro v w h
    apply pointTensorInclusion_injective (D := D) H
    apply mul_left_cancel₀ hy
    change Y * v = Y * w at h
    change f Y = y at hY
    simpa only [map_mul, hY] using congrArg f h
  obtain ⟨W, hW⟩ := (LinearMap.surjective_of_injective hi) U
  have hprod : f W * y = u := by
    change Y * W = U at hW
    rw [← hY, ← map_mul, mul_comm W Y, hW, hU]
  have hscaled : x = s • f W := by
    apply mul_right_cancel₀ hy
    rw [hmul, smul_mul_assoc, hprod]
  have hcoord (i : ι) :
      pointBasisCoordinates b x i = s * pointBasisCoordinates b (f W) i := by
    rw [hscaled]
    simp [pointBasisCoordinates]
  obtain ⟨i, hi⟩ := hx
  have hone := (hcoord i).symm.trans hi
  have hw (j : ι) : pointBasisCoordinates b (f W) j ∈ H := by
    rw [pointBasisCoordinates_tensorInclusion]
    exact (pointBasisCoordinates (F := H) b W j).property
  have hne : pointBasisCoordinates b (f W) i ≠ 0 := by
    intro hz
    rw [hz, mul_zero] at hone
    exact zero_ne_one hone
  have hs : s ∈ H := by
    have he : s = (pointBasisCoordinates b (f W) i)⁻¹ := by
      rw [← one_div]
      exact (eq_div_iff hne).2 hone
    rw [he]
    exact H.inv_mem (hw i)
  apply IntermediateField.adjoin_le_iff.mpr
  rintro _ ⟨j, rfl⟩
  rw [hcoord]
  exact H.mul_mem hs (hw j)

/-- Over any coefficient subfield containing the original field, the span
of the coordinates of a point in a scalar-extended piece has dimension at
most the original piece dimension. -/
theorem finrank_pointBasisCoordinates_span_le
    {H : Type*} [Field H] [Algebra k H] [Algebra H F] [IsScalarTower k H F]
    (b : Basis ι k D) (P : Submodule k D) [FiniteDimensional k P]
    (x : F ⊗[k] D) (hx : x ∈ P.baseChange F) :
    finrank H (Submodule.span H (Set.range (pointBasisCoordinates b x))) ≤ finrank k P := by
  classical
  let c := Module.finBasis k P
  let z := (Submodule.toBaseChange.toLinearEquiv F P).symm ⟨x, hx⟩
  let w := (c.baseChange F).repr z
  have hz : ∑ i, w i • ((1 : F) ⊗ₜ[k] (c i).val) = x := by
    have h := congrArg (fun t : F ⊗[k] P => (P.toBaseChange F t).val) ((c.baseChange F).sum_repr z)
    have hz' : P.toBaseChange F z = ⟨x, hx⟩ :=
      (Submodule.toBaseChange.toLinearEquiv F P).apply_symm_apply ⟨x, hx⟩
    simpa [w, Basis.baseChange_apply, map_sum, map_smul, hz'] using h
  let W := Submodule.span H (Set.range fun i => w i)
  have hcoord (j : ι) : pointBasisCoordinates b x j =
      ∑ i, (algebraMap k H (b.repr (c i).val j)) • w i := by
    rw [pointBasisCoordinates, ← hz, map_sum, Finsupp.finsetSum_apply]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_smul, Finsupp.smul_apply, Basis.baseChange_repr_tmul]
    simp only [Algebra.smul_def, one_mul, Algebra.algebraMap_self, RingHom.id_apply,
      ← IsScalarTower.algebraMap_apply k H F, mul_comm]
  have hle : Submodule.span H (Set.range (pointBasisCoordinates b x)) ≤ W := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j, rfl⟩
    rw [hcoord]
    exact Submodule.sum_mem W fun i _ => W.smul_mem _ (Submodule.subset_span ⟨i, rfl⟩)
  have : FiniteDimensional H W := Module.Finite.span_of_finite _ (Set.finite_range _)
  exact (Submodule.finrank_mono hle).trans (by
    simpa only [W, Set.finrank, Fintype.card_fin] using
      (finrank_range_le_card (R := H) fun i => w i))

/-- The pair of normalized coordinates of two points in fixed linear
pieces has at most the sum of their projective dimensions as parameters. -/
theorem trdeg_adjoin_projective_pair_in_pieces_le [Fintype ι]
    (b : Basis ι k D) (P Q : Submodule k D) [FiniteDimensional k P] [FiniteDimensional k Q]
    (y u : F ⊗[k] D) (hy : y ∈ P.baseChange F) (hu : u ∈ Q.baseChange F)
    (hy₀ : ∃ i, pointBasisCoordinates b y i = 1)
    (hu₀ : ∃ i, pointBasisCoordinates b u i = 1) :
    Algebra.trdeg k (IntermediateField.adjoin k
      (Set.range (pointBasisCoordinates b y) ∪ Set.range (pointBasisCoordinates b u))) ≤
      (((finrank k P - 1) + (finrank k Q - 1) : ℕ) : Cardinal) := by
  let S := Set.range (pointBasisCoordinates b y)
  let T := Set.range (pointBasisCoordinates b u)
  let B := IntermediateField.adjoin k S
  let C := IntermediateField.adjoin B T
  have hB := trdeg_adjoin_range_le_finrank_span_sub_one (H := k) _ hy₀
  have hC := trdeg_adjoin_range_le_finrank_span_sub_one (H := B) _ hu₀
  have hBp := finrank_pointBasisCoordinates_span_le (H := k) b P y hy
  have hCq := finrank_pointBasisCoordinates_span_le (H := B) b Q u hu
  have htr : Algebra.trdeg k C = Algebra.trdeg k (IntermediateField.adjoin k (S ∪ T)) :=
    AlgEquiv.trdeg_eq (IntermediateField.equivOfEq (IntermediateField.adjoin_adjoin_left k S T))
  rw [← htr, ← trdeg_add_eq k B, Nat.cast_add]
  exact add_le_add (hB.trans (Nat.cast_le.mpr (Nat.sub_le_sub_right hBp 1)))
    (hC.trans (Nat.cast_le.mpr (Nat.sub_le_sub_right hCq 1)))

private def pointTensorMap {L : Type*} [Field L] [Algebra k L] (f : F →ₐ[k] L) :
    F ⊗[k] D →ₐ[k] L ⊗[k] D :=
  Algebra.TensorProduct.map f (AlgHom.id k D)

private theorem pointBasisCoordinates_tensorMap {L : Type*} [Field L] [Algebra k L]
    (f : F →ₐ[k] L) (b : Basis ι k D) (z : F ⊗[k] D) (i : ι) :
    pointBasisCoordinates b (pointTensorMap f z) i = f (pointBasisCoordinates b z i) := by
  induction z using TensorProduct.inductionOn with
  | tmul a w =>
    simp only [pointBasisCoordinates, pointTensorMap, Algebra.TensorProduct.map_tmul,
      AlgHom.id_apply, Basis.baseChange_repr_tmul, Algebra.smul_def, map_mul, AlgHom.commutes]
  | add z w hz hw =>
    simp only [pointBasisCoordinates] at hz hw ⊢
    simp only [map_add, Finsupp.add_apply, hz, hw]

private theorem pointTensorMap_mem_baseChange {L : Type*} [Field L] [Algebra k L]
    (f : F →ₐ[k] L) (P : Submodule k D) (v : F ⊗[k] D) (hv : v ∈ P.baseChange F) :
    pointTensorMap f v ∈ P.baseChange L := by
  obtain ⟨w, h⟩ := P.toBaseChange_surjective' (A := F) hv
  rw [← h]
  clear h hv
  induction w using TensorProduct.inductionOn with
  | tmul a w =>
    change pointTensorMap f (a ⊗ₜ[k] w.val) ∈ P.baseChange L
    exact Submodule.tmul_mem_baseChange_of_mem (f a) w.property
  | add w v hw hv =>
    change pointTensorMap f ((P.toBaseChange F (w + v)).val) ∈ P.baseChange L
    simp only [map_add, Submodule.coe_add]
    exact (P.baseChange L).add_mem hw hv

private theorem trdeg_le_sub_of_add_nat_le {c : Cardinal} {a b : ℕ}
    (h : c + (a : Cardinal) ≤ (b : Cardinal)) : c ≤ ((b - a : ℕ) : Cardinal) := by
  have hc : c < ℵ₀ := (le_self_add.trans h).trans_lt natCast_lt_aleph0
  rw [← cast_toNat_of_lt_aleph0 hc, ← Nat.cast_add, Nat.cast_le] at h
  rw [← cast_toNat_of_lt_aleph0 hc, Nat.cast_le]
  omega

/-- Projective parameter count for a fixed multiplier. Choosing a generic
denominator in the kernel contributes the kernel dimension minus one,
while the numerator and denominator jointly determine the multiplier. -/
theorem trdeg_planeMultiplier_le_of_coordinate_field [Fintype ι]
    [IsDomain (F ⊗[k] D)] [FiniteDimensional k D]
    (b : Basis ι k D) (P Q : Submodule k D) (x : F ⊗[k] D)
    (hx : ∃ i, pointBasisCoordinates b x i = 1)
    (hgen : IntermediateField.adjoin k (Set.range (pointBasisCoordinates b x)) = ⊤)
    {d : ℕ} (W : Submodule F (F ⊗[k] D)) (hWdim : finrank F W = d + 1)
    (hW : ∀ w : W, w.val ∈ P.baseChange F ∧ x * w.val ∈ Q.baseChange F) :
    Algebra.trdeg k F ≤ (((finrank k P - 1) + (finrank k Q - 1) - d : ℕ) : Cardinal) := by
  classical
  let E := FractionRing (MvPolynomial (Fin d) F)
  let T := F ⊗[k] D
  let : IsArtinianRing T := IsArtinianRing.of_finite F T
  let : Field T := (IsArtinianRing.isField_of_isDomain T).toField
  let : IsDomain (E ⊗[F] T) := rational_function_tensor_isDomain F T (Fin d)
  let : IsDomain (E ⊗[k] D) :=
    (Algebra.TensorProduct.cancelBaseChange k F E E D).symm.toMulEquiv.isDomain _
  let f : F →ₐ[k] E := IsScalarTower.toAlgHom k F E
  let incl : T →ₐ[k] E ⊗[k] D := pointTensorMap f
  let x' := incl x
  let c := Module.finBasisOfFinrankEq F W hWdim
  let M : Matrix ι (Fin (d + 1)) F := fun i j => pointBasisCoordinates b (c j).val i
  have hM : LinearIndependent F M.col := by
    let g := ((b.baseChange F).equivFun.toLinearMap).comp W.subtype
    have hg : Function.Injective g := (b.baseChange F).equivFun.injective.comp W.injective_subtype
    exact c.linearIndependent.map' g (LinearMap.ker_eq_bot.mpr hg)
  let v : Fin d → E := algebraMap (MvPolynomial (Fin d) F) E ∘ MvPolynomial.X
  have hv : AlgebraicIndependent F v ∧ IntermediateField.adjoin F (Set.range v) = ⊤ :=
    fraction_field_variables
  obtain ⟨point, s, hs, hp, hnorm⟩ := exists_normalized_projective_frame M hM v
  let Y := (b.baseChange E).equivFun.symm point
  have hYcoord : pointBasisCoordinates b Y = point := (b.baseChange E).equivFun.apply_symm_apply _
  have hY : Y = s • ∑ j, Fin.cons (α := fun _ => E) 1 v j • incl (c j).val := by
    apply (b.baseChange E).equivFun.injective
    funext i
    change pointBasisCoordinates b Y i = pointBasisCoordinates b (_ : E ⊗[k] D) i
    rw [hYcoord, hp]
    unfold pointBasisCoordinates
    simp only [Pi.smul_apply, Matrix.mulVec, dotProduct, map_smul, map_sum,
      Finsupp.smul_apply, Finsupp.finsetSum_apply, smul_eq_mul]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    change _ = Fin.cons (α := fun _ => E) 1 v j * pointBasisCoordinates b (incl (c j).val) i
    rw [pointBasisCoordinates_tensorMap]
    exact mul_comm _ _
  have hY₀ : Y ≠ 0 := by
    obtain ⟨i, hi⟩ := hnorm
    intro hzero
    have hh := congrFun hYcoord i
    rw [hzero, hi] at hh
    simp [pointBasisCoordinates] at hh
  have hY_mem : Y ∈ P.baseChange E := by
    rw [hY]
    exact (P.baseChange E).smul_mem _ (Submodule.sum_mem _ fun j _ =>
      (P.baseChange E).smul_mem _ (pointTensorMap_mem_baseChange f P _ (hW (c j)).1))
  have hx' : ∃ i, pointBasisCoordinates b x' i = 1 := by
    obtain ⟨i, hi⟩ := hx
    refine ⟨i, ?_⟩
    change pointBasisCoordinates b (pointTensorMap f x) i = _
    rw [pointBasisCoordinates_tensorMap, hi, map_one]
  have hx'₀ : x' ≠ 0 := by
    obtain ⟨i, hi⟩ := hx'
    intro he
    rw [he] at hi
    simp [pointBasisCoordinates] at hi
  have hU_mem : x' * Y ∈ Q.baseChange E := by
    rw [hY, mul_smul_comm, Finset.mul_sum]
    refine (Q.baseChange E).smul_mem _ (Submodule.sum_mem _ fun j _ => ?_)
    rw [mul_smul_comm]
    apply (Q.baseChange E).smul_mem
    change incl x * incl (c j).val ∈ _
    rw [← map_mul]
    exact pointTensorMap_mem_baseChange f Q _ (hW (c j)).2
  have hU₀ : x' * Y ≠ 0 := mul_ne_zero hx'₀ hY₀
  have hUcoordinate : ∃ i, pointBasisCoordinates b (x' * Y) i ≠ 0 := by
    by_contra! h
    apply hU₀
    apply (b.baseChange E).equivFun.injective
    funext i
    simpa [pointBasisCoordinates] using h i
  obtain ⟨i, hi⟩ := hUcoordinate
  let z := pointBasisCoordinates b (x' * Y) i
  let U := z⁻¹ • (x' * Y)
  have hUm : U ∈ Q.baseChange E := (Q.baseChange E).smul_mem _ hU_mem
  have hUnorm : ∃ i, pointBasisCoordinates b U i = 1 := by
    refine ⟨i, ?_⟩
    simp only [U, pointBasisCoordinates, map_smul, Finsupp.smul_apply, smul_eq_mul]
    exact inv_mul_cancel₀ hi
  have hprod : x' * Y = z • U := by
    rw [show U = z⁻¹ • _ from rfl, smul_smul, mul_inv_cancel₀ hi, one_smul]
  have hYn : ∃ i, pointBasisCoordinates b Y i = 1 := hYcoord ▸ hnorm
  let L := IntermediateField.adjoin k
    (Set.range (pointBasisCoordinates b Y) ∪ Set.range (pointBasisCoordinates b U))
  have hxL := adjoin_pointBasisCoordinates_le_of_projective_quotient b x' Y U z hY₀ hprod hx'
  have hrange : f.fieldRange ≤ L := by
    have hr : Set.range (pointBasisCoordinates b x') =
        f '' Set.range (pointBasisCoordinates b x) := by
      rw [← Set.range_comp]
      congr 1
      funext i
      exact pointBasisCoordinates_tensorMap f b x i
    rw [hr, ← IntermediateField.adjoin_map, hgen, ← AlgHom.fieldRange_eq_map] at hxL
    exact hxL
  let LF : IntermediateField F E := L.toSubfield.toIntermediateField fun u =>
    hrange ⟨u, rfl⟩
  have hLF : IntermediateField.adjoin F (Set.range point) ≤ LF := by
    apply IntermediateField.adjoin_le_iff.2
    rw [← hYcoord]
    exact fun _ hy => IntermediateField.subset_adjoin k _ (Or.inl hy)
  have hframe := trdeg_projective_frame_ge M hM v hv.1 point s hs hp
  have hdim : (d : Cardinal) ≤ trdeg F LF :=
    hframe.trans (trdeg_le_of_injective (IntermediateField.inclusion hLF)
      (IntermediateField.inclusion hLF).injective)
  have hupp : trdeg k LF ≤
      (((finrank k P - 1) + (finrank k Q - 1) : ℕ) : Cardinal) :=
    trdeg_adjoin_projective_pair_in_pieces_le b P Q Y U hY_mem hUm hYn hUnorm
  apply trdeg_le_sub_of_add_nat_le
  calc
    _ ≤ trdeg k F + trdeg F LF := add_le_add le_rfl hdim
    _ = trdeg k LF := trdeg_add_eq k F
    _ ≤ _ := hupp

section DenominatorMap

/-- The multiplication equation for possible denominators, modulo the
fixed numerator subspace. -/
def planeDenominatorMap (P Q : Submodule k D) (x : F ⊗[k] D) :
    F ⊗[k] P →ₗ[F] F ⊗[k] (D ⧸ Q) :=
  (Q.mkQ.baseChange F).comp ((LinearMap.mul F (F ⊗[k] D) x).comp
    (P.subtype.baseChange F))

private theorem baseChange_ker_mkQ (Q : Submodule k D) :
    (Q.mkQ.baseChange F).ker = Q.baseChange F := by
  ext z
  exact Module.Flat.lTensor_exact F (LinearMap.exact_subtype_mkQ Q) z

private theorem planeDenominatorMap_ker_iff (P Q : Submodule k D) (x : F ⊗[k] D)
    (w : F ⊗[k] P) :
    w ∈ (planeDenominatorMap P Q x).ker ↔
      x * (P.subtype.baseChange F) w ∈ Q.baseChange F := by
  change x * (P.subtype.baseChange F) w ∈ (Q.mkQ.baseChange F).ker ↔ _
  rw [baseChange_ker_mkQ]

private def tensorCoefficientMap {L V : Type*} [Field L] [Algebra k L]
    [AddCommGroup V] [Module k V] (f : F →ₐ[k] L) : F ⊗[k] V →ₗ[k] L ⊗[k] V :=
  TensorProduct.map f.toLinearMap LinearMap.id

private theorem basisCoordinates_tensorCoefficientMap {L V ν : Type*} [Field L] [Algebra k L]
    [AddCommGroup V] [Module k V] (f : F →ₐ[k] L) (b : Basis ν k V)
    (z : F ⊗[k] V) (i : ν) :
    (b.baseChange L).repr (tensorCoefficientMap f z) i = f ((b.baseChange F).repr z i) := by
  induction z using TensorProduct.inductionOn with
  | tmul a w =>
    simp only [tensorCoefficientMap, TensorProduct.map_tmul, AlgHom.toLinearMap_apply,
      LinearMap.id_apply, Basis.baseChange_repr_tmul, Algebra.smul_def, map_mul, AlgHom.commutes]
  | add z w hz hw => simp only [map_add, Finsupp.add_apply, hz, hw]

private theorem baseChange_mkQ_pointTensorMap {L : Type*} [Field L] [Algebra k L] (f : F →ₐ[k] L)
    (Q : Submodule k D) (z : F ⊗[k] D) :
    Q.mkQ.baseChange L (pointTensorMap f z) =
      tensorCoefficientMap f (Q.mkQ.baseChange F z) := by
  induction z using TensorProduct.inductionOn with
  | tmul a w =>
    simp [tensorCoefficientMap, pointTensorMap, LinearMap.baseChange_tmul]
  | add z w hz hw => simp only [map_add, hz, hw]

private theorem toMatrix_planeDenominatorMap {L ν ω : Type*} [Field L] [Algebra k L]
    [Fintype ν] [DecidableEq ν] [Finite ω]
    (f : F →ₐ[k] L) (P Q : Submodule k D) (x : F ⊗[k] D)
    (b : Basis ν k P) (c : Basis ω k (D ⧸ Q)) :
    (LinearMap.toMatrix (b.baseChange L) (c.baseChange L)
        (planeDenominatorMap P Q (pointTensorMap f x))) =
      (LinearMap.toMatrix (b.baseChange F) (c.baseChange F)
        (planeDenominatorMap P Q x)).map f := by
  ext i j
  simp only [LinearMap.toMatrix_apply, planeDenominatorMap, LinearMap.comp_apply,
    Basis.baseChange_apply, LinearMap.baseChange_tmul, Submodule.subtype_apply, Matrix.map_apply]
  have h : pointTensorMap f (x * (1 : F) ⊗ₜ[k] (b j).val) =
      pointTensorMap f x * (1 : L) ⊗ₜ[k] (b j).val := by
    rw [map_mul]
    simp [pointTensorMap]
  change (c.baseChange L).repr
      (Q.mkQ.baseChange L (pointTensorMap f x * ((1 : L) ⊗ₜ[k] (b j).val))) i =
    f ((c.baseChange F).repr
      (Q.mkQ.baseChange F (x * ((1 : F) ⊗ₜ[k] (b j).val))) i)
  rw [← h, baseChange_mkQ_pointTensorMap, basisCoordinates_tensorCoefficientMap]

private theorem finrank_planeDenominatorMap_baseChange {L : Type*} [Field L] [Algebra k L]
    [FiniteDimensional k D] (f : F →ₐ[k] L)
    (P Q : Submodule k D) (x : F ⊗[k] D) :
    finrank L (planeDenominatorMap P Q (pointTensorMap f x)).range =
      finrank F (planeDenominatorMap P Q x).range := by
  classical
  let b := Module.finBasis k P
  let c := Module.finBasis k (D ⧸ Q)
  let h := planeDenominatorMap P Q x
  let g := planeDenominatorMap P Q (pointTensorMap f x)
  have hL : (g.toMatrix (b.baseChange L) (c.baseChange L)).rank = finrank L g.range := by
    rw [Matrix.rank_eq_finrank_range_toLin _ (c.baseChange L) (b.baseChange L),
      Matrix.toLin_toMatrix]
  have hF : (h.toMatrix (b.baseChange F) (c.baseChange F)).rank = finrank F h.range := by
    rw [Matrix.rank_eq_finrank_range_toLin _ (c.baseChange F) (b.baseChange F),
      Matrix.toLin_toMatrix]
  change finrank L g.range = finrank F h.range
  rw [← hL, ← hF, show g = planeDenominatorMap P Q (pointTensorMap f x) from rfl,
    toMatrix_planeDenominatorMap f P Q x b c]
  exact FrobergFourMixed.matrix_rank_map_fieldHom f.toRingHom _

set_option maxHeartbeats 600000 in
/-- The rank of multiplication modulo the numerator space bounds the
transcendence degree of a normalized multiplier. When that space is the
residue orthogonal, this rank equals the contraction rank. -/
theorem trdeg_planeMultiplier_le [Fintype ι]
    [IsDomain (F ⊗[k] D)] [FiniteDimensional k D]
    (b : Basis ι k D) (P Q : Submodule k D) (x : F ⊗[k] D)
    (hx : ∃ i, pointBasisCoordinates b x i = 1)
    (hr : finrank F (planeDenominatorMap P Q x).range < finrank k P) :
    0 < finrank k Q ∧
    Algebra.trdeg k (IntermediateField.adjoin k (Set.range (pointBasisCoordinates b x))) ≤
      ((finrank k Q + finrank F (planeDenominatorMap P Q x).range - 1 : ℕ) : Cardinal) := by
  let H := IntermediateField.adjoin k (Set.range (pointBasisCoordinates b x))
  obtain ⟨y, hy⟩ := pointTensorInclusion_exists_preimage b H x (fun i =>
    IntermediateField.subset_adjoin k _ ⟨i, rfl⟩)
  let : IsDomain (H ⊗[k] D) :=
    (pointTensorInclusion_injective (D := D) H).isDomain (pointTensorInclusion H).toRingHom
  have hcoord (i : ι) : (pointBasisCoordinates (F := H) b y i : F) =
      pointBasisCoordinates b x i := by
    rw [← hy, pointBasisCoordinates_tensorInclusion]
    rfl
  have hynorm : ∃ i, pointBasisCoordinates (F := H) b y i = 1 := by
    obtain ⟨i, hi⟩ := hx
    exact ⟨i, Subtype.ext ((hcoord i).trans hi)⟩
  have hygen : IntermediateField.adjoin k (Set.range (pointBasisCoordinates (F := H) b y)) = ⊤ := by
    apply H.lift_injective
    rw [IntermediateField.lift_adjoin, IntermediateField.lift_top, ← Set.range_comp]
    congr 2
    exact funext hcoord
  let f := planeDenominatorMap P Q y
  let g := P.subtype.baseChange H
  let W := f.ker.map g
  have hginj : Function.Injective g :=
    Module.Flat.lTensor_preserves_injective_linearMap P.subtype P.injective_subtype
  have hrank : finrank H f.range = finrank F (planeDenominatorMap P Q x).range := by
    rw [← finrank_planeDenominatorMap_baseChange H.val P Q y]
    change finrank F (planeDenominatorMap P Q (pointTensorInclusion H y)).range = _
    rw [hy]
  have hWdim : finrank H W = finrank k P - finrank F (planeDenominatorMap P Q x).range := by
    have he := f.finrank_range_add_finrank_ker
    rw [hrank, Module.finrank_baseChange] at he
    have hginj' : Function.Injective (g.domRestrict f.ker) :=
      hginj.comp f.ker.injective_subtype
    rw [show W = (g.domRestrict f.ker).range from (LinearMap.range_domRestrict _ _).symm,
      LinearMap.finrank_range_of_inj hginj']
    omega
  have hW (w : W) : w.val ∈ P.baseChange H ∧ y * w.val ∈ Q.baseChange H := by
    obtain ⟨v, hv, heq⟩ := w.property
    rw [← heq]
    exact ⟨⟨v, rfl⟩, (planeDenominatorMap_ker_iff P Q y v).1 hv⟩
  let d := finrank k P - finrank F (planeDenominatorMap P Q x).range - 1
  have hd : finrank H W = d + 1 := by dsimp [d]; omega
  have hb := trdeg_planeMultiplier_le_of_coordinate_field b P Q y hynorm hygen W hd hW
  have hq : 0 < finrank k Q := by
    have hpos : 0 < finrank H W := by omega
    let : Nontrivial W := Module.finrank_pos_iff.1 hpos
    obtain ⟨w, hw⟩ := exists_ne (0 : W)
    obtain ⟨i, hi⟩ := hynorm
    have hy0 : y ≠ 0 := by
      intro h
      rw [h] at hi
      simp [pointBasisCoordinates] at hi
    have hw0 : w.val ≠ 0 := fun hz => hw (Subtype.ext hz)
    have hp : y * w.val ≠ 0 := by
      let h := pointTensorInclusion (D := D) H
      have hinj := pointTensorInclusion_injective (D := D) H
      intro hz
      have hm := congrArg h hz
      rw [map_mul, map_zero] at hm
      exact (mul_ne_zero ((map_ne_zero_iff h hinj).2 hy0)
        ((map_ne_zero_iff h hinj).2 hw0)) hm
    have hq0 : Nontrivial (Q.baseChange H) :=
      ⟨⟨⟨_, (hW w).2⟩, 0, fun hz => hp (congrArg Subtype.val hz)⟩⟩
    have hdim : finrank H (Q.baseChange H) = finrank k Q :=
      (Submodule.toBaseChange.toLinearEquiv H Q).finrank_eq.symm.trans Module.finrank_baseChange
    rw [← hdim]
    exact (Module.finrank_pos_iff (R := H) (M := Q.baseChange H)).2 hq0
  have heq : (finrank k P - 1) + (finrank k Q - 1) - d =
      finrank k Q + finrank F (planeDenominatorMap P Q x).range - 1 := by
    dsimp [d]
    omega
  exact ⟨hq, heq ▸ hb⟩

/-- In residue coordinates the denominator map and the contraction have
the same rank, because they have the same kernel. -/
theorem finrank_planeDenominatorMap_eq_residueContraction [FiniteDimensional k D]
    (η : Module.Dual F (F ⊗[k] D)) (x : F ⊗[k] D)
    (P Q V : Submodule k D)
    (horth : (V.baseChange F).dualAnnihilator.comap (residuePairing η) = Q.baseChange F) :
    finrank F (planeDenominatorMap P Q x).range =
      finrank F (residueContraction η x (P.baseChange F) (V.baseChange F)).range := by
  let C := residueContraction η x (P.baseChange F) (V.baseChange F)
  let m := C.comp (P.toBaseChange F)
  have hker : (planeDenominatorMap P Q x).ker = m.ker := by
    ext u
    rw [planeDenominatorMap_ker_iff]
    change _ ↔ P.toBaseChange F u ∈ C.ker
    rw [residueContraction_ker _ _ _ _ _ horth]
    rfl
  rw [← (planeDenominatorMap P Q x).quotKerEquivRange.finrank_eq, hker,
    m.quotKerEquivRange.finrank_eq]
  rw [show m.range = C.range from
    LinearMap.range_comp_of_range_eq_top C (LinearMap.range_eq_top.2 (P.toBaseChange_surjective F))]

end DenominatorMap

section Exclusion

/-- Contraction along a dehomogenized graded piece of the section. -/
def planeContractionRank (P : ℤ → Submodule k D) (η : Module.Dual F (F ⊗[k] D))
    (x : F ⊗[k] D) (t v : ℕ) : ℕ :=
  finrank F (residueContraction η x ((P (v : ℤ)).baseChange F)
    ((P ((t - v : ℕ) : ℤ)).baseChange F)).range

/-- The full contraction ranks of Lemma 5.1 in the dehomogenized section. The retained matrix represents
the two independent sets of annihilation conditions. Its rank is bounded
below by the sum of the corresponding contraction ranks. -/
theorem planePairContraction_full_through [Fintype ι] [IsDomain (F ⊗[k] D)]
    [FiniteDimensional k D] {row par : Type*} [Finite row] [Fintype par]
    (b : Basis ι k D) (P : ℤ → Submodule k D) (η : Module.Dual F (F ⊗[k] D))
    (x : F ⊗[k] D) (hx : ∃ i, pointBasisCoordinates b x i = 1)
    {s t q y₁ y₂ : ℕ} (hs : 0 < s) (hq : 2 * q ≤ t)
    (hP : Monotone P) (hP₀ : ∀ v < 0, P v = ⊥)
    (horth : ∀ v : ℕ, v ≤ q →
      ((P ((t - v : ℕ) : ℤ)).baseChange F).dualAnnihilator.comap (residuePairing η) =
        (P ((v : ℤ) - (s : ℤ))).baseChange F)
    (hmono : ∀ i j : ℕ, j ≤ t → i ≤ j → i ≤ t - j →
      planeContractionRank P η x t i ≤ planeContractionRank P η x t j)
    (hy₁ : y₁ ≤ t) (hy₂ : y₂ ≤ t)
    (hq₁ : q ≤ y₁) (hq₁' : q ≤ t - y₁) (hq₂ : q ≤ y₂) (hq₂' : q ≤ t - y₂)
    (M : Matrix row par (IntermediateField.adjoin k (Set.range (pointBasisCoordinates b x))))
    (u : par → F) (hind : AlgebraicIndependent k u)
    (heq : M.map (algebraMap _ F) *ᵥ u = 0)
    (hretained : planeContractionRank P η x t y₁ + planeContractionRank P η x t y₂ ≤ M.rank) :
    ∀ v : ℕ, v ≤ q → planeContractionRank P η x t v = finrank k (P (v : ℤ)) := by
  classical
  let h := planeContractionRank P η x t
  have hup (v : ℕ) : h v ≤ finrank k (P (v : ℤ)) := by
    have he := (residueContraction η x ((P (v : ℤ)).baseChange F)
      ((P ((t - v : ℕ) : ℤ)).baseChange F)).finrank_range_le
    have hdim : finrank F ((P (v : ℤ)).baseChange F) = finrank k (P (v : ℤ)) :=
      (Submodule.toBaseChange.toLinearEquiv F _).finrank_eq.symm.trans Module.finrank_baseChange
    rwa [hdim] at he
  by_contra! hc
  have hE : ∃ j, j ≤ q ∧ h j < finrank k (P (j : ℤ)) := by
    obtain ⟨v, hv, hp⟩ := hc
    exact ⟨v, hv, lt_of_le_of_ne (hup v) hp⟩
  let j := Nat.find hE
  have hjq : j ≤ q := (Nat.find_spec hE).1
  have hdef : h j < finrank k (P (j : ℤ)) := (Nat.find_spec hE).2
  let Q := P ((j : ℤ) - (s : ℤ))
  have hrank : finrank F (planeDenominatorMap (P (j : ℤ)) Q x).range = h j :=
    finrank_planeDenominatorMap_eq_residueContraction η x _ Q _ (horth j hjq)
  have hd := trdeg_planeMultiplier_le b (P (j : ℤ)) Q x hx (hrank.symm ▸ hdef)
  rw [hrank] at hd
  have hjs : s ≤ j := by
    by_contra! hj
    have hbot : Q = ⊥ := hP₀ _ (by omega)
    have hh := hd.1
    change 0 < finrank k Q at hh
    rw [hbot, finrank_bot] at hh
    exact (Nat.lt_irrefl 0) hh
  have hj₀ : 0 < j := lt_of_lt_of_le hs hjs
  have hprev : h (j - 1) = finrank k (P ((j - 1 : ℕ) : ℤ)) := by
    apply le_antisymm (hup _)
    by_contra! he
    exact Nat.find_min hE (by omega : j - 1 < j) ⟨by omega, he⟩
  have hq_le : finrank k Q ≤ h j := by
    have hmono₁ : finrank k Q ≤ finrank k (P ((j - 1 : ℕ) : ℤ)) :=
      Submodule.finrank_mono (hP (by omega))
    rw [← hprev] at hmono₁
    exact hmono₁.trans (hmono _ _ (by omega) (by omega) (by omega))
  have h₁ : h j ≤ h y₁ := hmono _ _ hy₁ (by omega) (by omega)
  have h₂ : h j ≤ h y₂ := hmono _ _ hy₂ (by omega) (by omega)
  have hdim := rank_le_of_independent_incidence _ M u hind heq hd.2
  change h y₁ + h y₂ ≤ M.rank at hretained
  omega

end Exclusion

section RetainedEquations

private theorem rank_fromBlocks_diagonal {K r₁ r₂ c₁ c₂ : Type*} [Field K]
    [Fintype c₁] [Fintype c₂]
    (A : Matrix r₁ c₁ K) (B : Matrix r₂ c₂ K) :
    (Matrix.fromBlocks A 0 0 B).rank = A.rank + B.rank := by
  let e := LinearEquiv.sumArrowLequivProdArrow c₁ c₂ K K
  let f := LinearEquiv.sumArrowLequivProdArrow r₁ r₂ K K
  let M := (Matrix.fromBlocks A 0 0 B).mulVecLin
  let L := A.mulVecLin.prodMap B.mulVecLin
  have he : f.toLinearMap.comp M = L.comp e.toLinearMap := by
    apply LinearMap.ext
    intro v
    ext <;> simp [f, e, M, L, Matrix.fromBlocks_mulVec] <;> rfl
  have hrange : M.range.map f.toLinearMap = L.range := by
    rw [← LinearMap.range_comp, he, LinearMap.range_comp_of_range_eq_top _ (LinearEquiv.range e)]
  have hprod : finrank K L.range = A.rank + B.rank := by
    dsimp only [L]
    rw [LinearMap.range_prodMap]
    let eqv : (A.mulVecLin.range.prod B.mulVecLin.range) ≃ₗ[K]
        (A.mulVecLin.range × B.mulVecLin.range) :=
      { toFun := fun x => (⟨x.val.1, x.property.1⟩, ⟨x.val.2, x.property.2⟩)
        invFun := fun x => ⟨(x.1.val, x.2.val), x.1.property, x.2.property⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    rw [eqv.finrank_eq, Module.finrank_prod]
    rfl
  change finrank K M.range = A.rank + B.rank
  rw [← f.finrank_map_eq M.range, hrange]
  exact hprod

private theorem residue_apply_pointBasisCoordinates [Fintype ι] (b : Basis ι k D)
    (ρ : Module.Dual k D) (x : F ⊗[k] D) (a c : D) :
    (Module.Dual.baseChange F ρ) (x * ((1 : F) ⊗ₜ[k] a) * ((1 : F) ⊗ₜ[k] c)) =
      ∑ i, pointBasisCoordinates b x i * algebraMap k F (ρ (b i * a * c)) := by
  have hx := (b.baseChange F).sum_repr x
  conv_lhs => rw [← hx]
  simp only [Basis.baseChange_apply, Finset.sum_mul, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [smul_mul_assoc, smul_mul_assoc, map_smul, Algebra.TensorProduct.tmul_mul_tmul,
    Algebra.TensorProduct.tmul_mul_tmul, one_mul, one_mul, Module.Dual.baseChange_apply_tmul]
  simp only [pointBasisCoordinates, Algebra.smul_def, Algebra.algebraMap_self, RingHom.id_apply,
    mul_one]

/-- The retained generator gives linear equations over the multiplier
coordinate field, with one row for each cofactor basis element. -/
def planeRetainedConstraintMatrix [Fintype ι] [FiniteDimensional k D]
    {σ : Type*} (b : Basis ι k D) (ρ : Module.Dual k D)
    {P : Submodule k D} (C : Submodule k D) (g : σ → P) (x : F ⊗[k] D) :
    Matrix (Fin (finrank k C)) σ
      (IntermediateField.adjoin k (Set.range (pointBasisCoordinates b x))) :=
  pointConstraintMatrix
    (fun (j : σ) i ℓ => ρ (b ℓ * (g j).val * ((Module.finBasis k C) i).val))
    (pointBasisCoordinates b x)

private theorem planeRetainedConstraintMatrix_map_apply [Fintype ι] [FiniteDimensional k D]
    {σ : Type*} (b : Basis ι k D) (ρ : Module.Dual k D)
    {P : Submodule k D} (C : Submodule k D) (g : σ → P) (x : F ⊗[k] D)
    (i : Fin (finrank k C)) (j : σ) :
    ((planeRetainedConstraintMatrix b ρ C g x).map (algebraMap _ F)) i j =
      (Module.Dual.baseChange F ρ) (x * ((1 : F) ⊗ₜ[k] (g j).val) *
        ((1 : F) ⊗ₜ[k] ((Module.finBasis k C) i).val)) := by
  let T : σ → Matrix (Fin (finrank k C)) ι k :=
    fun j i ℓ => ρ (b ℓ * (g j).val * ((Module.finBasis k C) i).val)
  change ((pointConstraintMatrix T (pointBasisCoordinates b x)).map (algebraMap _ F)) i j = _
  rw [pointConstraintMatrix_map T (pointBasisCoordinates b x),
    residue_apply_pointBasisCoordinates b ρ x]
  unfold parameterConstraintMatrix
  apply Finset.sum_congr rfl
  intro i _
  change algebraMap k F (T j _ i) * pointBasisCoordinates b x i = _
  exact mul_comm _ _

private theorem baseChange_generators_span {σ : Type*} (P : Submodule k D) (g : σ → P)
    (hg : Submodule.span k (Set.range fun j => (g j).val) = P) :
    Submodule.span F (Set.range fun i =>
      (⟨(1 : F) ⊗ₜ[k] (g i).val, Submodule.tmul_mem_baseChange_of_mem 1 (g i).property⟩ :
        P.baseChange F)) = ⊤ := by
  apply Submodule.map_injective_of_injective (P.baseChange F).injective_subtype
  rw [Submodule.map_span, Submodule.map_top, Submodule.range_subtype]
  conv_rhs => rw [← hg, Submodule.baseChange_span]
  simp only [← Set.range_comp]
  rfl

/-- The equations on one retained generator have exactly the rank of the
corresponding contraction. The coefficient directions may be redundant. -/
theorem planeRetainedConstraintMatrix_rank [Fintype ι] [FiniteDimensional k D]
    {σ : Type*} [Fintype σ] (b : Basis ι k D) (ρ : Module.Dual k D)
    {P : Submodule k D} (C : Submodule k D) (g : σ → P) (x : F ⊗[k] D)
    (hg : Submodule.span k (Set.range fun j => (g j).val) = P) :
    (planeRetainedConstraintMatrix b ρ C g x).rank =
      finrank F (residueContraction (Module.Dual.baseChange F ρ) x
        (C.baseChange F) (P.baseChange F)).range := by
  let bC := ((Module.finBasis k C).baseChange F).map (Submodule.toBaseChange.toLinearEquiv F C)
  let q : σ → P.baseChange F :=
    fun i => ⟨(1 : F) ⊗ₜ[k] (g i).val, Submodule.tmul_mem_baseChange_of_mem 1 (g i).property⟩
  let e : Module.Dual F (P.baseChange F) →ₗ[F] (σ → F) :=
    { toFun := fun l i => l (q i)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have he : Function.Injective e := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro l hl
    have htop : (⊤ : Submodule F (P.baseChange F)) ≤ l.ker := by
      rw [← baseChange_generators_span P g hg, Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      exact congrFun hl i
    ext w
    exact htop Submodule.mem_top
  let G := residueContraction (Module.Dual.baseChange F ρ) x (C.baseChange F) (P.baseChange F)
  let L := e.comp G
  let M := planeRetainedConstraintMatrix b ρ C g x
  let R := M.map (algebraMap _ F)
  have hrows : Set.range R.row = L '' Set.range bC := by
    rw [← Set.range_comp]
    congr 1
    funext i j
    change R i j = (L (bC i)) j
    change ((planeRetainedConstraintMatrix b ρ C g x).map (algebraMap _ F)) i j = _
    rw [planeRetainedConstraintMatrix_map_apply]
    change _ = (Module.Dual.baseChange F ρ) (x * (bC i).val * (q j).val)
    simp only [bC, Basis.map_apply, Basis.baseChange_apply,
      Submodule.toBaseChange.toLinearEquiv_apply, Submodule.coe_toBaseChange_tmul, q]
    rw [mul_right_comm]
  have hM : M.rank = R.rank :=
    (FrobergFourMixed.matrix_rank_map_fieldHom (algebraMap _ F) M).symm
  change M.rank = finrank F G.range
  rw [hM, Matrix.rank_eq_finrank_span_row, hrows, ← Submodule.map_span, bC.span_eq,
    Submodule.map_top, LinearMap.range_comp, ← LinearMap.range_domRestrict]
  exact LinearMap.finrank_range_of_inj
    (show Function.Injective (e.domRestrict G.range) from he.comp G.range.injective_subtype)

/-- Vanishing against every cofactor is equivalent to the corresponding
system of linear equations in the generator coefficients. -/
theorem planeRetainedConstraintMatrix_mulVec_zero [Fintype ι] [FiniteDimensional k D]
    {σ : Type*} [Fintype σ] (b : Basis ι k D) (ρ : Module.Dual k D)
    {P : Submodule k D} (C : Submodule k D) (g : σ → P) (x : F ⊗[k] D) (u : σ → F)
    (h : ∀ w ∈ C.baseChange F,
      (Module.Dual.baseChange F ρ) (x * (∑ j, u j • ((1 : F) ⊗ₜ[k] (g j).val)) * w) = 0) :
    (planeRetainedConstraintMatrix b ρ C g x).map (algebraMap _ F) *ᵥ u = 0 := by
  ext i
  have hC := h ((1 : F) ⊗ₜ[k] ((Module.finBasis k C) i).val)
    (Submodule.tmul_mem_baseChange_of_mem 1 ((Module.finBasis k C) i).property)
  rw [Finset.mul_sum, Finset.sum_mul, map_sum] at hC
  simp only [mul_smul_comm, smul_mul_assoc, map_smul, smul_eq_mul] at hC
  simpa only [Matrix.mulVec, dotProduct, planeRetainedConstraintMatrix_map_apply,
    mul_comm, Pi.zero_apply] using hC

/-- For two retained generators with algebraically independent joint coefficients,
the equations of their common dual cokernel force full contraction in every degree
through `q`. The directions may be the images of the ternary monomials. -/
theorem planePairContraction_full_of_independent_normalized
    [Fintype ι] [IsDomain (F ⊗[k] D)] [FiniteDimensional k D]
    {σ₁ σ₂ : Type*} [Fintype σ₁] [Fintype σ₂]
    (b : Basis ι k D) (P : ℤ → Submodule k D) (ρ : Module.Dual k D)
    (x : F ⊗[k] D) (hx : ∃ i, pointBasisCoordinates b x i = 1)
    {s t q y₁ y₂ : ℕ} (hs : 0 < s) (hq : 2 * q ≤ t)
    (hP : Monotone P) (hP₀ : ∀ v < 0, P v = ⊥)
    (horth : ∀ v : ℕ, v ≤ q →
      ((P ((t - v : ℕ) : ℤ)).baseChange F).dualAnnihilator.comap
        (residuePairing (Module.Dual.baseChange F ρ)) =
          (P ((v : ℤ) - (s : ℤ))).baseChange F)
    (hmono : ∀ i j : ℕ, j ≤ t → i ≤ j → i ≤ t - j →
      planeContractionRank P (Module.Dual.baseChange F ρ) x t i ≤
        planeContractionRank P (Module.Dual.baseChange F ρ) x t j)
    (hy₁ : y₁ ≤ t) (hy₂ : y₂ ≤ t)
    (hq₁ : q ≤ y₁) (hq₁' : q ≤ t - y₁) (hq₂ : q ≤ y₂) (hq₂' : q ≤ t - y₂)
    (g₁ : σ₁ → P ((t - y₁ : ℕ) : ℤ)) (g₂ : σ₂ → P ((t - y₂ : ℕ) : ℤ))
    (hg₁ : Submodule.span k (Set.range fun j => (g₁ j).val) = P ((t - y₁ : ℕ) : ℤ))
    (hg₂ : Submodule.span k (Set.range fun j => (g₂ j).val) = P ((t - y₂ : ℕ) : ℤ))
    (u₁ : σ₁ → F) (u₂ : σ₂ → F) (hind : AlgebraicIndependent k (Sum.elim u₁ u₂))
    (h₁ : ∀ w ∈ (P (y₁ : ℤ)).baseChange F,
      (Module.Dual.baseChange F ρ) (x * (∑ j, u₁ j • ((1 : F) ⊗ₜ[k] (g₁ j).val)) * w) = 0)
    (h₂ : ∀ w ∈ (P (y₂ : ℤ)).baseChange F,
      (Module.Dual.baseChange F ρ) (x * (∑ j, u₂ j • ((1 : F) ⊗ₜ[k] (g₂ j).val)) * w) = 0) :
    ∀ v : ℕ, v ≤ q →
      planeContractionRank P (Module.Dual.baseChange F ρ) x t v = finrank k (P (v : ℤ)) := by
  let A := planeRetainedConstraintMatrix b ρ (P (y₁ : ℤ)) g₁ x
  let B := planeRetainedConstraintMatrix b ρ (P (y₂ : ℤ)) g₂ x
  let M := Matrix.fromBlocks A 0 0 B
  have he : M.map (algebraMap _ F) *ᵥ Sum.elim u₁ u₂ = 0 := by
    have hA := planeRetainedConstraintMatrix_mulVec_zero b ρ _ g₁ x u₁ h₁
    have hB := planeRetainedConstraintMatrix_mulVec_zero b ρ _ g₂ x u₂ h₂
    change (Matrix.fromBlocks A 0 0 B).map (algebraMap _ F) *ᵥ Sum.elim u₁ u₂ = 0
    rw [Matrix.fromBlocks_map]
    ext (i | i) <;> simp [Matrix.fromBlocks_mulVec, Function.comp_def, A, B, hA, hB,
      Matrix.map_zero _ (RingHom.map_zero (algebraMap _ F))]
  have hM : planeContractionRank P (Module.Dual.baseChange F ρ) x t y₁ +
      planeContractionRank P (Module.Dual.baseChange F ρ) x t y₂ ≤ M.rank := by
    change _ ≤ (Matrix.fromBlocks A 0 0 B).rank
    rw [rank_fromBlocks_diagonal, planeRetainedConstraintMatrix_rank b ρ _ g₁ x hg₁,
      planeRetainedConstraintMatrix_rank b ρ _ g₂ x hg₂]
    rfl
  exact planePairContraction_full_through b P _ x hx hs hq hP hP₀ horth hmono
    hy₁ hy₂ hq₁ hq₁' hq₂ hq₂' M (Sum.elim u₁ u₂) hind he hM

end RetainedEquations

section TernaryEvaluation

attribute [local instance] MvPolynomial.gradedAlgebra

section Evaluations

variable {A : Type*} [CommRing A] [Algebra k A]

/-- A multiplicative system of evaluations on homogeneous forms is the
restriction of an algebra homomorphism on the whole polynomial ring. -/
def planeEvaluationAlgHom (ev : (v : ℕ) → Forms k 3 v →ₗ[k] A)
    (hone : ev 0 ⟨1, MvPolynomial.isHomogeneous_one (Fin 3) k⟩ = 1)
    (hmul : ∀ {v w : ℕ} (f : Forms k 3 v) (g : Forms k 3 w),
      ev (v + w) ⟨f.val * g.val, f.property.mul g.property⟩ = ev v f * ev w g) :
    Poly k 3 →ₐ[k] A :=
  (DirectSum.toAlgebra k (fun i => Forms k 3 i) ev hone hmul).comp
    (DirectSum.decomposeAlgEquiv (Forms k 3)).toAlgHom

@[simp] theorem planeEvaluationAlgHom_apply_form (ev : (v : ℕ) → Forms k 3 v →ₗ[k] A)
    (hone hmul) (v : ℕ) (f : Forms k 3 v) :
    planeEvaluationAlgHom ev hone hmul f.val = ev v f := by
  unfold planeEvaluationAlgHom
  rw [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, DirectSum.decomposeAlgEquiv_apply,
    DirectSum.decompose_of_mem _ f.property]
  exact DirectSum.toSemiring_of (fun i => (ev i).toAddMonoidHom) hone hmul v f

theorem planeEvaluationAlgHom_on_forms (ev : (v : ℕ) → Forms k 3 v →ₗ[k] A)
    (hone hmul) (v : ℕ) :
    (planeEvaluationAlgHom ev hone hmul).toLinearMap.comp (Forms k 3 v).subtype = ev v := by
  ext f
  exact planeEvaluationAlgHom_apply_form ev hone hmul v f

/-- The scalar extension of the evaluation on polynomial variables. -/
def planeEvaluationBaseChange (ev : Poly k 3 →ₐ[k] A) : Poly F 3 →ₐ[F] F ⊗[k] A :=
  (Algebra.TensorProduct.map (AlgHom.id F F) ev).comp
    (MvPolynomial.algebraTensorAlgEquiv k F).symm.toAlgHom

private theorem planeEvaluationBaseChange_apply_basis (ev : Poly k 3 →ₐ[k] A)
    (v : ℕ) (i : Sym (Fin 3) v) :
    planeEvaluationBaseChange (F := F) ev (formsBasis F 3 v i).val =
      (1 : F) ⊗ₜ[k] ev (formsBasis k 3 v i).val := by
  rw [planeEvaluationBaseChange, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, formsBasis_val,
    MvPolynomial.algebraTensorAlgEquiv_symm_monomial, Algebra.TensorProduct.map_tmul,
    AlgHom.id_apply, formsBasis_val]

/-- Evaluating the forms over the coefficient extension gives exactly the
base change of the space of evaluated forms over the original field. -/
theorem range_planeEvaluationBaseChange (ev : Poly k 3 →ₐ[k] A) (v : ℕ) :
    ((planeEvaluationBaseChange (F := F) ev).toLinearMap.comp (Forms F 3 v).subtype).range =
      ((ev.toLinearMap.comp (Forms k 3 v).subtype).range).baseChange F := by
  rw [← Submodule.map_top, ← (formsBasis F 3 v).span_eq, Submodule.map_span,
    ← Submodule.map_top, ← (formsBasis k 3 v).span_eq, Submodule.map_span,
    Submodule.baseChange_span]
  congr 1
  simp only [← Set.range_comp]
  congr 1
  funext i
  exact planeEvaluationBaseChange_apply_basis ev v i

/-- The retained universal generator evaluates as the linear combination of
the original-field monomial evaluations with its own independent coefficients. -/
theorem planeEvaluationBaseChange_apply_coefficientForms
    {r : ℕ} {d : Fin r → ℕ} (ev : Poly k 3 →ₐ[k] A)
    (u : CoefficientIndex 3 d → F) (j : Fin r) :
    planeEvaluationBaseChange (F := F) ev (coefficientForms F 3 d u j).val =
      ∑ i, u ⟨j, i⟩ • ((1 : F) ⊗ₜ[k] ev (formsBasis k 3 (d j) i).val) := by
  classical
  have h := (formsBasis F 3 (d j)).sum_repr (coefficientForms F 3 d u j)
  have he : (coefficientForms F 3 d u j).val =
      ∑ i, u ⟨j, i⟩ • (formsBasis F 3 (d j) i).val := by
    rw [← h]
    simp only [← Submodule.subtype_apply, map_sum, map_smul]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Basis.equivFun_apply, coefficientForms, LinearEquiv.apply_symm_apply]
  rw [he, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [← AlgHom.toLinearMap_apply, map_smul, AlgHom.toLinearMap_apply,
    planeEvaluationBaseChange_apply_basis]

end Evaluations

private theorem finrank_contraction_compl₁₂
    {U V W X : Type*} [AddCommGroup U] [AddCommGroup V] [AddCommGroup W] [AddCommGroup X]
    [Module F U] [Module F V] [Module F W] [Module F X]
    (B : V →ₗ[F] X →ₗ[F] F) (f : U →ₗ[F] V) (g : W →ₗ[F] X)
    (hf : Function.Surjective f) (hg : Function.Surjective g) :
    finrank F (B.compl₁₂ f g).range = finrank F B.range := by
  change finrank F (g.dualMap.comp (B.comp f)).range = _
  rw [LinearMap.range_comp,
    LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.2 hf),
    ← LinearMap.range_domRestrict]
  exact LinearMap.finrank_range_of_inj
    ((LinearMap.dualMap_injective_of_surjective hg).comp B.range.injective_subtype)

/-- The filtration contraction is the ordinary ternary apolar Hilbert function
of the functional pulled back along homogeneous evaluation. -/
theorem planeContractionRank_eq_apolarHilbert (P : ℤ → Submodule k D)
    (ev : Poly F 3 →ₐ[F] F ⊗[k] D)
    (hev : ∀ v : ℕ, (ev.toLinearMap.comp (Forms F 3 v).subtype).range =
      (P (v : ℤ)).baseChange F)
    (η : Module.Dual F (F ⊗[k] D)) (x : F ⊗[k] D) {t i : ℕ} (hi : i ≤ t) :
    planeContractionRank P η x t i = ternaryApolarHilbert
      (η.comp ((LinearMap.mul F _ x).comp (ev.toLinearMap.comp (Forms F 3 t).subtype))) i := by
  let q (v : ℕ) : Forms F 3 v →ₗ[F] (P (v : ℤ)).baseChange F :=
    (ev.toLinearMap.comp (Forms F 3 v).subtype).codRestrict _ (fun z =>
      hev v ▸ LinearMap.mem_range_self _ z)
  have hq (v : ℕ) : Function.Surjective (q v) := by
    intro y
    have hy : y.val ∈ (ev.toLinearMap.comp (Forms F 3 v).subtype).range := (hev v).symm ▸ y.property
    obtain ⟨z, hz⟩ := hy
    exact ⟨z, Subtype.ext hz⟩
  let ψ := η.comp ((LinearMap.mul F _ x).comp (ev.toLinearMap.comp (Forms F 3 t).subtype))
  let B := residueContraction η x ((P (i : ℤ)).baseChange F)
    ((P ((t - i : ℕ) : ℤ)).baseChange F)
  let C := apolarContraction (extendGradedFunctional (Forms F 3) ψ)
    (Forms F 3 i) (Forms F 3 (t - i))
  have hB : C = B.compl₁₂ (q i) (q (t - i)) := by
    ext a b
    let m : Forms F 3 t := ⟨a.val * b.val, by
      change MvPolynomial.IsHomogeneous (a.val * b.val) t
      have h : MvPolynomial.IsHomogeneous (a.val * b.val) (i + (t - i)) :=
        a.property.mul b.property
      rwa [Nat.add_sub_of_le hi] at h⟩
    change extendGradedFunctional (Forms F 3) ψ m.val = η (x * ev a.val * ev b.val)
    rw [extendGradedFunctional_apply_coe]
    change η (x * ev (a.val * b.val)) = _
    rw [map_mul ev, mul_assoc]
  have h := finrank_contraction_compl₁₂ B (q i) (q (t - i)) (hq i) (hq (t - i))
  rw [← hB] at h
  change finrank F B.range = finrank F (toApolarQuotient (Forms F 3) ψ i).range
  rw [finrank_toApolarQuotient_eq_contraction (Forms F 3) ψ hi]
  exact h.symm

/-- Complementary degrees in the plane filtration compare by the ternary
first-half apolar monotonicity theorem. -/
theorem planeContractionRank_le_of_complement (P : ℤ → Submodule k D)
    (ev : Poly F 3 →ₐ[F] F ⊗[k] D)
    (hev : ∀ v : ℕ, (ev.toLinearMap.comp (Forms F 3 v).subtype).range =
      (P (v : ℤ)).baseChange F)
    (η : Module.Dual F (F ⊗[k] D)) (x : F ⊗[k] D) {t i j : ℕ}
    (hj : j ≤ t) (hij : i ≤ j) (hij' : i ≤ t - j) :
    planeContractionRank P η x t i ≤ planeContractionRank P η x t j := by
  rw [planeContractionRank_eq_apolarHilbert P ev hev η x (hij.trans hj),
    planeContractionRank_eq_apolarHilbert P ev hev η x hj]
  let ψ := η.comp ((LinearMap.mul F _ x).comp (ev.toLinearMap.comp (Forms F 3 t).subtype))
  change ternaryApolarHilbert ψ i ≤ ternaryApolarHilbert ψ j
  by_cases hp : ψ = 0
  · have hz (v : ℕ) (hv : v ≤ t) : ternaryApolarHilbert (0 : Module.Dual F (Forms F 3 t)) v = 0 := by
      change finrank F (toApolarQuotient (Forms F 3) (0 : Module.Dual F (Forms F 3 t)) v).range = _
      rw [finrank_toApolarQuotient_eq_contraction (Forms F 3) _ hv]
      have hzero : apolarContraction (extendGradedFunctional (Forms F 3)
          (0 : Module.Dual F (Forms F 3 t))) (Forms F 3 v) (Forms F 3 (t - v)) = 0 := by
        ext a b
        rfl
      rw [hzero, LinearMap.range_zero, finrank_bot]
    rw [hp, hz i (hij.trans hj), hz j hj]
  · exact firstHalfMonotone_le_of_complement (fun _ h => ternaryApolarHilbert_symm ψ h)
      (ternaryApolarHilbert_firstHalfMonotone ψ hp) hj hij hij'

end TernaryEvaluation

section FullContraction

private theorem residueContraction_smul (η : Module.Dual F (F ⊗[k] D))
    (x : F ⊗[k] D) (c : F) (P Q : Submodule F (F ⊗[k] D)) :
    residueContraction η (c • x) P Q = c • residueContraction η x P Q := by
  ext a b
  simp only [residueContraction_apply, smul_mul_assoc, map_smul, LinearMap.smul_apply]

/-- The two retained generic forms force a full contraction on each low
cofactor piece for every nonzero functional in their common dual cokernel. -/
theorem planePairContraction_injective_of_independent
    [Fintype ι] [IsDomain (F ⊗[k] D)] [FiniteDimensional k D]
    {σ₁ σ₂ : Type*} [Fintype σ₁] [Fintype σ₂]
    (b : Basis ι k D) (P : ℤ → Submodule k D) (ρ : Module.Dual k D)
    (ev : Poly F 3 →ₐ[F] F ⊗[k] D)
    (hev : ∀ v : ℕ, (ev.toLinearMap.comp (Forms F 3 v).subtype).range =
      (P (v : ℤ)).baseChange F)
    (x : F ⊗[k] D) (hx : x ≠ 0)
    {s t q y₁ y₂ : ℕ} (hs : 0 < s) (hq : 2 * q ≤ t)
    (hP : Monotone P) (hP₀ : ∀ v < 0, P v = ⊥)
    (horth : ∀ v : ℕ, v ≤ q →
      ((P ((t - v : ℕ) : ℤ)).baseChange F).dualAnnihilator.comap
        (residuePairing (Module.Dual.baseChange F ρ)) =
          (P ((v : ℤ) - (s : ℤ))).baseChange F)
    (hy₁ : y₁ ≤ t) (hy₂ : y₂ ≤ t)
    (hq₁ : q ≤ y₁) (hq₁' : q ≤ t - y₁) (hq₂ : q ≤ y₂) (hq₂' : q ≤ t - y₂)
    (g₁ : σ₁ → P ((t - y₁ : ℕ) : ℤ)) (g₂ : σ₂ → P ((t - y₂ : ℕ) : ℤ))
    (hg₁ : Submodule.span k (Set.range fun j => (g₁ j).val) = P ((t - y₁ : ℕ) : ℤ))
    (hg₂ : Submodule.span k (Set.range fun j => (g₂ j).val) = P ((t - y₂ : ℕ) : ℤ))
    (u₁ : σ₁ → F) (u₂ : σ₂ → F) (hind : AlgebraicIndependent k (Sum.elim u₁ u₂))
    (h₁ : ∀ w ∈ (P (y₁ : ℤ)).baseChange F,
      (Module.Dual.baseChange F ρ) (x * (∑ j, u₁ j • ((1 : F) ⊗ₜ[k] (g₁ j).val)) * w) = 0)
    (h₂ : ∀ w ∈ (P (y₂ : ℤ)).baseChange F,
      (Module.Dual.baseChange F ρ) (x * (∑ j, u₂ j • ((1 : F) ⊗ₜ[k] (g₂ j).val)) * w) = 0) :
    ∀ v : ℕ, v ≤ q → Function.Injective
      (residueContraction (Module.Dual.baseChange F ρ) x ((P (v : ℤ)).baseChange F)
        ((P ((t - v : ℕ) : ℤ)).baseChange F)) := by
  have hcoord : ∃ i, pointBasisCoordinates b x i ≠ 0 := by
    by_contra! h
    apply hx
    apply (b.baseChange F).repr.injective
    ext i
    simpa only [pointBasisCoordinates, map_zero, Finsupp.zero_apply] using h i
  obtain ⟨i, hi⟩ := hcoord
  let c := (pointBasisCoordinates b x i)⁻¹
  let y := c • x
  have hc : c ≠ 0 := inv_ne_zero hi
  have hy : ∃ i, pointBasisCoordinates b y i = 1 := by
    refine ⟨i, ?_⟩
    simp only [pointBasisCoordinates, y, map_smul, Finsupp.smul_apply, smul_eq_mul]
    exact inv_mul_cancel₀ hi
  have H₁ (w) (hw : w ∈ (P (y₁ : ℤ)).baseChange F) :
      (Module.Dual.baseChange F ρ) (y * (∑ j, u₁ j • ((1 : F) ⊗ₜ[k] (g₁ j).val)) * w) = 0 := by
    rw [show y = c • x from rfl, smul_mul_assoc, smul_mul_assoc, map_smul, h₁ w hw, smul_zero]
  have H₂ (w) (hw : w ∈ (P (y₂ : ℤ)).baseChange F) :
      (Module.Dual.baseChange F ρ) (y * (∑ j, u₂ j • ((1 : F) ⊗ₜ[k] (g₂ j).val)) * w) = 0 := by
    rw [show y = c • x from rfl, smul_mul_assoc, smul_mul_assoc, map_smul, h₂ w hw, smul_zero]
  intro v hv
  have hrank := planePairContraction_full_of_independent_normalized b P ρ y hy hs hq hP hP₀
    horth (fun _ _ => planeContractionRank_le_of_complement P ev hev _ y)
    hy₁ hy₂ hq₁ hq₁' hq₂ hq₂' g₁ g₂ hg₁ hg₂ u₁ u₂ hind H₁ H₂ v hv
  let f := residueContraction (Module.Dual.baseChange F ρ) y ((P (v : ℤ)).baseChange F)
    ((P ((t - v : ℕ) : ℤ)).baseChange F)
  have hdim : finrank F ((P (v : ℤ)).baseChange F) = finrank k (P (v : ℤ)) :=
    (Submodule.toBaseChange.toLinearEquiv F _).finrank_eq.symm.trans Module.finrank_baseChange
  have hnull := f.finrank_range_add_finrank_ker
  change finrank F f.range = _ at hrank
  rw [hrank, hdim] at hnull
  rw [← LinearMap.ker_eq_bot]
  have hk : f.ker = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
  rwa [show f = c • residueContraction (Module.Dual.baseChange F ρ) x _ _ from
    residueContraction_smul _ _ _ _ _, LinearMap.ker_smul _ c hc] at hk

/-- For coefficient-generic retained forms, every nonzero functional in their
common cokernel detects every nonzero low-degree cofactor by multiplication.
The conclusion concerns the actual homogeneous evaluations in the point field. -/
theorem planePairDetection_of_independent_coefficients
    [IsDomain (F ⊗[k] D)] [FiniteDimensional k D]
    {r : ℕ} (d : Fin r → ℕ) (P : ℤ → Submodule k D) (ρ : Module.Dual k D) (hρ : ρ ≠ 0)
    (ev : Poly k 3 →ₐ[k] D)
    (hev : ∀ v : ℕ, (ev.toLinearMap.comp (Forms k 3 v).subtype).range = P (v : ℤ))
    {s t q y₁ y₂ : ℕ} (hs : 0 < s) (hq : 2 * q ≤ t)
    (hP : Monotone P) (hP₀ : ∀ v < 0, P v = ⊥)
    (horth : ∀ v : ℕ, v ≤ q →
      (P ((t - v : ℕ) : ℤ)).dualAnnihilator.comap (residuePairing ρ) =
        P ((v : ℤ) - (s : ℤ)))
    (u : CoefficientIndex 3 d → F) (i₁ i₂ : Fin r)
    (hd₁ : t - y₁ = d i₁) (hd₂ : t - y₂ = d i₂)
    (hy₁ : y₁ ≤ t) (hy₂ : y₂ ≤ t)
    (hq₁ : q ≤ y₁) (hq₁' : q ≤ t - y₁) (hq₂ : q ≤ y₂) (hq₂' : q ≤ t - y₂)
    (hind : AlgebraicIndependent k (Sum.elim (fun j => u ⟨i₁, j⟩) (fun j => u ⟨i₂, j⟩)))
    (φ : Module.Dual F (F ⊗[k] D)) (hφ : φ ≠ 0)
    (h₁ : ∀ w ∈ (P (y₁ : ℤ)).baseChange F,
      φ (planeEvaluationBaseChange ev (coefficientForms F 3 d u i₁).val * w) = 0)
    (h₂ : ∀ w ∈ (P (y₂ : ℤ)).baseChange F,
      φ (planeEvaluationBaseChange ev (coefficientForms F 3 d u i₂).val * w) = 0) :
    ∀ (v : ℕ), v ≤ q → ∀ z ∈ (P (v : ℤ)).baseChange F, z ≠ 0 →
      ∃ w ∈ (P ((t - v : ℕ) : ℤ)).baseChange F, φ (z * w) ≠ 0 := by
  obtain ⟨x, hx, hrep⟩ := exists_baseChange_residue_multiplier ρ hρ φ hφ
  have hmem (i : Fin r) (j : Sym (Fin 3) (d i)) :
      ev (formsBasis k 3 (d i) j).val ∈ P (d i : ℤ) :=
    hev (d i) ▸ LinearMap.mem_range_self _ _
  have hspan (i : Fin r) :
      Submodule.span k (Set.range fun j => ev (formsBasis k 3 (d i) j).val) = P (d i : ℤ) := by
    rw [← hev (d i), ← Submodule.map_top, ← (formsBasis k 3 (d i)).span_eq,
      Submodule.map_span, ← Set.range_comp]
    rfl
  let g₁ (j : Sym (Fin 3) (d i₁)) : P ((t - y₁ : ℕ) : ℤ) :=
    ⟨ev (formsBasis k 3 (d i₁) j).val, by rw [hd₁]; exact hmem i₁ j⟩
  let g₂ (j : Sym (Fin 3) (d i₂)) : P ((t - y₂ : ℕ) : ℤ) :=
    ⟨ev (formsBasis k 3 (d i₂) j).val, by rw [hd₂]; exact hmem i₂ j⟩
  have hg₁ : Submodule.span k (Set.range fun j => (g₁ j).val) = P ((t - y₁ : ℕ) : ℤ) :=
    (hspan i₁).trans (by rw [hd₁])
  have hg₂ : Submodule.span k (Set.range fun j => (g₂ j).val) = P ((t - y₂ : ℕ) : ℤ) :=
    (hspan i₂).trans (by rw [hd₂])
  have H₁ (w) (hw : w ∈ (P (y₁ : ℤ)).baseChange F) :
      (Module.Dual.baseChange F ρ)
        (x * (∑ j, u ⟨i₁, j⟩ • ((1 : F) ⊗ₜ[k] (g₁ j).val)) * w) = 0 := by
    rw [mul_assoc, ← hrep]
    rw [planeEvaluationBaseChange_apply_coefficientForms] at h₁
    exact h₁ w hw
  have H₂ (w) (hw : w ∈ (P (y₂ : ℤ)).baseChange F) :
      (Module.Dual.baseChange F ρ)
        (x * (∑ j, u ⟨i₂, j⟩ • ((1 : F) ⊗ₜ[k] (g₂ j).val)) * w) = 0 := by
    rw [mul_assoc, ← hrep]
    rw [planeEvaluationBaseChange_apply_coefficientForms] at h₂
    exact h₂ w hw
  have hRange (v : ℕ) := (range_planeEvaluationBaseChange (F := F) ev v).trans
    (congrArg (Submodule.baseChange F) (hev v))
  have hOrth (v : ℕ) (hv : v ≤ q) :=
    (residuePairing_orthogonal_baseChange (L := F) ρ hρ (P ((t - v : ℕ) : ℤ))).trans
      (congrArg (Submodule.baseChange F) (horth v hv))
  have hinj := planePairContraction_injective_of_independent (Module.finBasis k D) P ρ
    (planeEvaluationBaseChange ev) hRange x hx hs hq hP hP₀ hOrth hy₁ hy₂ hq₁ hq₁' hq₂ hq₂'
    g₁ g₂ hg₁ hg₂ _ _ hind H₁ H₂
  intro v hv z hz hz₀
  by_contra! hnone
  let L := residueContraction (Module.Dual.baseChange F ρ) x ((P (v : ℤ)).baseChange F)
    ((P ((t - v : ℕ) : ℤ)).baseChange F)
  have he : L ⟨z, hz⟩ = L 0 := by
    ext w
    rw [map_zero]
    change (Module.Dual.baseChange F ρ) (x * z * w.val) = 0
    rw [mul_assoc, ← hrep]
    exact hnone w.val w.property
  exact hz₀ (congrArg Subtype.val (hinj v hv he))

end FullContraction

end FrobergFour.Mixed

module

public import FrobergFour.ResolutionAcyclicity
public import FrobergFour.ResolutionCoordinates
public import FrobergFour.ResolutionGrade

/-! # The actual alternating square complex -/

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace FrobergFour.Resolution

open Matrix Function RingTheory.Sequence
open scoped Matrix Pointwise

variable {R : Type*} [CommRing R] {n : ℕ}

def squareRelationMap (M : Matrix (Fin (n+1)) (Fin (n+1)) R) :
    skewMatrices R (n+1) →ₗ[R] ScalarQuotient R n where
  toFun B := (scalarMatrices R n).mkQ (M * B)
  map_add' B C := by simp [mul_add]
  map_smul' r B := by simp

def squareDifferentialMap (M : Matrix (Fin (n+1)) (Fin (n+1)) R) (hM : Mᵀ = -M) :
    Matrix (Fin (n+1)) (Fin (n+1)) R →ₗ[R] symmetricMatrices R (n+1) where
  toFun A := ⟨squareDifferential M A, squareDifferential_symmetric M A hM⟩
  map_add' A B := by
    apply Subtype.ext
    change squareDifferential M (A+B) = squareDifferential M A + squareDifferential M B
    simp only [squareDifferential, transpose_add, add_mul, mul_add]
    module
  map_smul' r A := by
    apply Subtype.ext
    change squareDifferential M (r • A) = r • squareDifferential M A
    simp only [squareDifferential, transpose_smul, smul_mul_assoc, mul_smul_comm, smul_sub]

def squareMiddleMap (M : Matrix (Fin (n+1)) (Fin (n+1)) R) (hM : Mᵀ = -M) :
    ScalarQuotient R n →ₗ[R] symmetricMatrices R (n+1) :=
  (scalarMatrices R n).liftQ (squareDifferentialMap M hM) <| by
    apply Submodule.span_le.mpr
    rintro _ rfl
    change squareDifferentialMap M hM 1 = 0
    apply Subtype.ext
    change squareDifferential M 1 = 0
    simpa only [one_smul] using squareDifferential_scalar M (1 : R)

@[simp] theorem squareMiddleMap_mk
    (M : Matrix (Fin (n+1)) (Fin (n+1)) R) (hM : Mᵀ = -M)
    (A : Matrix (Fin (n+1)) (Fin (n+1)) R) :
    squareMiddleMap M hM ((scalarMatrices R n).mkQ A) = squareDifferentialMap M hM A := rfl

def squareAugmentation (p : Fin (n+1) → R) : symmetricMatrices R (n+1) →ₗ[R] R where
  toFun S := p ⬝ᵥ ((S : Matrix _ _ R) *ᵥ p)
  map_add' S T := by simp [add_mulVec, dotProduct_add]
  map_smul' r S := by simp [smul_mulVec, dotProduct_smul]

theorem squareMiddle_comp_relation
    (M : Matrix (Fin (n+1)) (Fin (n+1)) R) (hM : Mᵀ = -M) :
    (squareMiddleMap M hM).comp (squareRelationMap M) = 0 := by
  apply LinearMap.ext
  intro B
  apply Subtype.ext
  change squareDifferential M (M * (B : Matrix _ _ R)) = 0
  exact squareDifferential_mul_skew M B hM B.property

theorem squareAugmentation_comp_middle
    (M : Matrix (Fin (n+1)) (Fin (n+1)) R) (p : Fin (n+1) → R) (hM : Mᵀ = -M)
    (hMp : M *ᵥ p = 0) (hpM : p ᵥ* M = 0) :
    (squareAugmentation p).comp (squareMiddleMap M hM) = 0 := by
  apply LinearMap.ext
  intro a
  induction a using Submodule.Quotient.induction_on with | _ A
  change p ⬝ᵥ ((A*M-M*Aᵀ) *ᵥ p) = 0
  rw [sub_mulVec, dotProduct_sub, ← mulVec_mulVec, hMp, mulVec_zero, dotProduct_zero,
    ← mulVec_mulVec, dotProduct_mulVec, hpM, zero_dotProduct, sub_zero]

theorem squareRelationMap_injective
    (M : Matrix (Fin (n+1)) (Fin (n+1)) R) (p : Fin (n+1) → R)
    (c : R) (hc : c+c=1)
    (hp : Injective (LinearMap.toSpanSingleton R (Fin (n+1) → R) p))
    (hex : Exact (LinearMap.toSpanSingleton R (Fin (n+1) → R) p) M.mulVecLin)
    (hpM : p ᵥ* M = 0) : Injective (squareRelationMap M) := by
  apply LinearMap.ker_eq_bot.mp
  apply eq_bot_iff.mpr
  intro B hB
  change (scalarMatrices R n).mkQ (M * (B : Matrix _ _ R)) = 0 at hB
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hB
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp hB
  apply Subtype.ext
  exact squareRelation_kernel_zero M B p r c hc hp hex hpM B.property hr.symm

theorem quotient_mk_sub_scalar
    (A : Matrix (Fin (n+1)) (Fin (n+1)) R) (r : R) :
    (scalarMatrices R n).mkQ (A - r • 1) = (scalarMatrices R n).mkQ A := by
  rw [map_sub]
  have hh : (scalarMatrices R n).mkQ (r • 1) = 0 := by
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
  rw [hh, sub_zero]

/-- The explicit relation certificate supplies the upper annihilator in
the actual quotient-module complex. -/
theorem square_upper_annihilator
    (M H : Matrix (Fin (n+1)) (Fin (n+1)) R) (p e : Fin (n+1) → R) (q : R)
    (hM : Mᵀ = -M) (hH : Hᵀ = -H)
    (hMH : M*H=q•1-vecMulVec e p) (hMp : M *ᵥ p=0) (hpM : p ᵥ* M=0)
    (hex : Exact (LinearMap.toSpanSingleton R (Fin (n+1) → R) p) M.mulVecLin) :
    q^2 ∈ homologyAnnihilator (squareRelationMap M) (squareMiddleMap M hM) := by
  intro a ha
  induction a using Submodule.Quotient.induction_on with | _ A
  have hcycle : A*M=M*Aᵀ := by
    have hh := congrArg Subtype.val ha
    change A*M-M*Aᵀ=0 at hh
    exact sub_eq_zero.mp hh
  have hrowcycle : (p ᵥ* A) ᵥ* M=0 := by
    rw [vecMul_vecMul, hcycle, ← vecMul_vecMul, hpM, zero_vecMul]
  have hcolcycle : M.mulVecLin (p ᵥ* A)=0 := by
    change M *ᵥ (p ᵥ* A)=0
    rw [← vecMul_transpose M _, hM, vecMul_neg, hrowcycle, neg_zero]
  obtain ⟨r, hr⟩ := (hex (p ᵥ* A)).mp hcolcycle
  let A' : Matrix (Fin (n+1)) (Fin (n+1)) R := A-r•1
  have hpA' : p ᵥ* A'=0 := by
    dsimp [A']
    rw [vecMul_sub, vecMul_smul, vecMul_one, ← hr, LinearMap.toSpanSingleton_apply, sub_self]
  have hcycle' : A'*M=M*A'ᵀ := by
    dsimp [A']
    simp only [sub_mul, mul_sub, transpose_sub, transpose_smul, transpose_one,
      smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
    rw [hcycle]
  obtain ⟨B, hB, hMB⟩ := squareRelation_lift M H A' p e q hM hH hMH hMp hpA' hcycle'
  refine ⟨⟨B,hB⟩, ?_⟩
  change (scalarMatrices R n).mkQ (M*B) = q^2 • (scalarMatrices R n).mkQ A
  rw [hMB, map_smul]
  congr 1
  exact quotient_mk_sub_scalar A r

/-- The explicit product certificate supplies the lower annihilator in
the actual symmetric-module complex. -/
theorem square_lower_annihilator
    (M H : Matrix (Fin (n+1)) (Fin (n+1)) R) (p e : Fin (n+1) → R) (q c : R)
    (hc : c+c=1) (hM : Mᵀ = -M) (hH : Hᵀ = -H)
    (hMH : M*H=q•1-vecMulVec e p) (hHM : H*M=q•1-vecMulVec p e)
    (hex : Exact M.mulVecLin (dotProductBilin R R p)) :
    q^2 ∈ homologyAnnihilator (squareMiddleMap M hM) (squareAugmentation p) := by
  intro S hS
  have hSp : dotProductBilin R R p ((S : Matrix _ _ R) *ᵥ p)=0 := hS
  obtain ⟨u, hu⟩ := (hex ((S : Matrix _ _ R) *ᵥ p)).mp hSp
  refine ⟨(scalarMatrices R n).mkQ (c • (M*H*S*H)-q • vecMulVec e u), ?_⟩
  apply Subtype.ext
  exact squareProduct_lift M H S p e u q c hc hM hH S.property hMH hHM hu hS

end FrobergFour.Resolution

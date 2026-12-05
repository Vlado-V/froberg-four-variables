module

public import Mathlib.Algebra.Exact.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Module
public import Mathlib.Tactic.NoncommRing

/-!
# Explicit boundary formulas for the square complex

The degree-two alternating complex has maps
`B ↦ M * B` and `A ↦ A * M - M * Aᵀ`, where `B` is alternating,
`A` is taken modulo scalar identities, and the target consists of symmetric
matrices. Its augmentation is `S ↦ p ⬝ᵥ S *ᵥ p`.

The formulas below produce actual boundary certificates from a Pfaffian
scalar homotopy. They are matrix identities, not an assumed resolution or
an invocation of the Kustin--Ulrich theorem.
-/

@[expose] public section

noncomputable section

namespace FrobergFour.Resolution

open Matrix
open scoped Matrix

variable {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]

def squareDifferential (M A : Matrix ι ι R) : Matrix ι ι R := A * M - M * Aᵀ

theorem squareDifferential_scalar (M : Matrix ι ι R) (r : R) :
    squareDifferential M (r • (1 : Matrix ι ι R)) = 0 := by
  simp [squareDifferential]

omit [DecidableEq ι] in
theorem squareDifferential_mul_skew (M B : Matrix ι ι R)
    (hM : Mᵀ = -M) (hB : Bᵀ = -B) : squareDifferential M (M * B) = 0 := by
  simp [squareDifferential, transpose_mul, hM, hB, mul_assoc]

omit [DecidableEq ι] in
theorem squareDifferential_symmetric (M A : Matrix ι ι R) (hM : Mᵀ = -M) :
    (squareDifferential M A)ᵀ = squareDifferential M A := by
  simp only [squareDifferential, transpose_sub, transpose_mul, hM, transpose_transpose,
    neg_mul, mul_neg, sub_neg_eq_add]
  module

/-- An endomorphism cycle with `pᵀ A = 0` has an explicit alternating
boundary after multiplication by `q²`. The hypothesis `pᵀ A = 0` can be
arranged modulo scalar identities using exactness of the original complex. -/
theorem squareRelation_lift
    (M H A : Matrix ι ι R) (p e : ι → R) (q : R)
    (hM : Mᵀ = -M) (hH : Hᵀ = -H)
    (hMH : M * H = q • 1 - vecMulVec e p)
    (hMp : M *ᵥ p = 0) (hpA : p ᵥ* A = 0)
    (hcycle : A * M = M * Aᵀ) :
    ∃ B : Matrix ι ι R, Bᵀ = -B ∧ M * B = q ^ 2 • A := by
  let v : ι → R := H *ᵥ (A *ᵥ e)
  let B : Matrix ι ι R := H * A * M * H + vecMulVec v p - vecMulVec p v
  have hleft : vecMulVec e p * A = 0 := by rw [vecMulVec_mul, hpA, vecMulVec_zero]
  have hdot : p ⬝ᵥ (A *ᵥ e) = 0 := by rw [dotProduct_mulVec, hpA, zero_dotProduct]
  have hMv : M *ᵥ v = q • (A *ᵥ e) := by
    dsimp [v]
    rw [mulVec_mulVec, hMH, sub_mulVec, smul_mulVec, one_mulVec,
      vecMulVec_mulVec, hdot]
    simp
  have hmain : M * (H * A * M * H) =
      q ^ 2 • A - q • vecMulVec (A *ᵥ e) p := by
    calc
      M * (H * A * M * H) = (M * H) * A * (M * H) := by noncomm_ring
      _ = (q • 1 - vecMulVec e p) * A * (q • 1 - vecMulVec e p) := by rw [hMH]
      _ = q ^ 2 • A - q • vecMulVec (A *ᵥ e) p := by
        rw [sub_mul, smul_mul_assoc, one_mul, hleft, sub_zero,
          mul_sub, mul_smul_comm, mul_one, smul_smul, smul_mul_assoc,
          mul_vecMulVec, pow_two]
  have hskew : (H * A * M * H)ᵀ = -(H * A * M * H) := by
    calc
      (H * A * M * H)ᵀ = -(H * (M * Aᵀ) * H) := by
        simp [transpose_mul, hH, hM, mul_assoc]
      _ = -(H * (A * M) * H) := by rw [← hcycle]
      _ = -(H * A * M * H) := by noncomm_ring
  refine ⟨B, ?_, ?_⟩
  · dsimp [B]
    rw [transpose_sub, transpose_add, hskew, transpose_vecMulVec, transpose_vecMulVec]
    module
  · dsimp [B]
    rw [mul_sub, mul_add, hmain, mul_vecMulVec, hMv, smul_vecMulVec,
      mul_vecMulVec, hMp, zero_vecMulVec]
    module

/-- A symmetric matrix in the kernel of `S ↦ pᵀ S p` has an explicit
boundary after multiplication by `q²`, once `S p` has been lifted through
the original matrix. `c` is any scalar with `c + c = 1`. -/
theorem squareProduct_lift
    (M H S : Matrix ι ι R) (p e u : ι → R) (q c : R)
    (hc : c + c = 1) (hM : Mᵀ = -M) (hH : Hᵀ = -H) (hS : Sᵀ = S)
    (hMH : M * H = q • 1 - vecMulVec e p)
    (hHM : H * M = q • 1 - vecMulVec p e)
    (hMu : M *ᵥ u = S *ᵥ p) (hzero : p ⬝ᵥ (S *ᵥ p) = 0) :
    squareDifferential M (c • (M * H * S * H) - q • vecMulVec e u) = q ^ 2 • S := by
  have huM : u ᵥ* M = -(S *ᵥ p) := by
    rw [← mulVec_transpose, hM, neg_mulVec, hMu]
  have hcross : vecMulVec e p * S * vecMulVec p e = 0 := by
    rw [vecMulVec_mul, vecMulVec_mul_vecMulVec]
    have hh : (p ᵥ* S) ⬝ᵥ p = 0 := by rw [← dotProduct_mulVec]; exact hzero
    rw [hh, zero_smul, vecMulVec_zero]
  have hmain : M * H * S * H * M = q ^ 2 • S -
      q • vecMulVec e (p ᵥ* S) - q • vecMulVec (S *ᵥ p) e := by
    calc
      M * H * S * H * M = (M * H) * S * (H * M) := by noncomm_ring
      _ = (q • 1 - vecMulVec e p) * S * (q • 1 - vecMulVec p e) := by rw [hMH, hHM]
      _ = q ^ 2 • S - q • vecMulVec e (p ᵥ* S) - q • vecMulVec (S *ᵥ p) e := by
        simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
        rw [hcross]
        simp only [vecMulVec_mul, mul_vecMulVec, pow_two]
        module
  have htrans : (M * H * S * H)ᵀ = -(H * S * H * M) := by
    simp [transpose_mul, hM, hH, hS, mul_assoc]
  have hpS : p ᵥ* S = S *ᵥ p := by rw [← mulVec_transpose, hS]
  unfold squareDifferential
  rw [transpose_sub, transpose_smul, htrans, transpose_smul, transpose_vecMulVec]
  simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, smul_neg, mul_neg]
  calc
    _ = (c + c) • (M * H * S * H * M) -
        q • (vecMulVec e u * M) + q • (M * vecMulVec u e) := by
      simp only [mul_assoc]
      module
    _ = q ^ 2 • S := by
      rw [hc, one_smul, hmain, vecMulVec_mul, huM, vecMulVec_neg,
        smul_neg, mul_vecMulVec, hMu, hpS]
      module

omit [Fintype ι] [DecidableEq ι] in
/-- A skew rank-one matrix vanishes when the vector defining its first
factor has faithful scalar multiplication and two is invertible. -/
theorem vecMulVec_skew_eq_zero (p v : ι → R) (c : R) (hc : c + c = 1)
    (hp : Function.Injective (LinearMap.toSpanSingleton R (ι → R) p))
    (hskew : (vecMulVec p v)ᵀ = -vecMulVec p v) : vecMulVec p v = 0 := by
  have hs (i j : ι) : p i * v j = -(p j * v i) := by
    have hh := congrFun (congrFun hskew j) i
    exact hh
  have hz (j k : ι) : p j * v k = 0 := by
    apply hp
    ext i
    change (p j * v k) * p i = 0 * p i
    have h₁ := hs i j
    have h₂ := hs i k
    have h₃ := hs j k
    linear_combination -c * p k * h₁ + c * p j * h₂ + c * p i * h₃ -
      (p i * p j * v k) * hc
  ext j k
  exact hz j k

/-- The first map of the square complex is injective: if an alternating
matrix maps to a scalar identity, that matrix is zero. The inputs are
injectivity and upper-middle exactness of the original vector complex. -/
theorem squareRelation_kernel_zero
    (M B : Matrix ι ι R) (p : ι → R) (r c : R) (hc : c + c = 1)
    (hp : Function.Injective (LinearMap.toSpanSingleton R (ι → R) p))
    (hex : Function.Exact (LinearMap.toSpanSingleton R (ι → R) p) M.mulVecLin)
    (hpM : p ᵥ* M = 0) (hB : Bᵀ = -B) (hMB : M * B = r • 1) : B = 0 := by
  have hrp : r • p = 0 := by
    have hh := congrArg (fun T : Matrix ι ι R => p ᵥ* T) hMB
    rw [← vecMul_vecMul, hpM, zero_vecMul, vecMul_smul, vecMul_one] at hh
    exact hh.symm
  have hr : r = 0 := by
    apply hp
    simpa only [LinearMap.toSpanSingleton_apply, map_zero] using hrp
  have hMB0 : M * B = 0 := by simpa only [hr, zero_smul] using hMB
  have hcol (j : ι) : ∃ a : R, a • p = Bᵀ j := by
    apply (hex (Bᵀ j)).mp
    ext i
    change (M * B) i j = 0
    rw [hMB0, zero_apply]
  choose v hv using hcol
  have hvB : B = vecMulVec p v := by
    ext i j
    have hh := congrFun (hv j) i
    simpa only [Pi.smul_apply, smul_eq_mul, transpose_apply, vecMulVec_apply, mul_comm]
      using hh.symm
  rw [hvB]
  apply vecMulVec_skew_eq_zero p v c hc hp
  rwa [← hvB]

end FrobergFour.Resolution

module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.Matrix.Rank

/-! # First-order rank increase

This is the determinant argument in Proposition 4.2 and Appendix B of the paper.
The block calculation follows the earlier equal-degree formalization's
`FrobergFour.RankDeformation`. Coordinates are chosen using the image of the constant
map and the image of the induced map from its kernel to its cokernel.
-/

@[expose] public section

namespace FrobergFour.Mixed

open Matrix Module

variable {K : Type*} [Field K] {V W : Type*}
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

/-- The first variation of a map, restricted to the kernel and projected to the cokernel. -/
def firstOrderMap (f g : V →ₗ[K] W) : f.ker →ₗ[K] W ⧸ f.range :=
  f.range.mkQ.comp (g.comp f.ker.subtype)

private theorem exists_rank_coordinates [FiniteDimensional K W] (f : V →ₗ[K] W) :
    ∃ (x : Fin (finrank K f.range) → V) (ell : Fin (finrank K f.range) → W →ₗ[K] K),
      ∀ i j, ell i (f (x j)) = (1 : Matrix (Fin (finrank K f.range)) _ K) i j := by
  classical
  let b := Module.finBasis K f.range
  obtain ⟨s, hs⟩ := f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict
  obtain ⟨p, hp⟩ := f.range.subtype.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr f.range.injective_subtype)
  refine ⟨fun j => s (b j), fun i => (b.coord i).comp p, ?_⟩
  intro i j
  change b.coord i (p (f (s (b j)))) = _
  have h := congrArg Subtype.val (LinearMap.congr_fun hs (b j))
  change f (s (b j)) = (b j).val at h
  rw [h, show p (b j).val = b j from LinearMap.congr_fun hp (b j)]
  simp [Matrix.one_apply, Module.Basis.coord_apply, Finsupp.single_apply, eq_comm]

private theorem rank_evaluationMatrix_le [FiniteDimensional K W]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (f : V →ₗ[K] W) (x : ι → V)
    (ell : ι → W →ₗ[K] K) :
    (of fun i j => ell i (f (x j))).rank ≤ finrank K f.range := by
  let b := Pi.basisFun K ι
  let X := b.constr K x
  let Y := LinearMap.pi ell
  have hM : LinearMap.toMatrix' (Y.comp (f.comp X)) = of fun i j => ell i (f (x j)) := by
    ext i j
    rw [LinearMap.toMatrix'_apply]
    change ell i (f (X (Pi.single j 1))) = _
    rw [← Pi.basisFun_apply, Module.Basis.constr_basis]
    rfl
  rw [← hM, Matrix.rank, ← Matrix.toLin'_apply', Matrix.toLin'_toMatrix', LinearMap.range_comp]
  exact (Submodule.finrank_map_le _ _).trans
    (Submodule.finrank_mono (LinearMap.range_comp_le_range X f))

private theorem eventually_det_fromBlocks_ne_zero [Infinite K]
    {a b : Type*} [Fintype a] [Fintype b] [DecidableEq a] [DecidableEq b]
    (A : Matrix a a K) (B : Matrix a b K) (C : Matrix b a K) :
    ∀ᶠ (t : K) in Filter.cofinite,
      (fromBlocks (1 + t • A) (t • B) (t • C) (t • (1 : Matrix b b K))).det ≠ 0 := by
  let X : Polynomial K := Polynomial.X
  let P : Matrix (a ⊕ b) (a ⊕ b) (Polynomial K) :=
    fromBlocks (1 + X • A.map Polynomial.C) (X • B.map Polynomial.C)
      (X • C.map Polynomial.C) (X • (1 : Matrix b b (Polynomial K)))
  let Q : Matrix (a ⊕ b) (a ⊕ b) (Polynomial K) :=
    fromBlocks (1 + X • A.map Polynomial.C) (X • B.map Polynomial.C) (C.map Polynomial.C) 1
  have hfactor : P = fromBlocks (1 : Matrix a a (Polynomial K)) 0 0
      (X • (1 : Matrix b b (Polynomial K))) * Q := by
    simp [P, Q, Matrix.fromBlocks_multiply, Matrix.smul_mul]
  have hzero : Q.map (Polynomial.evalRingHom 0) = fromBlocks (1 : Matrix a a K) 0 C 1 := by
    ext i j
    cases i <;> cases j <;>
      simp [Q, X, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, apply_ite]
  have hQ : Q.det ≠ 0 := by
    intro h
    have hh : Polynomial.evalRingHom (0 : K) Q.det = 1 := by
      rw [RingHom.map_det, RingHom.mapMatrix_apply, hzero, Matrix.det_fromBlocks_zero₁₂]
      simp
    rw [h, map_zero] at hh
    exact zero_ne_one hh
  have hP : P.det ≠ 0 := by
    rw [hfactor, Matrix.det_mul, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, one_mul,
      Matrix.det_smul, Matrix.det_one, mul_one]
    exact mul_ne_zero (pow_ne_zero _ Polynomial.X_ne_zero) hQ
  filter_upwards [Polynomial.eventually_eval_ne_zero_cofinite hP] with t ht
  have ht' : P.map (Polynomial.evalRingHom t) =
      fromBlocks (1 + t • A) (t • B) (t • C) (t • (1 : Matrix b b K)) := by
    ext i j
    cases i <;> cases j <;>
      simp [P, X, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, apply_ite] <;>
      first | exact mul_comm _ _ | split_ifs <;> simp_all
  rw [← ht', ← RingHom.mapMatrix_apply, ← RingHom.map_det]
  exact ht

/-- Over an infinite field the rank of a general member of a pencil is at least the
rank of the constant term plus the rank of the induced first-order map. -/
theorem eventually_rank_pencil_ge [Infinite K] [FiniteDimensional K W] (f g : V →ₗ[K] W) :
    ∀ᶠ (t : K) in Filter.cofinite,
      finrank K f.range + finrank K (firstOrderMap f g).range ≤
        finrank K (f + t • g).range := by
  classical
  let a := Fin (finrank K f.range)
  let b := Fin (finrank K (firstOrderMap f g).range)
  obtain ⟨x₀, ell₀, h₀⟩ := exists_rank_coordinates f
  obtain ⟨x₁, ell₁, h₁⟩ := exists_rank_coordinates (firstOrderMap f g)
  let x : a ⊕ b → V := Sum.elim x₀ (fun j => (x₁ j).val)
  let ell : a ⊕ b → W →ₗ[K] K := Sum.elim ell₀ (fun i => (ell₁ i).comp f.range.mkQ)
  let E (h : V →ₗ[K] W) : Matrix (a ⊕ b) (a ⊕ b) K := of fun i j => ell i (h (x j))
  have hf (j : b) : f (x₁ j).val = 0 := (x₁ j).property
  have hq (v : V) : f.range.mkQ (f v) = 0 := by
    exact (Submodule.Quotient.mk_eq_zero _).2 (LinearMap.mem_range_self f v)
  have hEf : E f = fromBlocks (1 : Matrix a a K) 0 0 (0 : Matrix b b K) := by
    ext i j
    cases i <;> cases j <;> simp [E, x, ell, h₀, hf, hq]
  have hEg : (E g).toBlocks₂₂ = 1 := by
    ext i j
    exact h₁ i j
  have hEt (t : K) : E (f + t • g) =
      fromBlocks (1 + t • (E g).toBlocks₁₁) (t • (E g).toBlocks₁₂)
        (t • (E g).toBlocks₂₁) (t • (1 : Matrix b b K)) := by
    have hh : E (f + t • g) = E f + t • E g := by
      ext i j
      simp [E, LinearMap.add_apply, LinearMap.smul_apply, Matrix.add_apply]
    rw [hh, hEf]
    conv_lhs => rw [← Matrix.fromBlocks_toBlocks (E g)]
    simp [Matrix.fromBlocks_smul, Matrix.fromBlocks_add, hEg]
  filter_upwards [eventually_det_fromBlocks_ne_zero
    (E g).toBlocks₁₁ (E g).toBlocks₁₂ (E g).toBlocks₂₁] with t ht
  have hdet : (E (f + t • g)).det ≠ 0 := by rwa [hEt]
  have hle := rank_evaluationMatrix_le (f + t • g) x ell
  change (E (f + t • g)).rank ≤ _ at hle
  rwa [Matrix.rank_of_det_ne_zero hdet, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin] at hle

/-- The remaining cokernel is bounded by the cokernel of the first-order map. -/
theorem eventually_finrank_coker_pencil_le [Infinite K] [FiniteDimensional K W]
    (f g : V →ₗ[K] W) :
    ∀ᶠ (t : K) in Filter.cofinite,
      finrank K (W ⧸ (f + t • g).range) ≤
        finrank K ((W ⧸ f.range) ⧸ (firstOrderMap f g).range) := by
  filter_upwards [eventually_rank_pencil_ge f g] with t ht
  have h₀ := f.range.finrank_quotient_add_finrank
  have h₁ := (firstOrderMap f g).range.finrank_quotient_add_finrank
  have h₂ := (f + t • g).range.finrank_quotient_add_finrank
  omega

end FrobergFour.Mixed

module

public import FrobergFour.Mixed.PfaffianGeometryGrading
public import FrobergFour.Mixed.StarInterpolation
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Lean.Elab.Tactic.Omega

/-! Linear matrices filling the initial homogeneous strand in the rectangular
block of the signed Pfaffian construction. -/

@[expose] public section

noncomputable section

namespace FrobergFourMixed.CrossBlock

open Matrix MvPolynomial Finset StarInterpolation
open scoped BigOperators

variable (K : Type*) [Field K] [CharZero K]

def nodeParameter {m : ℕ} (i : Fin m) : K := i.val

private theorem nodeParameter_injective {m : ℕ} :
    Function.Injective (nodeParameter K : Fin m → K) := by
  intro x y h
  apply Fin.ext
  exact Nat.cast_injective (R := K) h

/-- The linear column for each hyperplane is its equation times the
Vandermonde vector of its parameter. -/
def linearBase (p v : ℕ) : Matrix (Fin p) (Fin (p+v)) (Poly K (v+1)) :=
  Matrix.of fun i j =>
    C (nodeParameter K j ^ i.val) * evaluationForm v (nodeParameter K j)

omit [CharZero K] in
theorem linearBase_hasShifts (p v : ℕ) :
    MatrixHasShifts (linearBase K p v) (fun _ => 0) (fun _ => 1) := by
  intro i j
  simpa [Multipliers, linearBase, mem_homogeneousSubmodule] using
    (evaluationForm_isHomogeneous v (nodeParameter K j)).C_mul
      (nodeParameter K j ^ i.val)

private theorem vandermonde_surviving_span {v p : ℕ}
    (N : (univ : Finset (Fin (p+v))).powersetCard v)
    (w : Fin p → K) :
    ∃ x : Fin (p+v) → K,
      (∑ j, x j • (fun i : Fin p =>
         eval (nodeVector v (nodeParameter K) N.val) (linearBase K p v i j))) = w := by
  classical
  let J := (univ : Finset (Fin (p+v))) \ N.val
  have hN := (mem_powersetCard.mp N.property).2
  have hJ : J.card = p := by
    dsimp [J]
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hN]
    omega
  let e : Fin p ≃ J := (Fintype.equivFinOfCardEq ((Fintype.card_coe J).trans hJ)).symm
  let c (j : Fin p) : Fin (p+v) := (e j).val
  have hcinj : Function.Injective c := Subtype.val_injective.comp e.injective
  let B := (Matrix.vandermonde (nodeParameter K ∘ c)).transpose
  have hdet : B.det ≠ 0 := by
    rw [Matrix.det_transpose]
    exact Matrix.det_vandermonde_ne_zero_iff.mpr ((nodeParameter_injective K).comp hcinj)
  obtain ⟨y, hy⟩ := Matrix.mulVec_surjective_iff_isUnit.mpr
    ((Matrix.isUnit_iff_isUnit_det B).mpr (isUnit_iff_ne_zero.mpr hdet)) w
  let z (j : Fin (p+v)) := eval (nodeVector v (nodeParameter K) N.val)
    (evaluationForm v (nodeParameter K j))
  have hz (j : Fin p) : z (c j) ≠ 0 := by
    have hc : c j ∈ J := (e j).property
    exact fun hz => (mem_sdiff.mp hc).2
      ((eval_evaluationForm_eq_zero_iff v _ (nodeParameter_injective K) _ hN (c j)).mp hz)
  let x (j : Fin (p+v)) : K := if hj : j ∈ J then y (e.symm ⟨j,hj⟩) / z j else 0
  refine ⟨x, ?_⟩
  funext i
  simp only [Finset.sum_apply, Pi.smul_apply]
  change (∑ j, (x j) • eval (nodeVector v (nodeParameter K) N.val)
      (linearBase K p v i j)) = w i
  simp only [smul_eq_mul, linearBase, Matrix.of_apply, map_mul, eval_C]
  calc
    _ = ∑ j ∈ J, x j * (nodeParameter K j ^ i.val * z j) := by
      symm
      apply sum_subset (subset_univ _)
      intro j _ hj
      simp [x, hj]
    _ = ∑ j : Fin p, B i j * y j := by
      rw [← sum_coe_sort J, ← e.sum_comp]
      apply sum_congr rfl
      intro j _
      have hJj := (e j).property
      change x (c j) * (nodeParameter K (c j) ^ i.val * z (c j)) = _
      rw [show x (c j) = y j / z (c j) by simp [x, c, hJj]]
      change y j / z (c j) * (nodeParameter K (c j) ^ i.val * z (c j)) =
        nodeParameter K (c j) ^ i.val * y j
      field_simp [hz j]
    _ = w i := congrFun hy i

private theorem linearBase_exactDegree (p v : ℕ) (hp : 0 < p)
    (y : Fin p → Forms K (v+1) p) :
    ∃ x : Fin (p+v) → Poly K (v+1),
      (∀ j, (x j).IsHomogeneous (p-1)) ∧ (linearBase K p v).mulVec x = fun i => (y i).val := by
  classical
  let S : Finset (Fin (p+v)) := univ
  let N (j : S.powersetCard v) := j.val
  let a := nodeParameter K (m := p+v)
  let L (c : Fin (p+v)) := evaluationForm v (a c)
  let q (j : S.powersetCard v) := nodeVector v a (N j)
  let col (j : S.powersetCard v) (c : Fin (p+v)) (i : Fin p) :=
    eval (q j) (linearBase K p v i c)
  have hcard (j : S.powersetCard v) : (N j).card = v :=
    (mem_powersetCard.mp j.property).2
  have hnode (j : S.powersetCard v) (c : Fin (p+v)) :
      eval (q j) (L c) = 0 ↔ c ∈ N j :=
    eval_evaluationForm_eq_zero_iff v a (nodeParameter_injective K) _ (hcard j) c
  have hzero (j : S.powersetCard v) (c : Fin (p+v))
      (h : ¬ N j ⊆ S \ {c}) : col j c = 0 := by
    have hc : c ∈ N j := by
      by_contra hnc
      apply h
      intro k hk
      exact mem_sdiff.mpr ⟨mem_univ _, fun hkc => hnc ((mem_singleton.mp hkc) ▸ hk)⟩
    funext i
    change eval (q j) (C (a c ^ i.val) * L c) = 0
    rw [map_mul, (hnode j c).mpr hc, mul_zero]
  have hspan (j : S.powersetCard v) (w : Fin p → K) :
      ∃ x : Fin (p+v) → K, (∑ c, x c • col j c) = w :=
    vandermonde_surviving_span K j w
  obtain ⟨f, hf, _, heval⟩ := cofactor_interpolation L S N q v (fun c => {c}) col
    (fun c => evaluationForm_isHomogeneous _ _) hcard Subtype.val_injective
    (fun j c _ => hnode j c) hzero hspan (fun j i => eval (q j) (y i).val)
  have hdeg (c : Fin (p+v)) : (S \ {c}).card - v = p - 1 := by
    simp only [S, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin,
      card_singleton]
    omega
  have hf' (c) := hf c
  simp only [hdeg] at hf'
  refine ⟨f, hf', ?_⟩
  let g (i : Fin p) : Forms K (v+1) p := ⟨(linearBase K p v).mulVec f i, by
    apply IsHomogeneous.sum
    intro c _
    have hg := ((evaluationForm_isHomogeneous v (a c)).C_mul (a c ^ i.val)).mul (hf' c)
    simpa [linearBase, a, show 1+(p-1)=p by omega] using hg⟩
  have hS : S.card-v = p := by simp [S]
  let equiv := evaluateFormsEquiv v a S (by simp [S]) (nodeParameter_injective K)
  funext i
  suffices g i = y i by exact congrArg Subtype.val this
  have hcast : ∀ z : Forms K (v+1) p, MvPolynomial.IsHomogeneous z.val (S.card-v) :=
    fun z => hS.symm ▸ z.property
  have htrans : (⟨(g i).val, hcast _⟩ : Forms K (v+1) (S.card-v)) =
      ⟨(y i).val, hcast _⟩ := by
    apply equiv.injective
    funext j
    change eval (q j) ((linearBase K p v).mulVec f i) = eval (q j) (y i).val
    change eval (q j) (∑ c, linearBase K p v i c * f c) = _
    rw [map_sum]
    simpa [col, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm] using congrFun (heval j) i
  exact Subtype.ext (congrArg (fun z : Forms K (v+1) (S.card-v) => z.val) htrans)


/-- A weighted polynomial presentation that fills one strand fills all higher
strands, once the starting degree is at least every target shift. -/
theorem shiftedMatrixMap_surjective_of_le {F : Type*} [Field F]
    {I J : Type*} [Fintype I] [Fintype J] {n : ℕ}
    {M : Matrix I J (Poly F n)} {a : I → ℕ} {b : J → ℕ} {s t : ℕ}
    (hM : MatrixHasShifts M a b) (hs : ∀ i, a i ≤ s) (hst : s ≤ t)
    (hsurj : Function.Surjective (shiftedMatrixMap M a b s)) :
    Function.Surjective (shiftedMatrixMap M a b t) := by
  classical
  let R := Poly F n
  let V := LinearMap.range M.mulVecLin
  let T (i : I) := LinearMap.toSpanSingleton R (I → R) (Pi.single i 1)
  let Q (i : I) : Ideal R := V.comap (T i)
  have hQ (i : I) : hilbertFunction F n (Q i) (s - a i) = 0 := by
    apply (hilbertFunction_eq_zero_iff _ _).mpr
    intro f
    let y : ShiftedForms F n a s := fun k =>
      if h : k = i then ⟨f.val, by subst k; exact (by simpa only [Multipliers, ite_eq_left (hs i)] using f.property)⟩ else 0
    obtain ⟨z, hz⟩ := hsurj y
    change T i f.val ∈ V
    refine ⟨fun j => (z j).val, ?_⟩
    rw [← shiftedMatrixMap_val hM, hz]
    funext k
    by_cases hki : k = i <;> simp [y, T, hki]
  intro y
  have hy (i : I) : (y i).val ∈ Q i := by
    have hh := hilbertFunction_zero_of_le (Q i) (Nat.sub_le_sub_right hst (a i)) (hQ i)
    have hq : (y i).val.IsHomogeneous (t - a i) := by
      simpa [Multipliers, (hs i).trans hst, mem_homogeneousSubmodule] using (y i).property
    exact (hilbertFunction_eq_zero_iff _ _).mp hh ⟨(y i).val, hq⟩
  have hsum : (∑ i, T i (y i).val) = fun i => (y i).val := by
    funext k
    simp [T, Finset.sum_apply, Pi.single_apply, smul_eq_mul, mul_ite]
  have hrange : (fun i => (y i).val) ∈ V := hsum ▸ Submodule.sum_mem V fun i _ => hy i
  obtain ⟨z, hz⟩ := hrange
  refine ⟨fun j => projectMultiplier (b j) t (z j), ?_⟩
  funext i
  apply Subtype.ext
  rw [congrFun (shiftedMatrixMap_val hM t _) i]
  rw [Matrix.mulVecLin_apply, ← projectMultiplier_mulVec hM, ← Matrix.mulVecLin_apply, hz,
    projectMultiplier_val_eq_self]

theorem linearBase_surjective (p v t : ℕ) (ht : p ≤ t) :
    Function.Surjective
      (shiftedMatrixMap (linearBase K p v) (fun _ => 0) (fun _ => 1) t) := by
  by_cases hp : 0 < p
  · apply shiftedMatrixMap_surjective_of_le (linearBase_hasShifts K p v) (fun _ => Nat.zero_le p) ht
    intro y
    let f (i : Fin p) : Forms K (v+1) p := ⟨(y i).val, by
      simpa [Multipliers] using (y i).property⟩
    obtain ⟨x, hx, he⟩ := linearBase_exactDegree K p v hp f
    refine ⟨fun j => ⟨x j, by simpa [Multipliers, show 1 ≤ p by omega, mem_homogeneousSubmodule] using hx j⟩, ?_⟩
    funext i
    apply Subtype.ext
    rw [congrFun (shiftedMatrixMap_val (linearBase_hasShifts K p v) p _) i]
    exact congrFun he i
  · have : IsEmpty (Fin p) := by
      have e : p = 0 := by omega
      subst p
      infer_instance
    intro y
    exact ⟨0, Subsingleton.elim _ _⟩


/-- With all column shifts one and row shifts zero or one, split off a unit
pivot for every shift-one row. Interpolation supplies the remaining block. -/
theorem exists_shiftedLinearBase {I J : Type*} [Fintype I] [Fintype J]
    (v t : ℕ) (a : I → ℕ) (ha : ∀ i, a i ≤ 1)
    (hcard : Fintype.card J = Fintype.card I + v)
    (ht : Fintype.card J ≤ t + (∑ i, a i) + v) :
    ∃ M : Matrix I J (Poly K (v+1)),
      MatrixHasShifts M a (fun _ => 1) ∧
        Function.Surjective (shiftedMatrixMap M a (fun _ => 1) t) := by
  classical
  let P := {i : I // a i = 0}
  let Q := {i : I // a i ≠ 0}
  let p := Fintype.card P
  let e₁ : Fin p ≃ P := (Fintype.equivFin P).symm
  let e : Fin p ⊕ Q ≃ I := (Equiv.sumCongr e₁ (Equiv.refl Q)).trans
    (Equiv.sumCompl (fun i : I => a i = 0))
  have h₁ (i : Fin p) : a (e (Sum.inl i)) = 0 := (e₁ i).property
  have h₂ (i : Q) : a (e (Sum.inr i)) = 1 := by
    have h : a i.val ≠ 0 := i.property
    have h' := ha i.val
    change a i.val = 1
    omega
  have hI : Fintype.card I = p + Fintype.card Q := by
    rw [← Fintype.card_congr e, Fintype.card_sum, Fintype.card_fin]
  have hsum : (∑ i, a i) = Fintype.card Q := by
    rw [← e.sum_comp, Fintype.sum_sum_type]
    simp [h₁, h₂]
  have hp : p ≤ t := by rw [hcard, hI, hsum] at ht; omega
  have hj : Fintype.card J = Fintype.card (Fin (p+v) ⊕ Q) := by
    rw [hcard, hI, Fintype.card_sum, Fintype.card_fin]
    omega
  let e' : J ≃ (Fin (p+v) ⊕ Q) := Fintype.equivOfCardEq hj
  let D : Matrix (Fin p ⊕ Q) (Fin (p+v) ⊕ Q) (Poly K (v+1)) :=
    Matrix.fromBlocks (linearBase K p v) 0 0 1
  let M := D.submatrix e.symm e'
  have hD : MatrixHasShifts D (Sum.elim (fun _ => 0) (fun _ => 1)) (fun _ => 1) := by
    intro i j
    cases i with
    | inl i =>
      cases j with
      | inl j => exact linearBase_hasShifts K p v i j
      | inr j => exact Submodule.zero_mem _
    | inr i =>
      cases j with
      | inl j => exact Submodule.zero_mem _
      | inr j =>
        change (1 : Matrix Q Q (Poly K (v+1))) i j ∈ Multipliers K (v+1) 1 1
        rw [Matrix.one_apply]
        split
        · rw [Multipliers, ite_eq_left (le_refl 1), Nat.sub_self, mem_homogeneousSubmodule]
          exact isHomogeneous_one (Fin (v+1)) K
        · exact Submodule.zero_mem _
  have ha' (i : I) : Sum.elim (fun _ : Fin p => 0) (fun _ : Q => 1) (e.symm i) = a i := by
    obtain ⟨j, rfl⟩ := e.surjective i
    rw [e.symm_apply_apply]
    cases j with
    | inl k => exact (h₁ k).symm
    | inr k => exact (h₂ k).symm
  have hM : MatrixHasShifts M a (fun _ => 1) := by
    intro i j
    simpa only [M, Matrix.submatrix_apply, ha'] using hD (e.symm i) (e' j)
  refine ⟨M, hM, ?_⟩
  intro y
  let y₀ (i : Fin p) : Multipliers K (v+1) 0 t := ⟨(y (e (Sum.inl i))).val, by
    simpa only [h₁] using (y (e (Sum.inl i))).property⟩
  let y₁ (i : Q) : Multipliers K (v+1) 1 t := ⟨(y (e (Sum.inr i))).val, by
    simpa only [h₂] using (y (e (Sum.inr i))).property⟩
  obtain ⟨u, hu⟩ := linearBase_surjective K p v t hp y₀
  let z := Sum.elim u y₁
  refine ⟨z ∘ e', ?_⟩
  have hmul : (linearBase K p v).mulVec (fun j => (u j).val) = fun i => (y₀ i).val := by
    rw [← Matrix.mulVecLin_apply, ← shiftedMatrixMap_val (linearBase_hasShifts K p v) t, hu]
  funext i
  apply Subtype.ext
  rw [congrFun (shiftedMatrixMap_val hM t _) i, Matrix.mulVecLin_apply]
  change (D.submatrix e.symm e').mulVec (fun j => (z (e' j)).val) i = (y i).val
  rw [Matrix.submatrix_mulVec_equiv]
  have hcomp : (fun j => (z (e' j)).val) ∘ e'.symm = fun j => (z j).val := by
    funext j
    simp
  rw [hcomp]
  change (D.mulVec (fun j => (z j).val)) (e.symm i) = (y i).val
  obtain ⟨i, rfl⟩ := e.surjective i
  rw [e.symm_apply_apply]
  unfold D
  rw [Matrix.fromBlocks_mulVec]
  cases i with
  | inl i =>
    simp only [Sum.elim_inl, Matrix.zero_mulVec, add_zero]
    exact congrFun hmul i
  | inr i =>
    simp only [Sum.elim_inr, Matrix.zero_mulVec, Matrix.one_mulVec, zero_add]
    rfl

end FrobergFourMixed.CrossBlock

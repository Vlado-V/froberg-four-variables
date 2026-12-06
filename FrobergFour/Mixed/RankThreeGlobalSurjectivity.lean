module

public import FrobergFour.Mixed.CrossGeneration
public import FrobergFour.Mixed.ProjectedAugmentation
import FrobergFour.Mixed.Reflection
import Mathlib.Data.Fintype.Order
import Lean.Elab.Tactic.Omega

/-! Global section surjectivity for the split-bundle presentation. -/

@[expose] public section

noncomputable section

namespace FrobergFourMixed.RankThree

open Matrix MvPolynomial
open scoped BigOperators

private theorem shift_diff_eq (N M x y : ℕ) (hNM : M ≤ N) (hx : x ≤ M) (hy : y ≤ M) :
    Multipliers ℚ 4 (N-x) (N-y) = Multipliers ℚ 4 (M-x) (M-y) := by
  unfold Multipliers
  have hs : (N-x ≤ N-y) ↔ (M-x ≤ M-y) := by omega
  have hd : N-y-(N-x) = M-y-(M-x) := by omega
  simp only [hs, hd]

private theorem shift_degree_eq (N M x q : ℕ) (hNM : M ≤ N) (hx : x ≤ M)
    (hq : N-M ≤ q) :
    Multipliers ℚ 4 (N-x) q = Multipliers ℚ 4 (M-x) (q-(N-M)) := by
  unfold Multipliers
  have hs : (N-x ≤ q) ↔ (M-x ≤ q-(N-M)) := by omega
  have hd : q-(N-x) = q-(N-M)-(M-x) := by omega
  simp only [hs, hd]

/-- A choice of matrix with the prescribed entry degrees and with surjective
map on all global sections of the indicated split bundles. -/
theorem presentation_exists_surjective_in_degree (b N q : ℕ)
    (e : Fin (b+3) → ℕ) (s : Fin b → ℕ) (hq : N ≤ q+3)
    (he : Monotone e) (heN : ∀ i, e i ≤ N)
    (hsN : ∀ i, s i ≤ N) (hspread : ∀ i j, s i ≤ s j+1)
    (hdom : ∀ j, e ⟨j.val+3, by omega⟩ ≤ s j)
    (hsum : (∑ i, e i) = (∑ j, s j)+2*N) :
    ∃ A : Matrix (Fin b) (Fin (b+3)) (Poly ℚ 4),
      MatrixHasShifts A (fun j => N-s j) (fun i => N-e i) ∧
      Function.Surjective (shiftedMatrixMap A (fun j => N-s j) (fun i => N-e i) q) := by
  induction b with
  | zero =>
    refine ⟨0, fun i => Fin.elim0 i, ?_⟩
    intro y
    exact ⟨0, funext fun i => Fin.elim0 i⟩
  | succ b ih =>
    let jLast := Fin.last b
    let iLast : Fin (b+1+3) := Fin.last (b+3)
    have hlast : e iLast ≤ s jLast := hdom jLast
    obtain ⟨jMax, hmax⟩ := Finite.exists_max s
    let M := s jMax
    have hMN : M ≤ N := hsN jMax
    have heM (i) : e i ≤ M := ((he (Fin.le_last i)).trans hlast).trans (hmax jLast)
    by_cases hdeg : N-M ≤ q
    swap
    · have hzero (j : Fin (b+1)) : ¬ N-s j ≤ q := by
        have := hmax j
        change s j ≤ M at this
        omega
      refine ⟨0, fun j i => Submodule.zero_mem _, ?_⟩
      intro y
      refine ⟨0, ?_⟩
      rw [map_zero]
      funext j
      apply Subtype.ext
      change (0 : Poly ℚ 4) = (y j).val
      have hy : (y j).val = 0 := by simpa [Multipliers, hzero j] using (y j).property
      exact hy.symm
    by_cases hnear : e iLast = M
    · have hsame : e iLast = s jLast := le_antisymm hlast (by rw [hnear]; exact hmax _)
      let e₀ (i : Fin (b+3)) := e i.castSucc
      let s₀ (j : Fin b) := s j.castSucc
      have hsum₀ : (∑ i, e₀ i) = (∑ j, s₀ j)+2*N := by
        rw [Fin.sum_univ_castSucc e, Fin.sum_univ_castSucc s] at hsum
        change (∑ i, e₀ i) + e iLast = (∑ j, s₀ j) + s jLast + 2*N at hsum
        omega
      obtain ⟨A₀, hA₀, honto₀⟩ := ih e₀ s₀ (fun i j hij => he hij)
        (fun i => heN _) (fun j => hsN _) (fun i j => hspread _ _)
        (fun j => hdom j.castSucc) hsum₀
      let A : Matrix (Fin (b+1)) (Fin (b+1+3)) (Poly ℚ 4) :=
        fun j i => Fin.lastCases (Fin.lastCases 1 (fun _ => 0) i)
          (fun j' => Fin.lastCases 0 (A₀ j') i) j
      have hA : MatrixHasShifts A (fun j => N-s j) (fun i => N-e i) := by
        intro j i
        induction j using Fin.lastCases with
        | last =>
          induction i using Fin.lastCases with
          | last =>
            have hunit : (1 : Poly ℚ 4) ∈ Multipliers ℚ 4 (N - s jLast) (N - e iLast) := by
              rw [hsame, Multipliers, ite_eq_left le_rfl, Nat.sub_self]
              exact isHomogeneous_one _ _
            simpa [A, jLast, iLast] using hunit
          | cast i =>
            simp [A]
        | cast j =>
          induction i using Fin.lastCases with
          | last =>
            simp [A]
          | cast i => simpa [A, e₀, s₀] using hA₀ j i
      refine ⟨A, hA, ?_⟩
      intro y
      let y₀ : ShiftedForms ℚ 4 (fun j => N-s₀ j) q := fun j => y j.castSucc
      obtain ⟨x₀, hx₀⟩ := honto₀ y₀
      let xLast : Multipliers ℚ 4 (N-e iLast) q :=
        ⟨(y jLast).val, by rw [hsame]; exact (y jLast).property⟩
      let x : ShiftedForms ℚ 4 (fun i => N-e i) q :=
        fun i => Fin.lastCases xLast x₀ i
      refine ⟨x, ?_⟩
      funext j
      apply Subtype.ext
      rw [congrFun (shiftedMatrixMap_val hA q x) j, Matrix.mulVecLin_apply, Matrix.mulVec,
        dotProduct, Fin.sum_univ_castSucc]
      induction j using Fin.lastCases with
      | last =>
        simp [A, x, xLast, jLast]
      | cast j =>
        have hm := congrFun (shiftedMatrixMap_val hA₀ q x₀) j
        rw [hx₀, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct] at hm
        simpa [A, x, y₀] using hm.symm
    · let a (j : Fin (b+1)) := M-s j
      let v (i : Fin (b+1+3)) := M-e i
      have ha₁ (j) : a j ≤ 1 := Nat.sub_le_iff_le_add.mpr (by simpa [Nat.add_comm, M] using hspread jMax j)
      have ha₀ : ∃ j, a j = 0 := ⟨jMax, Nat.sub_self M⟩
      have hv₁ (i) : 1 ≤ v i := by
        have he' : e i ≤ e iLast := he (Fin.le_last _)
        have h' := heM iLast
        dsimp [v]
        omega
      have htotalV : (∑ i, v i) + ∑ i, e i = (b+1+3)*M := by
        rw [← Finset.sum_add_distrib]
        calc
          _ = ∑ _i : Fin (b+1+3), M := Finset.sum_congr rfl fun i _ =>
            Nat.sub_add_cancel (heM i)
          _ = _ := by simp
      have htotalA : (∑ j, a j) + ∑ j, s j = (b+1)*M := by
        rw [← Finset.sum_add_distrib]
        calc
          _ = ∑ _j : Fin (b+1), M := Finset.sum_congr rfl fun j _ =>
            Nat.sub_add_cancel (hmax j)
          _ = _ := by simp
      let q' := q-(N-M)
      have hbudget : (∑ i, v i) ≤ q' + (∑ j, a j) + (4-1) := by
        rw [Nat.add_mul (b+1) 3 M] at htotalV
        dsimp [q']
        omega
      obtain ⟨A, hA, honto⟩ := CrossBlock.generates_of_weights a ha₁ ha₀
        4 q' v (by decide) (by simp) hv₁ hbudget
      have hAS : MatrixHasShifts A (fun j => N-s j) (fun i => N-e i) := by
        intro j i
        change A j i ∈ Multipliers ℚ 4 (N-s j) (N-e i)
        rw [shift_diff_eq N M (s j) (e i) hMN (hmax j) (heM i)]
        exact hA j i
      refine ⟨A, hAS, ?_⟩
      intro y
      let y₀ : ShiftedForms ℚ 4 a q' := fun j =>
        ⟨(y j).val, by
          change (y j).val ∈ Multipliers ℚ 4 (M-s j) (q-(N-M))
          rw [← shift_degree_eq N M _ _ hMN (hmax j) hdeg]
          exact (y j).property⟩
      obtain ⟨x₀, hx⟩ := honto y₀
      let x : ShiftedForms ℚ 4 (fun i => N-e i) q := fun i =>
        ⟨(x₀ i).val, by
          change (x₀ i).val ∈ Multipliers ℚ 4 (N-e i) q
          rw [shift_degree_eq N M _ _ hMN (heM i) hdeg]
          exact (x₀ i).property⟩
      refine ⟨x, funext fun j => Subtype.ext ?_⟩
      rw [congrFun (shiftedMatrixMap_val hAS q x) j,
        show (fun i => (x i).val) = (fun i => (x₀ i).val) from rfl,
        ← congrFun (shiftedMatrixMap_val hA q' x₀) j, hx]

/-- The generic matrix is onto on global sections. A single rational full-rank
specialization proves full rank over the field of independent coefficients. -/
theorem presentation_generic_surjective (b N : ℕ) (e : Fin (b+3) → ℕ) (s : Fin b → ℕ)
    (he : Monotone e) (heN : ∀ i, e i ≤ N)
    (hsN : ∀ i, s i ≤ N) (hspread : ∀ i j, s i ≤ s j+1)
    (hdom : ∀ j, e ⟨j.val+3, by omega⟩ ≤ s j)
    (hsum : (∑ i, e i) = (∑ j, s j)+2*N) :
    let a := fun j => N-s j
    let v := fun i => N-e i
    let R := MvPolynomial (CrossBlock.CrossCoeffIndex 4 a v) ℚ
    let A := (CrossBlock.universalCross 4 a v).map
      (MvPolynomial.map (algebraMap R (FractionRing R)))
    Function.Surjective (shiftedMatrixMap A a v N) := by
  dsimp only
  let a := fun j => N-s j
  let v := fun i => N-e i
  let R := MvPolynomial (CrossBlock.CrossCoeffIndex 4 a v) ℚ
  let F := FractionRing R
  obtain ⟨A, hA, hsurj⟩ :=
    presentation_exists_surjective_in_degree b N N e s (by omega) he heN hsN hspread hdom hsum
  obtain ⟨x, hx⟩ := CrossBlock.universalCross_specializes (algebraMap ℚ ℚ) A hA
  exact shiftedSurjective_of_specialization (F := F) (CrossBlock.universalCross 4 a v) a v
    (algebraMap ℚ ℚ) x N (CrossBlock.universalCross_map_hasShifts a v _)
    (CrossBlock.universalCross_map_hasShifts a v _) (by rwa [hx])

/-- The row map is also onto after adjoining independent section and variation
coefficients to the matrix coefficient field. -/
theorem presentation_surjective_of_injective_in_degree {F : Type*} [Field F]
    (b N q : ℕ) (e : Fin (b+3) → ℕ) (s : Fin b → ℕ) (hq : N ≤ q+3)
    (he : Monotone e) (heN : ∀ i, e i ≤ N)
    (hsN : ∀ i, s i ≤ N) (hspread : ∀ i j, s i ≤ s j+1)
    (hdom : ∀ j, e ⟨j.val+3, by omega⟩ ≤ s j)
    (hsum : (∑ i, e i) = (∑ j, s j)+2*N)
    (φ : MvPolynomial (CrossBlock.CrossCoeffIndex 4 (fun j => N-s j) (fun i => N-e i)) ℚ →+* F)
    (hφ : Function.Injective φ) :
    Function.Surjective (shiftedMatrixMap
      ((CrossBlock.universalCross 4 (fun j => N-s j) (fun i => N-e i)).map (MvPolynomial.map φ))
      (fun j => N-s j) (fun i => N-e i) q) := by
  let a := fun j => N-s j
  let v := fun i => N-e i
  obtain ⟨A, hA, hsurj⟩ :=
    presentation_exists_surjective_in_degree b N q e s hq he heN hsN hspread hdom hsum
  obtain ⟨x, hx⟩ := CrossBlock.universalCross_specializes (algebraMap ℚ ℚ) A hA
  exact shiftedSurjective_of_injective_coefficient_map (CrossBlock.universalCross 4 a v) a v q
    (algebraMap ℚ ℚ) x φ hφ (CrossBlock.universalCross_map_hasShifts a v _)
    (CrossBlock.universalCross_map_hasShifts a v _) (by rwa [hx])

/-- The row map is also onto after adjoining independent section and variation
coefficients to the matrix coefficient field. -/
theorem presentation_surjective_of_injective {F : Type*} [Field F]
    (b N : ℕ) (e : Fin (b+3) → ℕ) (s : Fin b → ℕ)
    (he : Monotone e) (heN : ∀ i, e i ≤ N)
    (hsN : ∀ i, s i ≤ N) (hspread : ∀ i j, s i ≤ s j+1)
    (hdom : ∀ j, e ⟨j.val+3, by omega⟩ ≤ s j)
    (hsum : (∑ i, e i) = (∑ j, s j)+2*N)
    (φ : MvPolynomial (CrossBlock.CrossCoeffIndex 4 (fun j => N-s j) (fun i => N-e i)) ℚ →+* F)
    (hφ : Function.Injective φ) :
    Function.Surjective (shiftedMatrixMap
      ((CrossBlock.universalCross 4 (fun j => N-s j) (fun i => N-e i)).map (MvPolynomial.map φ))
      (fun j => N-s j) (fun i => N-e i) N) :=
  presentation_surjective_of_injective_in_degree b N N e s (by omega) he heN hsN
    hspread hdom hsum φ hφ

/-- A full space of global sections yields a split surjection on a chart where
a linear form is set to one. -/
theorem presentation_chart_split {K R I J : Type*} [Field K] [CommRing R]
    [Fintype I] [DecidableEq I] [Fintype J] {n q : ℕ} {a : I → ℕ} {b : J → ℕ}
    {A : Matrix I J (Poly K n)} (hA : MatrixHasShifts A a b)
    (honto : Function.Surjective (shiftedMatrixMap A a b q)) (hrow : ∀ i, a i ≤ q)
    (l : Forms K n 1) (φ : Poly K n →+* R) (hl : φ l.val = 1) :
    ∃ B : Matrix J I R, A.map φ * B = 1 := by
  classical
  let y (k i : I) : Multipliers K n (a i) q :=
    if i = k then ⟨l.val ^ (q-a i), by
      rw [Multipliers, ite_eq_left (hrow i)]
      simpa using l.property.pow (q-a i)⟩ else 0
  choose x hx using fun k => honto (y k)
  let B : Matrix J I R := fun j i => φ ((x i j).val)
  refine ⟨B, ?_⟩
  ext i k
  have hroweq := congrFun (shiftedMatrixMap_val hA q (x k)) i
  rw [hx, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct] at hroweq
  rw [Matrix.mul_apply, Matrix.one_apply]
  change (∑ j, φ (A i j) * φ ((x k j).val)) = _
  simp_rw [← map_mul, ← map_sum, ← hroweq]
  by_cases h : i = k
  · simp [y, h, hl]
  · simp [y, h]

/-- Removing a common twist from the presentation preserves the action on
the corresponding homogeneous pieces. -/
theorem presentation_surjective_add_shift {K I J : Type*} [Field K] [Fintype J]
    {n q k : ℕ} {a : I → ℕ} {b : J → ℕ}
    {A : Matrix I J (Poly K n)} (hA : MatrixHasShifts A a b)
    (honto : Function.Surjective (shiftedMatrixMap A a b q)) :
    Function.Surjective (shiftedMatrixMap A (fun i => a i+k) (fun j => b j+k) (q+k)) := by
  have hAsh : MatrixHasShifts A (fun i => a i+k) (fun j => b j+k) := by
    intro i j
    exact (multipliers_shift (K := K) (n := n) (a i) (b j) k).symm ▸ hA i j
  intro y
  let y₀ : ShiftedForms K n a q := fun i =>
    ⟨(y i).val, (multipliers_shift (K := K) (n := n) (a i) q k) ▸ (y i).property⟩
  obtain ⟨x₀, hx⟩ := honto y₀
  let x : ShiftedForms K n (fun j => b j+k) (q+k) := fun j =>
    ⟨(x₀ j).val, (multipliers_shift (K := K) (n := n) (b j) q k).symm ▸ (x₀ j).property⟩
  refine ⟨x, funext fun i => Subtype.ext ?_⟩
  rw [congrFun (shiftedMatrixMap_val hAsh (q+k) x) i,
    show (fun j => (x j).val) = (fun j => (x₀ j).val) from rfl,
    ← congrFun (shiftedMatrixMap_val hA q x₀) i, hx]

/-- The transpose uses the original degrees as the shifts in the dual presentation. -/
theorem presentation_transpose_hasShifts {K I J : Type*} [Field K]
    {n N : ℕ} {e : J → ℕ} {s : I → ℕ} {A : Matrix I J (Poly K n)}
    (he : ∀ i, e i ≤ N) (hs : ∀ j, s j ≤ N)
    (hA : MatrixHasShifts A (fun j => N-s j) (fun i => N-e i)) :
    MatrixHasShifts A.transpose e s := by
  intro i j
  have h := hA j i
  change A j i ∈ Multipliers K n (N-s j) (N-e i) at h
  change A j i ∈ Multipliers K n (e i) (s j)
  have he' := he i
  have hs' := hs j
  by_cases hdeg : e i ≤ s j
  · have hab : N-s j ≤ N-e i := by omega
    have hdiff : N-e i-(N-s j) = s j-e i := by omega
    simpa only [Multipliers, ite_eq_left hab, hdiff, ite_eq_left hdeg] using h
  · have hab : ¬ N-s j ≤ N-e i := by omega
    simpa only [Multipliers, ite_eq_right hab, ite_eq_right hdeg] using h

end FrobergFourMixed.RankThree

module

public import FrobergFour.Mixed.OddPlaneSpecialization
public import FrobergFour.Mixed.PfaffianCoordinateColon
public import FrobergFour.Mixed.ShiftedMatrixCoefficients
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-! Exactness of the odd Pfaffian relation map by lifting its plane
section, and the resulting surjectivity of the actual augmented matrix. -/

@[expose] public section

noncomputable section

namespace FrobergFourMixed

open MvPolynomial Matrix
open FrobergFour.Pfaffian FrobergFour.PfaffianHomotopy FrobergFour.PfaffianResolution
open OddPlaneSpecialization
open scoped BigOperators

variable {K : Type*} [Field K] [CharZero K] {d : ℕ}

omit [CharZero K] in
private theorem homogeneous_mulVec {I J : Type*} [Fintype J] {n : ℕ}
    (A : Matrix I J (Poly K n)) (e : J → ℕ)
    (hA : ∀ i j, (A i j).IsHomogeneous (e j)) (q : ℕ)
    (z : ShiftedForms K n e q) (i : I) :
    (A.mulVec (fun j => (z j).val) i).IsHomogeneous q := by
  apply IsHomogeneous.sum
  intro j _
  exact (multiplyForm (⟨A i j, hA i j⟩ : Forms K n (e j)) (z j)).property

private theorem restrict_relation_with_homogeneous_lift
    (A : Matrix (OddPfaffianIndex d) (OddPfaffianIndex d) (Poly K 4))
    (hA : ∀ i j, A i j = -A j i) (hlinear : ∀ i j, (A i j).IsHomogeneous 1)
    (hex : let B := A.map (coordinateSection (K := K) 3)
      Function.Exact B.mulVecLin
        (rowMap (Poly K 3) (signedMaximalPfaffians (Poly K 3) d B)))
    (q : ℕ) (y : OddPfaffianIndex d → Poly K 4)
    (hy : ∀ i, (y i).IsHomogeneous q)
    (hyrel : rowMap (Poly K 4) (signedMaximalPfaffians (Poly K 4) d A) y = 0) :
    ∃ (z : ShiftedForms K 4 (fun _ : OddPfaffianIndex d => 1) q)
      (r : ShiftedForms K 4 (fun _ : OddPfaffianIndex d => 1) q),
      (∀ i, y i - A.mulVec (fun j => (z j).val) i = X 0 * (r i).val) ∧
      rowMap (Poly K 4) (signedMaximalPfaffians (Poly K 4) d A) (fun j => (r j).val) = 0 := by
  classical
  let φ := (coordinateSection (K := K) 3).toRingHom
  let B := A.map φ
  let P := signedMaximalPfaffians (Poly K 4) d A
  let Pb := signedMaximalPfaffians (Poly K 3) d B
  have hP (i) : φ (P i) = Pb i := map_signedMaximalPfaffians _ φ d A hA i
  have hyb : rowMap (Poly K 3) Pb (φ ∘ y) = 0 := by
    have hz := congrArg φ hyrel
    change φ (∑ i, P i * y i) = φ 0 at hz
    simpa only [rowMap_apply, dotProduct, Function.comp_apply, map_sum, map_mul, hP, map_zero]
      using hz
  obtain ⟨w, hw⟩ := (hex (φ ∘ y)).mp hyb
  change B.mulVec w = φ ∘ y at hw
  let w' (i : OddPfaffianIndex d) := projectMultiplier 1 q (w i)
  have hBs : MatrixHasShifts B (fun _ => 0) (fun _ => 1) := by
    intro i j
    change φ (A i j) ∈ Multipliers K 3 0 1
    simpa [Multipliers, φ] using coordinateSection_isHomogeneous 3 (hlinear i j)
  have hw' (i) : B.mulVec (fun j => (w' j).val) i = φ (y i) := by
    rw [← projectMultiplier_mulVec hBs q w i, congrFun hw i]
    exact projectMultiplier_val_eq_self
      (⟨φ (y i), by simpa [Multipliers, φ] using coordinateSection_isHomogeneous 3 (hy i)⟩ :
        Multipliers K 3 0 q)
  let z (i : OddPfaffianIndex d) : Multipliers K 4 1 q :=
    ⟨rename Fin.succ (w' i).val, by
      by_cases hq : 1 ≤ q
      · have hw'i : (w' i).val.IsHomogeneous (q - 1) := by
          simpa [Multipliers, hq] using (w' i).property
        simpa [Multipliers, hq] using hw'i.rename_isHomogeneous (f := Fin.succ)
      · have hw'i : (w' i).val = 0 := by simpa [Multipliers, hq] using (w' i).property
        simp [Multipliers, hq, hw'i]⟩
  let u (i : OddPfaffianIndex d) : Poly K 4 := y i - A.mulVec (fun j => (z j).val) i
  have huzero (i) : φ (u i) = 0 := by
    have hz : φ ∘ (fun j => (z j).val) = fun j => (w' j).val :=
      funext fun j => coordinateSection_rename 3 (w' j).val
    change φ (y i - A.mulVec (fun j => (z j).val) i) = 0
    rw [map_sub, RingHom.map_mulVec, hz]
    exact sub_eq_zero.mpr (hw' i).symm
  have huhom (i) : (u i).IsHomogeneous q :=
    (hy i).sub (homogeneous_mulVec A (fun _ => 1) hlinear q z i)
  have hu_dvd (i) : ∃ g, u i = X 0 * g := (coordinateSection_eq_zero_iff 3).mp (huzero i)
  choose g hg using hu_dvd
  let r (i : OddPfaffianIndex d) := projectMultiplier 1 q (g i)
  have hdiv (i) : u i = X 0 * (r i).val := by
    have h := congrArg (homogeneousComponent q) (hg i)
    let L : Forms K 4 1 := ⟨X 0, isHomogeneous_X K 0⟩
    rw [homogeneousComponent_eq_self (huhom i),
      show (X 0 : Poly K 4) = L.val from rfl,
      homogeneousComponent_mul_project L] at h
    exact h
  refine ⟨z, r, hdiv, ?_⟩
  have hrel : rowMap (Poly K 4) P u = 0 := by
    have ha := LinearMap.congr_fun (rowMap_comp_matrix (Poly K 4) d A hA)
      (fun j => (z j).val)
    change rowMap (Poly K 4) P (A.mulVec (fun j => (z j).val)) = 0 at ha
    change rowMap (Poly K 4) P (y - A.mulVec (fun j => (z j).val)) = 0
    rw [map_sub, hyrel, ha, sub_self]
  have hu : u = (X 0 : Poly K 4) • (fun j => (r j).val) := funext hdiv
  rw [hu, map_smul, smul_eq_mul] at hrel
  exact (mul_eq_zero.mp hrel).resolve_left (X_ne_zero _)

/-- A homogeneous Pfaffian relation is in the image of its linear
alternating matrix whenever its coordinate section has an exact
presentation. The argument lowers the cofactor degree after each lift. -/
theorem odd_pfaffian_relation_lift_of_plane_exact
    (A : Matrix (OddPfaffianIndex d) (OddPfaffianIndex d) (Poly K 4))
    (hA : ∀ i j, A i j = -A j i) (hlinear : ∀ i j, (A i j).IsHomogeneous 1)
    (hex : let B := A.map (coordinateSection (K := K) 3)
      Function.Exact B.mulVecLin
        (rowMap (Poly K 3) (signedMaximalPfaffians (Poly K 3) d B)))
    (q : ℕ) (y : OddPfaffianIndex d → Poly K 4)
    (hy : ∀ i, (y i).IsHomogeneous q)
    (hyrel : rowMap (Poly K 4) (signedMaximalPfaffians (Poly K 4) d A) y = 0) :
    ∃ z : ShiftedForms K 4 (fun _ : OddPfaffianIndex d => 1) q,
      A.mulVec (fun j => (z j).val) = y := by
  induction q generalizing y with
  | zero =>
    obtain ⟨z, r, h, _⟩ := restrict_relation_with_homogeneous_lift A hA hlinear hex 0 y hy hyrel
    have hz (i) : (r i).val = 0 := by simpa [Multipliers] using (r i).property
    refine ⟨z, funext fun i => ?_⟩
    have hh := h i
    rw [hz, mul_zero] at hh
    exact (sub_eq_zero.mp hh).symm
  | succ q ih =>
    obtain ⟨z, r, h, hr⟩ := restrict_relation_with_homogeneous_lift A hA hlinear hex
      (q + 1) y hy hyrel
    have hrr (i) : (r i).val.IsHomogeneous q := by simpa [Multipliers] using (r i).property
    obtain ⟨x, hx⟩ := ih (fun i => (r i).val) hrr hr
    let x' (i : OddPfaffianIndex d) : Multipliers K 4 1 (q + 1) :=
      ⟨X 0 * (x i).val, by
        by_cases hq : 1 ≤ q
        · have hxi : (x i).val.IsHomogeneous (q - 1) := by
            simpa [Multipliers, hq] using (x i).property
          have hprod := (isHomogeneous_X K (0 : Fin 4)).mul hxi
          simpa [Multipliers, Nat.add_sub_of_le hq] using hprod
        · have hxi : (x i).val = 0 := by simpa [Multipliers, hq] using (x i).property
          simp [hxi]⟩
    refine ⟨fun i => z i + x' i, ?_⟩
    change A.mulVec ((fun i => (z i).val) + (X 0 : Poly K 4) • (fun i => (x i).val)) = y
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, hx]
    funext i
    change A.mulVec (fun j => (z j).val) i + X 0 * (r i).val = y i
    rw [← h i]
    abel

/-- The actual six combination columns of the odd augmentation. -/
def oddExtraColumns
    (c : Fin 6 → OddPfaffianIndex d → K) (e : Fin 6 → ℕ)
    (F : Fin 6 → ℕ → Forms K 4 1) :
    Matrix (OddPfaffianIndex d) (Fin 6) (Poly K 4) :=
  fun i j => C (c j i) * ∏ k ∈ Finset.range (e j), (F j k).val

/-- The actual alternating block and six augmented columns. -/
def oddAugmentedMatrix
    (A : Matrix (OddPfaffianIndex d) (OddPfaffianIndex d) (Poly K 4))
    (c : Fin 6 → OddPfaffianIndex d → K) (e : Fin 6 → ℕ)
    (F : Fin 6 → ℕ → Forms K 4 1) :
    Matrix (OddPfaffianIndex d) (OddPfaffianIndex d ⊕ Fin 6) (Poly K 4) :=
  fun i => Sum.elim (A i) (oddExtraColumns c e F i)

omit [CharZero K] in
theorem oddExtraColumns_homogeneous
    (c : Fin 6 → OddPfaffianIndex d → K) (e : Fin 6 → ℕ)
    (F : Fin 6 → ℕ → Forms K 4 1) (i j) :
    (oddExtraColumns c e F i j).IsHomogeneous (e j) := by
  apply IsHomogeneous.C_mul
  simpa using IsHomogeneous.prod (Finset.range (e j)) (fun k => (F j k).val)
    (fun _ => 1) (fun k _ => (F j k).property)

omit [CharZero K] in
theorem oddAugmentedMatrix_hasShifts
    (A : Matrix (OddPfaffianIndex d) (OddPfaffianIndex d) (Poly K 4))
    (hlinear : ∀ i j, (A i j).IsHomogeneous 1)
    (c : Fin 6 → OddPfaffianIndex d → K) (e : Fin 6 → ℕ)
    (F : Fin 6 → ℕ → Forms K 4 1) :
    MatrixHasShifts (oddAugmentedMatrix A c e F) (fun _ => 0) (Sum.elim (fun _ => 1) e) := by
  intro i j
  cases j with
  | inl k => simpa [oddAugmentedMatrix, Multipliers] using hlinear i k
  | inr k => simpa [oddAugmentedMatrix, Multipliers] using oddExtraColumns_homogeneous c e F i k

/-- Degree generation by the six factored rows gives surjectivity of the
literal augmented matrix. The only needed exactness hypothesis is on the
coordinate section of the alternating block. -/
theorem odd_augmentation_surjective_of_generation
    (A : Matrix (OddPfaffianIndex d) (OddPfaffianIndex d) (Poly K 4))
    (hA : ∀ i j, A i j = -A j i) (hlinear : ∀ i j, (A i j).IsHomogeneous 1)
    (hex : let B := A.map (coordinateSection (K := K) 3)
      Function.Exact B.mulVecLin
        (rowMap (Poly K 3) (signedMaximalPfaffians (Poly K 3) d B)))
    (c : Fin 6 → OddPfaffianIndex d → K) (e : Fin 6 → ℕ)
    (F : Fin 6 → ℕ → Forms K 4 1) (q : ℕ)
    (hgen : ∀ f : Forms K 4 (d + q),
      f.val ∈ maximalPfaffianIdeal (Poly K 4) d A →
      f.val ∈ Ideal.span (Set.range (factoredPfaffianRow A c e F))) :
    Function.Surjective (shiftedMatrixMap (oddAugmentedMatrix A c e F)
      (fun _ => 0) (Sum.elim (fun _ => 1) e) q) := by
  intro y
  let P := signedMaximalPfaffians (Poly K 4) d A
  let G := factoredPfaffianRow A c e F
  have hG (i : Fin 6) : (G i).IsHomogeneous (d + e i) :=
    factoredPfaffianRow_homogeneous A hA hlinear c e F i
  have hy (i) : (y i).val.IsHomogeneous q := by
    simpa [Multipliers] using (y i).property
  let f : Forms K 4 (d + q) := ⟨∑ i, P i * (y i).val, by
    apply IsHomogeneous.sum
    intro i _
    exact (signedMaximalPfaffians_linear d A hA hlinear i).mul (hy i)⟩
  have hf : f.val ∈ maximalPfaffianIdeal (Poly K 4) d A := by
    change (∑ i, P i * (y i).val) ∈ Ideal.span (Set.range P)
    apply Ideal.sum_mem
    intro i _
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨i, rfl⟩)
  obtain ⟨w, hw⟩ := (formAsShifted_mem_range_iff hG f).mpr (hgen f hf)
  have hxEq (i : Fin 6) : Multipliers K 4 (d + e i) (d + q) = Multipliers K 4 (e i) q := by
    have h : d + q - (d + e i) = q - e i := by omega
    simp [Multipliers, h]
  let x (i : Fin 6) : Multipliers K 4 (e i) q := ⟨(w i).val, by
    rw [← hxEq]; exact (w i).property⟩
  have hw' : (∑ i, G i * (x i).val) = f.val := by
    have h := congrFun (shiftedMatrixMap_val (tupleRow_hasShifts hG) (d + q) w) ()
    rw [hw] at h
    exact h.symm
  let E := oddExtraColumns c e F
  let u (i : OddPfaffianIndex d) := (y i).val - E.mulVec (fun j => (x j).val) i
  have hu (i) : (u i).IsHomogeneous q :=
    (hy i).sub (homogeneous_mulVec E e (oddExtraColumns_homogeneous c e F) q x i)
  have hcomp : rowMap (Poly K 4) P (E.mulVec (fun j => (x j).val)) = f.val := by
    change (∑ i, P i * ∑ j, (C (c j i) * ∏ k ∈ Finset.range (e j), (F j k).val) *
      (x j).val) = f.val
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm, ← hw']
    apply Finset.sum_congr rfl
    intro j _
    simp only [G, factoredPfaffianRow, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hrel : rowMap (Poly K 4) P u = 0 := by
    change rowMap (Poly K 4) P ((fun i => (y i).val) - E.mulVec (fun j => (x j).val)) = 0
    rw [map_sub, hcomp]
    change f.val - f.val = 0
    exact sub_self _
  obtain ⟨z, hz⟩ := odd_pfaffian_relation_lift_of_plane_exact A hA hlinear hex q u hu hrel
  let a : ShiftedForms K 4 (Sum.elim (fun _ : OddPfaffianIndex d => 1) e) q :=
    fun j => match j with
      | .inl i => z i
      | .inr i => x i
  refine ⟨a, ?_⟩
  funext i
  apply Subtype.ext
  rw [congrFun (shiftedMatrixMap_val (oddAugmentedMatrix_hasShifts A hlinear c e F) q a) i,
    Matrix.mulVecLin_apply]
  change (∑ j, oddAugmentedMatrix A c e F i j * (a j).val) = (y i).val
  rw [Fintype.sum_sum_type]
  change A.mulVec (fun j => (z j).val) i + E.mulVec (fun j => (x j).val) i = (y i).val
  rw [congrFun hz i]
  exact sub_add_cancel _ _

theorem odd_pfaffian_plane_exact_of_span
    (A : Matrix (OddPfaffianIndex d) (OddPfaffianIndex d) (Poly K 4))
    (hA : ∀ i j, A i j = -A j i) (s : ℕ)
    (hspan : let B := A.map (coordinateSection (K := K) 3)
      ∀ f : Forms K 3 s, f.val ∈ maximalPfaffianIdeal (Poly K 3) d B) :
    let B := A.map (coordinateSection (K := K) 3)
    Function.Exact B.mulVecLin
      (rowMap (Poly K 3) (signedMaximalPfaffians (Poly K 3) d B)) := by
  let B := A.map (coordinateSection (K := K) 3)
  have hB (i j : OddPfaffianIndex d) : B i j = -B j i := by
    change coordinateSection 3 (A i j) = -coordinateSection 3 (A j i)
    rw [hA i j, map_neg]
  have hreg := FrobergFour.RegularWitness.coordinatePowers_isWeaklyRegular (K := K)
    [0, 1, 2] (by decide : ([0, 1, 2] : List (Fin 3)).Nodup) (fun _ => s)
  have hreg' : RingTheory.Sequence.IsWeaklyRegular (Poly K 3)
      [(X 0 : Poly K 3)^s, (X 1 : Poly K 3)^s, (X 2 : Poly K 3)^s] := by
    simpa only [List.map_cons, List.map_nil] using hreg
  have hm (i : Fin 3) : (X i : Poly K 3)^s ∈ maximalPfaffianIdeal (Poly K 3) d B :=
    hspan ⟨_, by
      change ((X i : Poly K 3)^s).IsHomogeneous s
      simpa only [one_mul] using (isHomogeneous_X K i).pow s⟩
  exact (pfaffianComplex_acyclic_of_regularTriple (Poly K 3) d B hB hreg'
    (hm 0) (hm 1) (hm 2)).2.2

/-- Fullness in any degree of the plane Pfaffian ideal suffices for the
augmentation criterion. -/
theorem odd_augmentation_surjective_of_plane_span
    (A : Matrix (OddPfaffianIndex d) (OddPfaffianIndex d) (Poly K 4))
    (hA : ∀ i j, A i j = -A j i) (hlinear : ∀ i j, (A i j).IsHomogeneous 1)
    (s : ℕ) (hspan : let B := A.map (coordinateSection (K := K) 3)
      ∀ f : Forms K 3 s, f.val ∈ maximalPfaffianIdeal (Poly K 3) d B)
    (c : Fin 6 → OddPfaffianIndex d → K) (e : Fin 6 → ℕ)
    (F : Fin 6 → ℕ → Forms K 4 1) (q : ℕ)
    (hgen : ∀ f : Forms K 4 (d + q),
      f.val ∈ maximalPfaffianIdeal (Poly K 4) d A →
      f.val ∈ Ideal.span (Set.range (factoredPfaffianRow A c e F))) :
    Function.Surjective (shiftedMatrixMap (oddAugmentedMatrix A c e F)
      (fun _ => 0) (Sum.elim (fun _ => 1) e) q) :=
  odd_augmentation_surjective_of_generation A hA hlinear
    (odd_pfaffian_plane_exact_of_span A hA s hspan) c e F q hgen

end FrobergFourMixed

module

public import FrobergFour.Mixed.CrossGeneration
public import FrobergFour.Mixed.PfaffianSignedLayout
public import FrobergFour.Mixed.Reflection

/-! Normalize the signed rectangular presentation by shifting both free
modules by the least omitted degree. -/

@[expose] public section
noncomputable section

namespace FrobergFourMixed

open MvPolynomial

section CommonShift

variable {K I J : Type*} [Field K] [Fintype J] {v : ℕ}

omit [Fintype J] in
theorem matrixHasShifts_add_common {M : Matrix I J (Poly K v)} {a : I → ℕ} {b : J → ℕ}
    (hM : MatrixHasShifts M a b) (c : ℕ) :
    MatrixHasShifts M (fun i => a i + c) (fun j => b j + c) := by
  intro i j
  rw [multipliers_shift]
  exact hM i j

theorem shiftedMatrixMap_surjective_add_common {M : Matrix I J (Poly K v)} {a : I → ℕ}
    {b : J → ℕ} {q : ℕ} (hM : MatrixHasShifts M a b)
    (hS : Function.Surjective (shiftedMatrixMap M a b q)) (c : ℕ) :
    Function.Surjective (shiftedMatrixMap M (fun i => a i + c) (fun j => b j + c) (q + c)) := by
  intro y
  let y₀ : ShiftedForms K v a q := fun i =>
    ⟨(y i).val, by rw [← multipliers_shift (a i) q c]; exact (y i).property⟩
  obtain ⟨x₀, hx₀⟩ := hS y₀
  let x : ShiftedForms K v (fun j => b j + c) (q + c) := fun j =>
    ⟨(x₀ j).val, by rw [multipliers_shift]; exact (x₀ j).property⟩
  refine ⟨x, ?_⟩
  funext i
  apply Subtype.ext
  have h := congrFun (shiftedMatrixMap_val (matrixHasShifts_add_common hM c) (q + c) x) i
  have h₀ := congrFun (shiftedMatrixMap_val hM q x₀) i
  rw [hx₀] at h₀
  exact h.trans h₀.symm

end CommonShift

namespace CrossBlock

variable {I J σ : Type*} [Fintype I] [Fintype J] {v : ℕ} {a : I → ℕ} {b : J → ℕ}

/-- The raw cross block with its coefficients placed among the parameters
of a larger universal polynomial matrix. -/
def embeddedUniversalCross (e : CrossCoeffIndex v a b → σ) :
    Matrix I J (MvPolynomial (Fin v) (MvPolynomial σ ℚ)) :=
  (universalCross v a b).map (MvPolynomial.map (rename e).toRingHom)

omit [Fintype I] [Fintype J] in
theorem embeddedUniversalCross_map {K : Type*} [Field K]
    (e : CrossCoeffIndex v a b → σ) (f : MvPolynomial σ ℚ →+* K) :
    (embeddedUniversalCross e).map (MvPolynomial.map f) =
      (universalCross v a b).map (MvPolynomial.map (f.comp (rename e).toRingHom)) := by
  ext i j
  simp [embeddedUniversalCross, MvPolynomial.map_map]

omit [Fintype I] [Fintype J] in
theorem embeddedUniversalCross_hasShifts {K : Type*} [Field K]
    (e : CrossCoeffIndex v a b → σ) (f : MvPolynomial σ ℚ →+* K) :
    MatrixHasShifts ((embeddedUniversalCross e).map (MvPolynomial.map f)) a b := by
  rw [embeddedUniversalCross_map]
  exact universalCross_map_hasShifts a b _

omit [Fintype I] [Fintype J] in
theorem embeddedUniversalCross_specializes (e : CrossCoeffIndex v a b ↪ σ)
    (M : Matrix I J (Poly ℚ v)) (hM : MatrixHasShifts M a b) :
    ∃ x : σ → ℚ, (embeddedUniversalCross e).map
      (MvPolynomial.map (eval₂Hom (algebraMap ℚ ℚ) x)) = M := by
  obtain ⟨x, hx⟩ := universalCross_specializes (algebraMap ℚ ℚ) M hM
  let y : σ → ℚ := Function.extend e x 0
  have hy : y ∘ e = x := Function.extend_comp e.injective x 0
  refine ⟨y, ?_⟩
  have hφ : (eval₂Hom (algebraMap ℚ ℚ) y).comp (rename e).toRingHom =
      eval₂Hom (algebraMap ℚ ℚ) x := by
    apply RingHom.ext
    intro p
    change eval₂Hom (algebraMap ℚ ℚ) y (rename e p) = _
    rw [eval₂Hom_rename, hy]
  rw [embeddedUniversalCross_map, hφ, hx]

/-- A full-rank rational witness certifies full rank over the fraction field
of all parameters containing the cross block's independent coefficients. -/
theorem embeddedUniversalCross_surjective {F : Type*} [Field F] [Algebra (MvPolynomial σ ℚ) F]
    [IsFractionRing (MvPolynomial σ ℚ) F] (e : CrossCoeffIndex v a b ↪ σ) (q : ℕ)
    (M : Matrix I J (Poly ℚ v)) (hM : MatrixHasShifts M a b)
    (hS : Function.Surjective (shiftedMatrixMap M a b q)) :
    Function.Surjective
      (shiftedMatrixMap ((embeddedUniversalCross e).map
        (MvPolynomial.map (algebraMap (MvPolynomial σ ℚ) F))) a b q) := by
  obtain ⟨x, hx⟩ := embeddedUniversalCross_specializes e M hM
  let ev := eval₂Hom (algebraMap ℚ ℚ) x
  have hs : Function.Surjective
      (shiftedMatrixMap ((embeddedUniversalCross e).map (MvPolynomial.map ev)) a b q) := by
    let S (N : Matrix I J (Poly ℚ v)) := Function.Surjective (shiftedMatrixMap N a b q)
    change S _
    rw [show (embeddedUniversalCross e).map (MvPolynomial.map ev) = M from hx]
    exact hS
  exact shiftedSurjective_of_specialization (F := F) (embeddedUniversalCross e) a b
    (algebraMap ℚ ℚ) x q (embeddedUniversalCross_hasShifts e ev)
    (embeddedUniversalCross_hasShifts e _) hs

end CrossBlock

namespace SignedPfaffianLayout

variable {r n : ℕ} {d : ℕ → ℕ} (L : SignedPfaffianLayout r n d)

def normalizedRowShift (j : L.Omitted) : ℕ := L.omittedDegree j - L.minOmittedDegree

def normalizedColumnShift (i : L.Retained) : ℕ := n - d i.val - L.lowerWeight

theorem normalizedRowShift_add (j : L.Omitted) :
    L.normalizedRowShift j + L.minOmittedDegree = L.omittedDegree j :=
  Nat.sub_add_cancel (L.minOmittedDegree_le j)

theorem normalizedColumnShift_add (i : L.Retained) :
    L.normalizedColumnShift i + L.minOmittedDegree = 2 * n - d i.val := by
  have h := L.cross_positive i.val i.property L.roundedUpCount L.roundedUp_lt
  simp [FrobergFour.Mixed.signedOmittedWeight] at h
  unfold normalizedColumnShift minOmittedDegree
  omega

theorem normalizedRowShift_le_one (j : L.Omitted) : L.normalizedRowShift j ≤ 1 := by
  have h := L.omittedDegree_le_min_add_one j
  unfold normalizedRowShift
  omega

theorem exists_normalizedRowShift_eq_zero : ∃ j : L.Omitted, L.normalizedRowShift j = 0 := by
  obtain ⟨j, hj⟩ := L.exists_omittedDegree_eq_min
  exact ⟨j, by simp [normalizedRowShift, hj]⟩

theorem normalizedColumnShift_pos (i : L.Retained) : 1 ≤ L.normalizedColumnShift i := by
  let j : L.Omitted := ⟨L.roundedUpCount, L.roundedUp_lt⟩
  have he : L.omittedWeight j = L.lowerWeight := by
    simp [j, omittedWeight, FrobergFour.Mixed.signedOmittedWeight]
  have h := L.crossEntryDegree_pos j i
  simp only [crossEntryDegree, he] at h
  unfold normalizedColumnShift
  omega

theorem card_retained : Fintype.card L.Retained = L.omittedCount + 3 := by
  simpa only [Fintype.card_coe] using L.retained_card

theorem normalized_shift_sum :
    (∑ i : L.Retained, (L.normalizedColumnShift i : ℤ)) -
      (∑ j : L.Omitted, (L.normalizedRowShift j : ℤ)) =
    (n : ℤ) - 3 * L.lowerWeight := by
  have hret (i : L.Retained) :
      ((2*n - d i.val : ℕ) : ℤ) =
        (L.normalizedColumnShift i : ℤ) + L.minOmittedDegree := by
    exact_mod_cast (L.normalizedColumnShift_add i).symm
  have hom (j : L.Omitted) :
      (L.omittedDegree j : ℤ) = (L.normalizedRowShift j : ℤ) + L.minOmittedDegree := by
    exact_mod_cast (L.normalizedRowShift_add j).symm
  have h := L.cross_shift_sum
  simp only [hret, hom, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    L.card_retained, Fintype.card_fin, Nat.cast_add, Nat.cast_ofNat, minOmittedDegree] at h
  nlinarith only [h]

theorem minOmittedDegree_le_target {t : ℕ} (ht : 2*n-3 ≤ t) :
    L.minOmittedDegree ≤ t := by
  have hcols : L.omittedCount + 3 ≤ ∑ i : L.Retained, L.normalizedColumnShift i := by
    simpa [L.retained_card] using
      (Finset.sum_le_sum (s := Finset.univ) (f := fun _ : L.Retained => 1)
        (fun i _ => L.normalizedColumnShift_pos i))
  have hrows : (∑ j : L.Omitted, L.normalizedRowShift j) ≤ L.omittedCount := by
    simpa using
      (Finset.sum_le_sum (s := Finset.univ) (g := fun _ : L.Omitted => 1)
        (fun j _ => L.normalizedRowShift_le_one j))
  have h := L.normalized_shift_sum
  simp only [← Nat.cast_sum] at h
  unfold minOmittedDegree
  omega

theorem normalized_cross_inputs {t : ℕ} (ht : 2*n-3 ≤ t) :
    Fintype.card L.Retained + 1 = Fintype.card L.Omitted + 4 ∧
    (∀ j, L.normalizedRowShift j ≤ 1) ∧
    (∃ j, L.normalizedRowShift j = 0) ∧
    (∀ i, 1 ≤ L.normalizedColumnShift i) ∧
    (∑ i : L.Retained, L.normalizedColumnShift i) ≤ t - L.minOmittedDegree +
      (∑ j : L.Omitted, L.normalizedRowShift j) + 3 := by
  refine ⟨by simp [L.card_retained, Nat.add_assoc], L.normalizedRowShift_le_one,
    L.exists_normalizedRowShift_eq_zero, L.normalizedColumnShift_pos, ?_⟩
  have h := L.normalized_shift_sum
  simp only [← Nat.cast_sum] at h
  have hle := L.minOmittedDegree_le_target ht
  unfold minOmittedDegree at *
  omega

theorem cross_hasShifts_of_normalized {K : Type*} [Field K] {v : ℕ}
    {C : Matrix L.Omitted L.Retained (Poly K v)}
    (hC : MatrixHasShifts C L.normalizedRowShift L.normalizedColumnShift) :
    MatrixHasShifts C L.omittedDegree (fun i => 2*n - d i.val) := by
  simpa only [L.normalizedRowShift_add, L.normalizedColumnShift_add] using
    matrixHasShifts_add_common hC L.minOmittedDegree

theorem cross_homogeneous_of_hasShifts {K : Type*} [Field K] {v : ℕ}
    {C : Matrix L.Omitted L.Retained (Poly K v)}
    (hC : MatrixHasShifts C L.omittedDegree (fun i => 2*n - d i.val)) :
    ∀ j i, (C j i).IsHomogeneous (L.crossEntryDegree j i) := by
  intro j i
  have hp := hC j i
  have hc : (d i.val : ℤ) + L.omittedWeight j < n :=
    L.cross_positive i.val i.property j.val j.isLt
  have hle : L.omittedDegree j ≤ 2*n - d i.val := by
    unfold omittedDegree
    omega
  have he : 2*n - d i.val - L.omittedDegree j = L.crossEntryDegree j i := by
    unfold omittedDegree crossEntryDegree
    omega
  rw [Multipliers, ite_eq_left hle, he] at hp
  exact hp

theorem cross_surjective_of_normalized {K : Type*} [Field K] {v : ℕ} {t : ℕ}
    {C : Matrix L.Omitted L.Retained (Poly K v)} (ht : 2*n-3 ≤ t)
    (hC : MatrixHasShifts C L.normalizedRowShift L.normalizedColumnShift)
    (hS : Function.Surjective (shiftedMatrixMap C L.normalizedRowShift
      L.normalizedColumnShift (t - L.minOmittedDegree))) :
    Function.Surjective (shiftedMatrixMap C L.omittedDegree (fun i => 2*n - d i.val) t) := by
  have hr : (fun j => L.normalizedRowShift j + L.minOmittedDegree) = L.omittedDegree :=
    funext L.normalizedRowShift_add
  have hc : (fun i => L.normalizedColumnShift i + L.minOmittedDegree) =
      (fun i : L.Retained => 2*n - d i.val) := funext L.normalizedColumnShift_add
  have h := shiftedMatrixMap_surjective_add_common hC hS L.minOmittedDegree
  let S (a : L.Omitted → ℕ) (b : L.Retained → ℕ) (q : ℕ) :=
    Function.Surjective (shiftedMatrixMap C a b q)
  change S _ _ _ at h
  change S _ _ _
  rwa [hr, hc, Nat.sub_add_cancel (L.minOmittedDegree_le_target ht)] at h

theorem exists_cross_of_normalized {t : ℕ} (ht : 2*n-3 ≤ t)
    (hgen : CrossBlock.Generates 4 L.normalizedRowShift L.normalizedColumnShift
      (t - L.minOmittedDegree)) :
    ∃ C : Matrix L.Omitted L.Retained (Poly ℚ 4),
      (∀ j i, (C j i).IsHomogeneous (L.crossEntryDegree j i)) ∧
      Function.Surjective (shiftedMatrixMap C L.omittedDegree (fun i => 2*n - d i.val) t) := by
  obtain ⟨C, hC, hS⟩ := hgen
  exact ⟨C, L.cross_homogeneous_of_hasShifts (L.cross_hasShifts_of_normalized hC),
    L.cross_surjective_of_normalized ht hC hS⟩

abbrev CrossParameter (v : ℕ) :=
  CrossBlock.CrossCoeffIndex v L.omittedDegree (fun i : L.Retained => 2*n - d i.val)

/-- The signed cross block spans all the omitted rows in the actual test
degree, over the generic coefficient field of the entire matrix. -/
theorem generic_cross_of_normalized {σ F : Type*} [Field F] [Algebra (MvPolynomial σ ℚ) F]
    [IsFractionRing (MvPolynomial σ ℚ) F] {t : ℕ} (ht : 2*n-3 ≤ t)
    (e : L.CrossParameter 4 ↪ σ)
    (hgen : CrossBlock.Generates 4 L.normalizedRowShift L.normalizedColumnShift
      (t - L.minOmittedDegree)) :
    Function.Surjective
      (shiftedMatrixMap ((CrossBlock.embeddedUniversalCross (v := 4) (a := L.omittedDegree)
          (b := fun i : L.Retained => 2*n - d i.val) e).map
        (MvPolynomial.map (algebraMap (MvPolynomial σ ℚ) F))) L.omittedDegree
        (fun i => 2*n - d i.val) t) := by
  obtain ⟨C, hC, hS⟩ := L.exists_cross_of_normalized ht hgen
  exact CrossBlock.embeddedUniversalCross_surjective e t C (L.cross_hasShifts C hC) hS

theorem normalized_cross_generates {t : ℕ} (ht : 2*n-3 ≤ t) :
    CrossBlock.Generates 4 L.normalizedRowShift L.normalizedColumnShift
      (t - L.minOmittedDegree) := by
  obtain ⟨hc, hrows, hzero, hcols, hdegree⟩ := L.normalized_cross_inputs ht
  exact CrossBlock.generates_of_weights L.normalizedRowShift hrows hzero 4
    (t - L.minOmittedDegree) L.normalizedColumnShift (by decide) hc hcols hdegree

theorem exists_cross {t : ℕ} (ht : 2*n-3 ≤ t) :
    ∃ C : Matrix L.Omitted L.Retained (Poly ℚ 4),
      (∀ j i, (C j i).IsHomogeneous (L.crossEntryDegree j i)) ∧
      Function.Surjective (shiftedMatrixMap C L.omittedDegree (fun i => 2*n - d i.val) t) :=
  L.exists_cross_of_normalized ht (L.normalized_cross_generates ht)

theorem generic_cross_surjective {σ F : Type*} [Field F] [Algebra (MvPolynomial σ ℚ) F]
    [IsFractionRing (MvPolynomial σ ℚ) F] {t : ℕ} (ht : 2*n-3 ≤ t)
    (e : L.CrossParameter 4 ↪ σ) :
    Function.Surjective
      (shiftedMatrixMap ((CrossBlock.embeddedUniversalCross (v := 4) (a := L.omittedDegree)
          (b := fun i : L.Retained => 2*n - d i.val) e).map
        (MvPolynomial.map (algebraMap (MvPolynomial σ ℚ) F))) L.omittedDegree
        (fun i => 2*n - d i.val) t) :=
  L.generic_cross_of_normalized ht e (L.normalized_cross_generates ht)

end SignedPfaffianLayout

end FrobergFourMixed

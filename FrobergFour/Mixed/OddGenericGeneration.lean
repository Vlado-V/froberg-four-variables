module

public import FrobergFour.Mixed.OddGenericRaising
public import FrobergFour.Mixed.OddToeplitzLift
public import FrobergFour.Mixed.PfaffianWeights

/-! Degree-zero start, cyclic degree schedule, and generic generation for
the odd alternating block. -/

@[expose] public section

noncomputable section

namespace FrobergFourMixed.OddGenericFamily

open MvPolynomial Finset FrobergFour.Pfaffian FrobergFour.PfaffianResolution
  OddPlaneSpecialization PfaffianWeights
open scoped BigOperators

variable {K : Type*} [Field K] [CharZero K]

private theorem generic_deleted_span (K : Type*) [Field K] [CharZero K] (d : ℕ) (hd : 3 ≤ d) :
    Function.Surjective (shiftedMatrixMap (baseDeletedMatrix (genericMatrix K d))
      (fun _ => 0) (fun _ => 1) (d - 2)) := by
  let : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  let a : Fin (2 * d + 1 - 6) → ℕ := fun _ => 0
  let b : Row d → ℕ := fun _ => 1
  let M := baseDeletedMatrix (universalAlternating K d 4)
  obtain ⟨A, hA, hLin, hsurj⟩ := exists_full_odd_base_witness K d hd
  let c : Fin 6 → Row d → K := 0
  let F : Fin 6 → ℕ → Forms K 4 1 := fun _ _ => 0
  let x := specializeParameter A c F
  let es := eval₂Hom (RingHom.id K) x
  have hSpecA := specialize_alternating K (RingHom.id K) A hA hLin c F
  have hS : M.map (MvPolynomial.map es) = baseDeletedMatrix A :=
    congrArg baseDeletedMatrix hSpecA
  have hG : M.map (MvPolynomial.map (genericMap K d)) =
      baseDeletedMatrix (genericMatrix K d) := rfl
  have hshS : MatrixHasShifts (baseDeletedMatrix A) a b := by
    intro i j
    simpa [a, b, baseDeletedMatrix, Matrix.submatrix_apply, Multipliers] using hLin (baseTailIndex i) j
  have hshG : MatrixHasShifts (baseDeletedMatrix (genericMatrix K d)) a b := by
    intro i j
    simpa [a, b, baseDeletedMatrix, Matrix.submatrix_apply, Multipliers] using
      mappedAlternating_homogeneous K (genericMap K d) (baseTailIndex i) j
  have hs : Function.Surjective
      (shiftedMatrixMap (M.map (MvPolynomial.map (genericMap K d))) a b (d - 2)) :=
    shiftedSurjective_of_specialization M a b (RingHom.id K) x (d - 2)
      (hS ▸ hshS) (hG ▸ hshG) (hS ▸ hsurj)
  rwa [hG] at hs

/-- The first degree of odd weighted generation, with six constant
combinations and no linear factors. -/
theorem generic_generation_zero_weight (K : Type*) [Field K] [CharZero K] (d : ℕ) (hd : 2 ≤ d) :
    ∀ f : Forms (GenericField K d) 4 (2 * d - 2),
      f.val ∈ maximalPfaffianIdeal _ d (genericMatrix K d) →
      f.val ∈ Ideal.span (Set.range (genericRows K d (fun _ => 0))) := by
  classical
  let L := GenericField K d
  let A := genericMatrix K d
  let p := signedMaximalPfaffians (Poly L 4) d A
  let c (i : Fin 6) (j : Row d) : L := if i.val = j.val then 1 else 0
  let F : Fin 6 → ℕ → Forms L 4 1 := fun _ _ => 0
  apply generic_generation_of_combination_specialization K d _ _ c F
  have hc (i : Fin 6) (j : Row d) (hij : i.val = j.val) :
      factoredPfaffianRow A c (fun _ => 0) F i = p j := by
    simp only [factoredPfaffianRow, range_zero, prod_empty, mul_one, c]
    rw [sum_eq_single j]
    · simp [hij, p, L]
    · intro j' _ hj'
      have hh : i.val ≠ j'.val := fun h => hj' (Fin.ext (h.symm.trans hij))
      simp [hh]
    · simp
  have hA := mappedAlternating_skew K (genericMap K d)
  have hLin := mappedAlternating_homogeneous K (genericMap K d)
  let J := Ideal.span (Set.range (factoredPfaffianRow A c (fun _ => 0) F))
  intro f hf
  by_cases hd3 : 3 ≤ d
  · have hg := first_six_generate_base_degree d hd3 A hA hLin
      (generic_deleted_span K d hd3) f hf
    apply (Ideal.span_le.mpr ?_) hg
    rintro _ ⟨i, rfl⟩
    apply Ideal.subset_span
    exact ⟨i, hc i (baseFirstIndex d hd3 i) rfl⟩
  · have hp : maximalPfaffianIdeal _ d A ≤ J := by
      apply Ideal.span_le.mpr
      rintro _ ⟨i, rfl⟩
      let j : Fin 6 := ⟨i.val, by have := i.isLt; omega⟩
      exact Ideal.subset_span ⟨j, hc j i rfl⟩
    exact hp hf

def degreeSchedule (b : ℕ) (a : Fin 6 → ℕ) (s : ℕ) (i : Fin 6) : ℕ :=
  ((cyclicOmissions b (fun j => if hj : j < 6 then a ⟨j, hj⟩ else 0) i.val).filter
    (fun j => j < s)).card

def raisedAt (b : ℕ) (a : Fin 6 → ℕ) (s : ℕ) : Finset (Fin 6) :=
  univ.filter fun i =>
    s ∈ cyclicOmissions b (fun j => if hj : j < 6 then a ⟨j, hj⟩ else 0) i.val

private theorem range_sum_extended (a : Fin 6 → ℕ) :
    prefixWeight (fun j => if hj : j < 6 then a ⟨j, hj⟩ else 0) 6 = ∑ i, a i := by
  unfold prefixWeight
  rw [← Fin.sum_univ_eq_sum_range (fun j => if hj : j < 6 then a ⟨j, hj⟩ else 0)]
  exact sum_congr rfl (fun j _ => dite_eq_left j.isLt)

theorem raisedAt_card (b : ℕ) (a : Fin 6 → ℕ) (s : ℕ) (hb : 0 < b) (ha : (∑ i, a i) ≤ 2 * b) :
    (raisedAt b a s).card ≤ 2 := by
  let a' (j : ℕ) := if hj : j < 6 then a ⟨j, hj⟩ else 0
  have h := cyclicOmissions_column_bound b 2 6 a' hb ((range_sum_extended a).trans_le ha) s
  let g : Fin 6 ↪ ℕ := ⟨Fin.val, Fin.val_injective⟩
  have hmap : (raisedAt b a s).map g =
      (range 6).filter (fun i => s ∈ cyclicOmissions b a' i) := by
    ext i
    constructor
    · intro hi
      obtain ⟨j, hj, rfl⟩ := mem_map.mp hi
      exact mem_filter.mpr ⟨mem_range.mpr j.isLt, (mem_filter.mp hj).2⟩
    · intro hi
      obtain ⟨hi, hs⟩ := mem_filter.mp hi
      let j : Fin 6 := ⟨i, mem_range.mp hi⟩
      exact mem_map.mpr ⟨j, mem_filter.mpr ⟨mem_univ _, hs⟩, rfl⟩
  rwa [← hmap, card_map] at h

theorem degreeSchedule_succ (b : ℕ) (a : Fin 6 → ℕ) (s : ℕ) (i : Fin 6) :
    degreeSchedule b a (s + 1) i =
    if i ∈ raisedAt b a s then degreeSchedule b a s i + 1 else degreeSchedule b a s i := by
  let C := cyclicOmissions b (fun j => if hj : j < 6 then a ⟨j, hj⟩ else 0) i.val
  have hi : i ∈ raisedAt b a s ↔ s ∈ C := by simp [raisedAt, C]
  change (C.filter (fun j => j < s + 1)).card =
    if i ∈ raisedAt b a s then (C.filter (fun j => j < s)).card + 1
    else (C.filter (fun j => j < s)).card
  by_cases hs : s ∈ C
  · rw [ite_eq_left (hi.mpr hs)]
    have he : C.filter (fun j => j < s + 1) = insert s (C.filter (fun j => j < s)) := by
      ext j
      simp only [mem_filter, mem_insert]
      constructor
      · rintro ⟨hj, hjs⟩
        by_cases h : j = s
        · exact Or.inl h
        · exact Or.inr ⟨hj, by omega⟩
      · rintro (rfl | ⟨hj, hjs⟩)
        · exact ⟨hs, Nat.lt_succ_self _⟩
        · exact ⟨hj, by omega⟩
    rw [he, card_insert_of_notMem (by simp)]
  · rw [ite_eq_right (fun hh => hs (hi.mp hh))]
    congr 1
    ext j
    simp only [mem_filter]
    constructor
    · rintro ⟨hj, hjs⟩
      refine ⟨hj, ?_⟩
      by_contra h
      have he : j = s := by omega
      exact hs (he ▸ hj)
    · rintro ⟨hj, hjs⟩
      exact ⟨hj, by omega⟩

theorem degreeSchedule_budget (b : ℕ) (a : Fin 6 → ℕ) (s : ℕ) (hb : 0 < b)
    (ha : (∑ i, a i) ≤ 2 * b) : (∑ i, degreeSchedule b a s i) ≤ 2 * s := by
  let a' (j : ℕ) := if hj : j < 6 then a ⟨j, hj⟩ else 0
  have h := cyclicOmissions_round_budget b 6 s a' hb ((range_sum_extended a).trans_le ha)
  rw [← Fin.sum_univ_eq_sum_range (fun i => ((cyclicOmissions b a' i).filter (fun j => j < s)).card)] at h
  exact h

theorem degreeSchedule_done (b : ℕ) (a : Fin 6 → ℕ) (hb : 0 < b) (ha : ∀ i, a i ≤ b)
    (i : Fin 6) : degreeSchedule b a b i = a i := by
  let a' (j : ℕ) := if hj : j < 6 then a ⟨j, hj⟩ else 0
  have he : (cyclicOmissions b a' i.val).filter (fun j => j < b) =
      cyclicOmissions b a' i.val := by
    apply filter_true_of_mem
    exact fun j hj => mem_range.mp (cyclicOmissions_subset b a' i.val hb hj)
  change ((cyclicOmissions b a' i.val).filter (fun j => j < b)).card = a i
  rw [he, cyclicOmissions_card b a' i.val (by simpa [a', i.isLt] using ha i)]
  simp [a', i.isLt]

/-- The actual generic factored rows generate the odd Pfaffian ideal after
a cyclic schedule of at most two new factors in each round. -/
theorem generic_generation_weighted (K : Type*) [Field K] [CharZero K] (d : ℕ) (hd : 2 ≤ d)
    (b : ℕ) (a : Fin 6 → ℕ) (hb : 0 < b)
    (ha₁ : ∀ i, a i ≤ b) (ha₂ : (∑ i, a i) ≤ 2 * b) :
    ∀ f : Forms (GenericField K d) 4 (2 * d - 2 + b),
      f.val ∈ maximalPfaffianIdeal _ d (genericMatrix K d) →
      f.val ∈ Ideal.span (Set.range (genericRows K d a)) := by
  have h (s : ℕ) :
      ∀ f : Forms (GenericField K d) 4 (2 * d - 2 + s),
        f.val ∈ maximalPfaffianIdeal _ d (genericMatrix K d) →
        f.val ∈ Ideal.span (Set.range (genericRows K d (degreeSchedule b a s))) := by
    induction s with
    | zero =>
      have he : degreeSchedule b a 0 = fun _ => 0 := by
        funext i
        simp [degreeSchedule]
      rw [he]
      exact generic_generation_zero_weight K d hd
    | succ s hs =>
      have he := funext (degreeSchedule_succ b a s)
      rw [he]
      exact generic_raise_one_round K d hd s _ (degreeSchedule_budget b a s hb ha₂)
        _ (raisedAt_card b a s hb ha₂) hs
  have he := funext (degreeSchedule_done b a hb ha₁)
  simpa only [he] using h b

end FrobergFourMixed.OddGenericFamily

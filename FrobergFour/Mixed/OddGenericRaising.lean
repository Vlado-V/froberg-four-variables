module

public import FrobergFour.Mixed.OddGenericFamily
public import FrobergFour.Mixed.PfaffianCoordinateColon
public import FrobergFour.Mixed.ShiftedMatrixCoefficients

/-! Fullness of the coordinate section and the generic raising step for
the odd alternating block. -/

@[expose] public section

noncomputable section

namespace FrobergFourMixed.OddGenericFamily

open MvPolynomial FrobergFour.Pfaffian FrobergFour.PfaffianResolution
  OddColumnRaising OddPlaneSpecialization
open scoped BigOperators

variable {K : Type*} [Field K] [CharZero K] {d : ℕ}

abbrev GenericField (K : Type*) [Field K] (d : ℕ) :=
  FractionRing (CoeffRing K d 4)

def genericMap (K : Type*) [Field K] (d : ℕ) : CoeffRing K d 4 →+* GenericField K d :=
  algebraMap _ _

abbrev genericMatrix (K : Type*) [Field K] (d : ℕ) :
    Matrix (Row d) (Row d) (Poly (GenericField K d) 4) :=
  mappedAlternating K (L := GenericField K d) (d := d) (genericMap K d)

abbrev genericRows (K : Type*) [Field K] [CharZero K] (d : ℕ) (e : Fin 6 → ℕ) :=
  fun i => MvPolynomial.map (genericMap K d) (factoredRow K d 4 e i)

theorem genericRows_mem_ideal (K : Type*) [Field K] [CharZero K] (d : ℕ)
    (e : Fin 6 → ℕ) (i : Fin 6) :
    genericRows K d e i ∈ maximalPfaffianIdeal (Poly (GenericField K d) 4) d (genericMatrix K d) := by
  change MvPolynomial.map (genericMap K d) (factoredRow K d 4 e i) ∈ _
  rw [map_factoredRow]
  exact factoredPfaffianRow_mem_ideal _ _ _ _ _

def rawSection {R : Type*} [CommSemiring R] (n : ℕ) :
    MvPolynomial (Fin (n + 1)) R →ₐ[R] MvPolynomial (Fin n) R :=
  MvPolynomial.aeval (Fin.cases 0 X)

theorem map_rawSection {R L : Type*} [CommSemiring R] [Field L]
    (n : ℕ) (φ : R →+* L) (f : MvPolynomial (Fin (n + 1)) R) :
    MvPolynomial.map φ (rawSection n f) = coordinateSection n (MvPolynomial.map φ f) := by
  have h : (MvPolynomial.map φ).comp (rawSection (R := R) n).toRingHom =
      (coordinateSection (K := L) n).toRingHom.comp (MvPolynomial.map φ) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [rawSection]
    · intro i
      induction i using Fin.cases with
      | zero => simp [rawSection]
      | succ i => simp [rawSection]
  exact DFunLike.congr_fun h f

omit [CharZero K] in
private theorem coordinateSection_map_unchanged (G : Fin 6 → Poly K 4)
    (raised : Finset (Fin 6)) :
    (unchangedIdeal G raised).map (coordinateSection (K := K) 3).toRingHom =
      Ideal.span (Set.range (fun i : {i : Fin 6 // i ∉ raised} =>
        coordinateSection 3 (G i.val))) := by
  rw [unchangedIdeal, Ideal.map_span, ← Set.range_comp]
  rfl

omit [CharZero K] in
private theorem planeSpan_iff (G : Fin 6 → Poly K 4) (raised : Finset (Fin 6)) (t : ℕ) :
    (∀ f : Forms K 4 t, f.val ∈ Ideal.span {X 0} ⊔ unchangedIdeal G raised) ↔
    (∀ f : Forms K 3 t, f.val ∈ Ideal.span (Set.range (fun i : {i : Fin 6 // i ∉ raised} =>
      coordinateSection 3 (G i.val)))) := by
  let φ := (coordinateSection (K := K) 3).toRingHom
  let I := unchangedIdeal G raised
  rw [← coordinateSection_map_unchanged]
  constructor
  · intro h f
    obtain ⟨g, hg⟩ := coordinateSectionForms_surjective 3 t f
    have hm := Ideal.mem_map_of_mem φ (h g)
    rw [Ideal.map_sup, Ideal.map_span, Set.image_singleton] at hm
    have h0 : φ (X 0) = 0 := coordinateSection_X_zero 3
    rw [h0, Ideal.span_singleton_zero, bot_sup_eq] at hm
    change coordinateSection 3 g.val ∈ Ideal.map φ (unchangedIdeal G raised) at hm
    rwa [← coordinateSectionForms_val, hg] at hm
  · intro h f
    have hm : f.val ∈ (I.map φ).comap φ := h (coordinateSectionForms 3 t f)
    have hsurj : Function.Surjective φ := coordinateSection_surjective 3
    rw [Ideal.comap_map_of_surjective φ hsurj, ← RingHom.ker_eq_comap_bot,
      coordinateSection_ker, sup_comm] at hm
    exact hm

private theorem map_tupleRow_rawSection {L : Type*} [Field L]
    (φ : CoeffRing K d 4 →+* L) (e : Fin 6 → ℕ) (raised : Finset (Fin 6)) :
    (tupleRow (n := 3) (fun i : {i : Fin 6 // i ∉ raised} =>
      rawSection 3 (factoredRow K d 4 e i.val))).map (MvPolynomial.map φ) =
    tupleRow (fun i : {i : Fin 6 // i ∉ raised} =>
      coordinateSection 3 (MvPolynomial.map φ (factoredRow K d 4 e i.val))) := by
  apply Matrix.ext
  intro i j
  exact map_rawSection 3 φ _

/-- The explicit plane specialization of the four powers gives the required
full plane span for the independently generic odd matrix and row factors. -/
theorem generic_plane_span (K : Type*) [Field K] [CharZero K] (d : ℕ) (hd : 1 ≤ d)
    (s : ℕ) (e : Fin 6 → ℕ) (he : (∑ i, e i) ≤ 2 * s)
    (raised : Finset (Fin 6)) (hr : raised.card ≤ 2) :
    ∀ f : Forms (GenericField K d) 4 (2 * d - 1 + s), f.val ∈
      Ideal.span {X 0} ⊔ unchangedIdeal (genericRows K d e) raised := by
  classical
  let : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  let J := {i : Fin 6 // i ∉ raised}
  let a : Unit → ℕ := fun _ => 0
  let b : J → ℕ := fun i => d + e i.val
  let t := 2 * d - 1 + s
  let M := tupleRow (n := 3) (fun i : J => rawSection 3 (factoredRow K d 4 e i.val))
  obtain ⟨A, hA, hAlin, c, F, hspan⟩ := exists_factored_plane_spanning K d hd s e he raised hr
  let x := specializeParameter A c F
  let es := eval₂Hom (RingHom.id K) x
  let rowS (i : J) := coordinateSection 3 (factoredPfaffianRow A c e F i.val)
  let rowG (i : J) := coordinateSection 3 (genericRows K d e i.val)
  have hS : M.map (MvPolynomial.map es) = tupleRow rowS := by
    rw [show M.map (MvPolynomial.map es) =
      tupleRow (fun i : J => coordinateSection 3 (MvPolynomial.map es (factoredRow K d 4 e i.val)))
      from map_tupleRow_rawSection es e raised]
    congr 1
    funext i
    unfold rowS es x
    rw [specialize_factoredRow K (RingHom.id K) A hA hAlin c F e i.val]
    rfl
  have hG : M.map (MvPolynomial.map (genericMap K d)) = tupleRow rowG :=
    map_tupleRow_rawSection (genericMap K d) e raised
  have hs (i : J) : (rowS i).IsHomogeneous (b i) :=
    coordinateSection_isHomogeneous 3 (factoredPfaffianRow_homogeneous A hA hAlin c e F i.val)
  have hg (i : J) : (rowG i).IsHomogeneous (b i) :=
    coordinateSection_isHomogeneous 3 (map_factoredRow_homogeneous K (genericMap K d) e i.val)
  have hsurjS : Function.Surjective (shiftedMatrixMap (tupleRow rowS) a b t) :=
    (tupleRow_shifted_surjective_iff hs t).mpr ((planeSpan_iff _ raised t).mp hspan)
  have hShiftS : MatrixHasShifts (M.map (MvPolynomial.map es)) a b :=
    hS ▸ tupleRow_hasShifts hs
  have hShiftG : MatrixHasShifts (M.map (MvPolynomial.map (genericMap K d))) a b :=
    hG ▸ tupleRow_hasShifts hg
  have hSurj : Function.Surjective
      (shiftedMatrixMap (M.map (MvPolynomial.map (genericMap K d))) a b t) :=
    shiftedSurjective_of_specialization M a b (RingHom.id K) x t
      hShiftS hShiftG (hS ▸ hsurjS)
  rw [hG] at hSurj
  exact (planeSpan_iff _ raised t).mpr ((tupleRow_shifted_surjective_iff hg t).mp hSurj)

/-- The full ideal of the generic odd Pfaffians on the coordinate plane
contains every form of degree 2d−1. -/
theorem generic_plane_ideal_span (K : Type*) [Field K] [CharZero K] (d : ℕ) (hd : 1 ≤ d) :
    ∀ f : Forms (GenericField K d) 3 (2 * d - 1), f.val ∈
      maximalPfaffianIdeal _ d ((genericMatrix K d).map (coordinateSection 3)) := by
  intro f
  have h := generic_plane_span K d hd 0 (fun _ => 0) (by simp) ∅ (by simp)
  have h' := (planeSpan_iff _ ∅ (2 * d - 1)).mp h f
  apply Ideal.span_le.mpr ?_ h'
  rintro _ ⟨i, rfl⟩
  change coordinateSection 3 (MvPolynomial.map (genericMap K d) (factoredRow K d 4 (fun _ => 0) i.val)) ∈ _
  rw [map_factoredRow, coordinateSection_factoredPfaffianRow _
    (mappedAlternating_skew K (genericMap K d))]
  simp only [Finset.range_zero, Finset.prod_empty, mul_one]
  apply Ideal.sum_mem
  intro j _
  exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨j, rfl⟩)

/-- The same generic coordinate section is regular on the projective
Pfaffian ring. The zero-factor four-power section supplies a regular
triple for the restricted presentation. -/
theorem generic_coordinate_colon (K : Type*) [Field K] [CharZero K] (d : ℕ) (hd : 1 ≤ d) :
    ∀ f : Poly (GenericField K d) 4, X 0 * f ∈
      maximalPfaffianIdeal _ d (genericMatrix K d) →
        f ∈ maximalPfaffianIdeal _ d (genericMatrix K d) :=
  pfaffian_coordinate_colon_of_plane_span _ (mappedAlternating_skew K (genericMap K d))
    (2 * d - 1) (generic_plane_ideal_span K d hd)

/-- A witness for a generic matrix with concrete combination coefficients
and factors transfers generation to fully independent parameters. The
Pfaffian target ideal stays exactly the same during this specialization. -/
theorem generic_generation_of_combination_specialization (K : Type*) [Field K] [CharZero K]
    (d : ℕ) (e : Fin 6 → ℕ) (t : ℕ)
    (c : Fin 6 → Row d → GenericField K d) (F : Fin 6 → ℕ → Forms (GenericField K d) 4 1)
    (hgen : ∀ f : Forms (GenericField K d) 4 t,
      f.val ∈ maximalPfaffianIdeal _ d (genericMatrix K d) →
      f.val ∈ Ideal.span (Set.range (factoredPfaffianRow (genericMatrix K d) c e F))) :
    ∀ f : Forms (GenericField K d) 4 t,
      f.val ∈ maximalPfaffianIdeal _ d (genericMatrix K d) →
      f.val ∈ Ideal.span (Set.range (genericRows K d e)) := by
  classical
  let L := GenericField K d
  let : Infinite L := Infinite.of_injective (Nat.cast : ℕ → L) Nat.cast_injective
  let A := genericMatrix K d
  let p := signedMaximalPfaffians (Poly L 4) d A
  let S := factoredPfaffianRow A c e F
  let G := genericRows K d e
  let a : Unit → ℕ := fun _ => 0
  let b : Fin 6 → ℕ := fun i => d + e i
  let M := tupleRow (n := 4) (factoredRow K d 4 e)
  let x := specializeParameter A c F
  let hA := mappedAlternating_skew K (genericMap K d)
  let hLin := mappedAlternating_homogeneous K (genericMap K d)
  have hp (i : Row d) : (p i).IsHomogeneous d := signedMaximalPfaffians_linear d A hA hLin i
  have hs (i : Fin 6) : (S i).IsHomogeneous (b i) :=
    factoredPfaffianRow_homogeneous A hA hLin c e F i
  have hg (i : Fin 6) : (G i).IsHomogeneous (b i) :=
    map_factoredRow_homogeneous K (genericMap K d) e i
  have hspec : M.map (MvPolynomial.map (eval₂Hom (algebraMap K L) x)) = tupleRow S := by
    apply Matrix.ext
    intro i j
    exact specialize_factoredRow K (algebraMap K L) A hA hLin c F e j
  have hgeneric : M.map (MvPolynomial.map (genericMap K d)) = tupleRow G := rfl
  let U := (shiftedMatrixMap (tupleRow p) a (fun _ => d) t).range
  let V := (shiftedMatrixMap (tupleRow G) a b t).range
  let W := (shiftedMatrixMap (tupleRow S) a b t).range
  have hLe : V ≤ U := by
    apply (tupleRow_range_le_iff hg hp t).mpr
    intro f hf
    apply Ideal.span_le.mpr ?_ hf
    rintro _ ⟨i, rfl⟩
    exact genericRows_mem_ideal K d e i
  have hUw : U ≤ W := (tupleRow_range_le_iff hp hs t).mpr hgen
  have hdim := shiftedRank_specialization_le (F := L) M a b (algebraMap K L) x t
    (hspec ▸ tupleRow_hasShifts hs) (hgeneric ▸ tupleRow_hasShifts hg)
  rw [hspec] at hdim
  change Module.finrank L W ≤ Module.finrank L V at hdim
  have hEq : V = U := Submodule.eq_of_le_of_finrank_le hLe ((Submodule.finrank_mono hUw).trans hdim)
  apply (tupleRow_range_le_iff hp hg t).mp
  exact hEq.ge

/-- The generic six factored rows continue to generate the actual odd
Pfaffian ideal after raising at most two rows by one. -/
theorem generic_raise_one_round (K : Type*) [Field K] [CharZero K] (d : ℕ) (hd : 2 ≤ d)
    (s : ℕ) (e : Fin 6 → ℕ) (he : (∑ i, e i) ≤ 2 * s)
    (raised : Finset (Fin 6)) (hr : raised.card ≤ 2)
    (hold : ∀ f : Forms (GenericField K d) 4 (2 * d - 2 + s),
      f.val ∈ maximalPfaffianIdeal _ d (genericMatrix K d) →
      f.val ∈ Ideal.span (Set.range (genericRows K d e))) :
    ∀ f : Forms (GenericField K d) 4 (2 * d - 2 + (s + 1)),
      f.val ∈ maximalPfaffianIdeal _ d (genericMatrix K d) →
      f.val ∈ Ideal.span (Set.range (genericRows K d (fun i => if i ∈ raised then e i + 1 else e i))) := by
  let J := maximalPfaffianIdeal _ d (genericMatrix K d)
  let L : Forms (GenericField K d) 4 1 := ⟨X 0, isHomogeneous_X _ 0⟩
  let c := mappedCombinations K (genericMap K d)
  let F := mappedFactors K (genericMap K d)
  let newF (i : Fin 6) (k : ℕ) := if i ∈ raised ∧ k = e i then L else F i k
  let e' (i : Fin 6) := if i ∈ raised then e i + 1 else e i
  have ht : 2 * d - 2 + (s + 1) = 2 * d - 1 + s := by omega
  have hv : 2 * d - 1 + s = (2 * d - 2 + s) + 1 := by omega
  have hp (f : Forms (GenericField K d) 4 ((2 * d - 2 + s) + 1)) (_hf : f.val ∈ J) :
      f.val ∈ Ideal.span {L.val} ⊔ unchangedIdeal (genericRows K d e) raised := by
    let g : Forms (GenericField K d) 4 (2 * d - 1 + s) :=
      ⟨f.val, by rw [hv]; exact f.property⟩
    exact generic_plane_span K d (by omega) s e he raised hr g
  have hraise := raiseSelected_generates_next J L (fun i => d + e i) (genericRows K d e)
    (map_factoredRow_homogeneous K (genericMap K d) e) (genericRows_mem_ideal K d e)
    raised (2 * d - 2 + s) (generic_coordinate_colon K d (by omega)) hold hp
  apply generic_generation_of_combination_specialization K d e' _ c newF
  intro f hf
  have hr' : factoredPfaffianRow (genericMatrix K d) c e' newF =
      raiseSelected L.val (genericRows K d e) raised := by
    funext i
    rw [show genericRows K d e = factoredPfaffianRow (genericMatrix K d) c e F from
      funext (map_factoredRow K (genericMap K d) e)]
    exact factoredPfaffianRow_append_factor _ c e F L raised i
  rw [hr']
  let g : Forms (GenericField K d) 4 ((2 * d - 2 + s) + 1) :=
    ⟨f.val, by rw [← hv, ← ht]; exact f.property⟩
  exact hraise g hf

end FrobergFourMixed.OddGenericFamily

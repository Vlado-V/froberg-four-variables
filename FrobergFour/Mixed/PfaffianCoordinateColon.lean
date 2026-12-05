module

public import FrobergFour.PfaffianResolution
public import FrobergFour.RegularWitnessRegular
public import FrobergFour.Mixed.CoordinateSection

/-! Regularity of the coordinate plane on an odd Pfaffian ideal, obtained
by lifting the exact Pfaffian presentation on the plane. -/

@[expose] public section

noncomputable section

namespace FrobergFourMixed

open MvPolynomial Matrix FrobergFour.Pfaffian FrobergFour.PfaffianHomotopy
  FrobergFour.PfaffianResolution
open scoped BigOperators

variable {K : Type*} [Field K] [CharZero K] {d n : ℕ}

abbrev OddPfaffianIndex (d : ℕ) := Fin (2 * d + 1)

/-- A relation on the coordinate plane lifts through its Pfaffian
presentation. This proves regularity of that coordinate on the original
projective Pfaffian ring. -/
theorem pfaffian_coordinate_colon_of_exact
    (A : Matrix (OddPfaffianIndex d) (OddPfaffianIndex d) (Poly K (n + 1)))
    (hA : ∀ i j, A i j = -A j i)
    (hex : let B := A.map (coordinateSection (K := K) n)
      Function.Exact B.mulVecLin
        (rowMap (Poly K n) (signedMaximalPfaffians (Poly K n) d B)))
    (f : Poly K (n + 1)) (hf : X 0 * f ∈ maximalPfaffianIdeal (Poly K (n + 1)) d A) :
    f ∈ maximalPfaffianIdeal (Poly K (n + 1)) d A := by
  classical
  let φ := (coordinateSection (K := K) n).toRingHom
  let B := A.map φ
  let P := signedMaximalPfaffians (Poly K (n + 1)) d A
  let P' := signedMaximalPfaffians (Poly K n) d B
  have hP (i : OddPfaffianIndex d) : φ (P i) = P' i :=
    map_signedMaximalPfaffians _ φ d A hA i
  obtain ⟨y, hy⟩ := Ideal.mem_span_range_iff_exists_fun.mp hf
  change (∑ i, y i * P i) = X 0 * f at hy
  have hy' := congrArg φ hy
  have hφ₀ : φ (X 0) = 0 := coordinateSection_X_zero n
  simp only [map_sum, map_mul, hφ₀, zero_mul, hP] at hy'
  have hyrel : rowMap (Poly K n) P' (φ ∘ y) = 0 := by
    simpa [rowMap_apply, dotProduct, Function.comp_def, mul_comm] using hy'
  obtain ⟨w, hw⟩ := (hex (φ ∘ y)).mp hyrel
  have hsurj : Function.Surjective φ := coordinateSection_surjective n
  choose z hz using fun i : OddPfaffianIndex d => hsurj (w i)
  let y' := y - A.mulVecLin z
  have hy'zero (i : OddPfaffianIndex d) : φ (y' i) = 0 := by
    have hz' : φ ∘ z = w := funext hz
    change φ (y i - (A.mulVecLin z) i) = 0
    rw [map_sub, Matrix.mulVecLin_apply, RingHom.map_mulVec, hz']
    exact sub_eq_zero.mpr (congrFun hw i).symm
  have hc (i : OddPfaffianIndex d) : ∃ c, y' i = X 0 * c :=
    (coordinateSection_eq_zero_iff n).mp (hy'zero i)
  choose c hc using hc
  have hrow := LinearMap.congr_fun (rowMap_comp_matrix (Poly K (n + 1)) d A hA) z
  have hrow' : rowMap (Poly K (n + 1)) P y' = X 0 * f := by
    change rowMap (Poly K (n + 1)) P (y - A.mulVecLin z) = X 0 * f
    rw [map_sub]
    change rowMap (Poly K (n + 1)) P (A.mulVecLin z) = 0 at hrow
    rw [hrow, sub_zero]
    simpa [dotProduct, mul_comm] using hy
  have hsum : X 0 * (∑ i, P i * c i) = X 0 * f := by
    rw [Finset.mul_sum]
    calc
      _ = ∑ i, P i * y' i := by
        apply Finset.sum_congr rfl
        intro i _
        rw [hc i]
        ring
      _ = _ := hrow'
  have heq := mul_left_cancel₀ (X_ne_zero _ : (X 0 : Poly K (n + 1)) ≠ 0) hsum
  rw [← heq]
  apply Ideal.sum_mem
  intro i _
  exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨i, rfl⟩)

/-- In four variables, fullness of one degree on the plane gives the
regular triple for the actual plane Pfaffian presentation. -/
theorem pfaffian_coordinate_colon_of_plane_span
    (A : Matrix (OddPfaffianIndex d) (OddPfaffianIndex d) (Poly K 4))
    (hA : ∀ i j, A i j = -A j i) (q : ℕ)
    (hspan : let B := A.map (coordinateSection (K := K) 3)
      ∀ g : Forms K 3 q, g.val ∈ maximalPfaffianIdeal (Poly K 3) d B)
    (f : Poly K 4) (hf : X 0 * f ∈ maximalPfaffianIdeal (Poly K 4) d A) :
    f ∈ maximalPfaffianIdeal (Poly K 4) d A := by
  let B := A.map (coordinateSection (K := K) 3)
  have hB (i j : OddPfaffianIndex d) : B i j = -B j i := by
    change coordinateSection 3 (A i j) = -coordinateSection 3 (A j i)
    rw [hA i j, map_neg]
  have hreg := FrobergFour.RegularWitness.coordinatePowers_isWeaklyRegular (K := K)
    [0, 1, 2] (by decide : ([0, 1, 2] : List (Fin 3)).Nodup) (fun _ => q)
  have hreg' : RingTheory.Sequence.IsWeaklyRegular (Poly K 3)
      [(X 0 : Poly K 3)^q, (X 1 : Poly K 3)^q, (X 2 : Poly K 3)^q] := by
    simpa only [List.map_cons, List.map_nil] using hreg
  have hm (i : Fin 3) : (X i : Poly K 3)^q ∈ maximalPfaffianIdeal (Poly K 3) d B :=
    hspan ⟨_, by
      change ((X i : Poly K 3)^q).IsHomogeneous q
      simpa only [one_mul] using (isHomogeneous_X K i).pow q⟩
  have hex := (pfaffianComplex_acyclic_of_regularTriple (Poly K 3) d B hB hreg'
    (hm 0) (hm 1) (hm 2)).2.2
  exact pfaffian_coordinate_colon_of_exact A hA hex f hf

end FrobergFourMixed

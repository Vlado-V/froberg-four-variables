module

public import FrobergFour.Mixed.RankThreeCohomology
public import FrobergFour.Mixed.RankThreeSection
public import FrobergFour.Mixed.SignedCrossRank
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.RingTheory.Ideal.Colon

/-! Identify the saturation of the section-coordinate ideal in the
rank-three resolution using maximal minors of the defining map. -/

@[expose] public section

noncomputable section

namespace FrobergFour.Mixed.RankThree

open Matrix
open scoped Matrix

section Minors

variable {R I J : Type*} [CommRing R] [Fintype I] [Fintype J] [DecidableEq J]

/-- The rectangular block imposes relations expressing the complementary
generators in terms of the section coordinates wherever a maximal minor
is invertible. The identity with the minor as a factor holds globally. -/
theorem pivotDet_mul_complement_mem (B : Matrix I I R) (C : Matrix J I R)
    (f : I → R) (g : J → R) (hrel : B *ᵥ f + Cᵀ *ᵥ g = 0)
    (p : J → I) (j : J) :
    (Cᵀ.submatrix p id).det * g j ∈ Ideal.span (Set.range f) := by
  classical
  let P := Cᵀ.submatrix p id
  let J₀ := Ideal.span (Set.range f)
  have hC : ∀ i : J, (P *ᵥ g) i ∈ J₀ := by
    intro i
    have h := congrFun hrel (p i)
    change (B *ᵥ f) (p i) + (P *ᵥ g) i = 0 at h
    rw [show (P *ᵥ g) i = -(B *ᵥ f) (p i) by exact eq_neg_of_add_eq_zero_right h]
    apply J₀.neg_mem
    exact Ideal.sum_mem _ (fun k _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨k, rfl⟩))
  have hAdj : (P.adjugate *ᵥ (P *ᵥ g)) j ∈ J₀ :=
    Ideal.sum_mem _ (fun k _ => Ideal.mul_mem_left _ _ (hC k))
  rwa [mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec, Pi.smul_apply, smul_eq_mul] at hAdj

/-- On a pivot chart, adjoining the complementary generators leaves the
ideal unchanged. -/
theorem map_span_section_eq_span_full_of_pivot {S : Type*} [CommRing S]
    (φ : R →+* S) (B : Matrix I I R) (C : Matrix J I R)
    (f : I → R) (g : J → R) (hrel : B *ᵥ f + Cᵀ *ᵥ g = 0)
    (p : J → I) (hp : IsUnit (φ (Cᵀ.submatrix p id).det)) :
    (Ideal.span (Set.range f)).map φ =
      (Ideal.span (Set.range (Sum.elim f g))).map φ := by
  let J₀ := Ideal.span (Set.range f)
  apply le_antisymm
  · apply Ideal.map_mono
    exact Ideal.span_mono (by rintro x ⟨i, rfl⟩; exact ⟨Sum.inl i, rfl⟩)
  · rw [Ideal.map_le_iff_le_comap]
    apply Ideal.span_le.mpr
    rintro x ⟨i | j, rfl⟩
    · exact Ideal.mem_map_of_mem φ (Ideal.subset_span ⟨i, rfl⟩)
    · have h := Ideal.mem_map_of_mem φ (pivotDet_mul_complement_mem B C f g hrel p j)
      rw [map_mul] at h
      obtain ⟨u, hu⟩ := hp
      have h' := (J₀.map φ).mul_mem_left (↑u⁻¹ : S) h
      rw [← hu, ← mul_assoc, Units.inv_mul, one_mul] at h'
      exact h'

/-- The ideal of the maximal minors annihilates the quotient of the full
ideal by the section-coordinate ideal. -/
theorem maximalMinors_le_colon_full (B : Matrix I I R) (C : Matrix J I R)
    (f : I → R) (g : J → R) (hrel : B *ᵥ f + Cᵀ *ᵥ g = 0) :
    Ideal.span (Set.range (fun p : J → I => (Cᵀ.submatrix p id).det)) ≤
      (Ideal.span (Set.range f)).colon (Ideal.span (Set.range (Sum.elim f g)) : Set R) := by
  rw [Ideal.span_le]
  rintro _ ⟨p, rfl⟩
  apply Submodule.mem_colon.mpr
  intro x hx
  obtain ⟨a, ha⟩ := Ideal.mem_span_range_iff_exists_fun.mp hx
  rw [← ha, smul_eq_mul, Finset.mul_sum]
  apply Ideal.sum_mem
  intro i _
  rw [mul_left_comm]
  apply Ideal.mul_mem_left
  cases i with
  | inl i => exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩)
  | inr j => exact pivotDet_mul_complement_mem B C f g hrel p j

/-- If the maximal-minor ideal is primary to the irrelevant ideal, the
saturation of the section coordinates is the full ideal whenever that
ideal is regular at one projective coordinate. This states saturation
using all affine coordinate charts. -/
theorem mem_full_iff_coordinate_powers_mul_section_mem
    {L : Type*} (x : L → R)
    (B : Matrix I I R) (C : Matrix J I R)
    (f : I → R) (g : J → R) (hrel : B *ᵥ f + Cᵀ *ᵥ g = 0)
    (hcover : ∀ l, x l ∈
      (Ideal.span (Set.range (fun p : J → I => (Cᵀ.submatrix p id).det))).radical)
    (l₀ : L)
    (hreg : ∀ q, x l₀ * q ∈ Ideal.span (Set.range (Sum.elim f g)) →
      q ∈ Ideal.span (Set.range (Sum.elim f g))) (q : R) :
    q ∈ Ideal.span (Set.range (Sum.elim f g)) ↔
      ∀ l, ∃ a : ℕ, x l ^ a * q ∈ Ideal.span (Set.range f) := by
  let Q := Ideal.span (Set.range (Sum.elim f g))
  let J₀ := Ideal.span (Set.range f)
  have hle : J₀ ≤ Q := Ideal.span_mono (by
    rintro a ⟨i, rfl⟩
    exact ⟨Sum.inl i, rfl⟩)
  constructor
  · intro hq l
    obtain ⟨a, ha⟩ := Ideal.mem_radical_iff.mp (hcover l)
    exact ⟨a, Submodule.mem_colon.mp (maximalMinors_le_colon_full B C f g hrel ha) q hq⟩
  · intro h
    obtain ⟨a, ha⟩ := h l₀
    have hz : x l₀ ^ a * q ∈ Q := hle ha
    clear h ha
    induction a with
    | zero => simpa only [pow_zero, one_mul] using hz
    | succ a ih =>
      apply ih
      apply hreg
      rwa [pow_succ', mul_assoc] at hz

end Minors

section KernelSection

open FrobergFour.Pfaffian FrobergFour.PfaffianResolution

variable {R L : Type*} [CommRing R] [Algebra ℚ R] {b : ℕ}

theorem span_section_and_rows_eq_maximalPfaffianIdeal
    (B : Matrix (Fin (b + 3)) (Fin (b + 3)) R)
    (A : Matrix (Fin b) (Fin (b + 3)) R) :
    Ideal.span (Set.range (Sum.elim (sectionCoordinates B A) (rowCoordinates B A))) =
      maximalPfaffianIdeal R (b + 1) (sectionMatrix B A) := by
  unfold maximalPfaffianIdeal
  congr 1
  ext q
  constructor
  · rintro ⟨i | j, rfl⟩
    · exact ⟨(sectionIndex b).symm (Sum.inl i), rfl⟩
    · exact ⟨(sectionIndex b).symm (Sum.inr j), rfl⟩
  · rintro ⟨i, rfl⟩
    refine ⟨sectionIndex b i, ?_⟩
    cases h : sectionIndex b i with
    | inl k =>
      change sectionCoordinates B A k = _
      rw [sectionCoordinates, ← h, Equiv.symm_apply_apply]
    | inr k =>
      change rowCoordinates B A k = _
      rw [rowCoordinates, ← h, Equiv.symm_apply_apply]

/-- The saturated zero ideal of the concrete kernel section is given by
the full homogeneous presentation. -/
theorem mem_sectionSaturation_iff
    (x : L → R) (B : Matrix (Fin (b + 3)) (Fin (b + 3)) R)
    (A : Matrix (Fin b) (Fin (b + 3)) R)
    (hB : ∀ i j, B i j = -B j i)
    (hcover : ∀ l, x l ∈
      (Ideal.span (Set.range (fun p : Fin b → Fin (b + 3) =>
        (Aᵀ.submatrix p id).det))).radical) (l₀ : L)
    (hreg : ∀ q, x l₀ * q ∈ maximalPfaffianIdeal R (b + 1) (sectionMatrix B A) →
      q ∈ maximalPfaffianIdeal R (b + 1) (sectionMatrix B A)) (q : R) :
    (∀ l, ∃ a : ℕ, x l ^ a * q ∈ Ideal.span (Set.range (sectionCoordinates B A))) ↔
      q ∈ maximalPfaffianIdeal R (b + 1) (sectionMatrix B A) := by
  have h := transpose_mulVec_rowCoordinates B A hB
  rw [← span_section_and_rows_eq_maximalPfaffianIdeal B A] at hreg ⊢
  exact (mem_full_iff_coordinate_powers_mul_section_mem x (-B) A
    (sectionCoordinates B A) (rowCoordinates B A) (by rw [Matrix.neg_mulVec, h, neg_add_cancel])
    hcover l₀ hreg q).symm

end KernelSection

section Cover

open FrobergFourMixed MvPolynomial

variable {K : Type*} [Field K] {b : ℕ}

/-- A homogeneous map onto its entire degree piece has a nonvanishing
maximal minor at any prime where some coordinate is nonzero. -/
theorem coordinates_mem_maximalMinors_radical_of_shiftedSurjective
    (A : Matrix (Fin b) (Fin (b + 3)) (Poly K 4))
    (a : Fin b → ℕ) (c : Fin (b + 3) → ℕ) (q : ℕ)
    (hA : MatrixHasShifts A a c) (ha : ∀ i, a i ≤ q)
    (honto : Function.Surjective (shiftedMatrixMap A a c q))
    (l : Fin 4) :
    X l ∈ (Ideal.span (Set.range (fun p : Fin b → Fin (b + 3) =>
      (Aᵀ.submatrix p id).det))).radical := by
  classical
  let I := Ideal.span (Set.range (fun p : Fin b → Fin (b + 3) => (Aᵀ.submatrix p id).det))
  rw [Ideal.radical_eq_sInf]
  apply Ideal.mem_sInf.mpr
  intro P hP
  let _ : P.IsPrime := hP.2
  let F := FractionRing (Poly K 4 ⧸ P)
  let φ : Poly K 4 →+* F := (algebraMap (Poly K 4 ⧸ P) F).comp (Ideal.Quotient.mk P)
  by_contra h
  have hX : φ (X l) ≠ 0 := by
    intro hz
    change algebraMap (Poly K 4 ⧸ P) F (Ideal.Quotient.mk P (X l)) = 0 at hz
    exact h (Ideal.Quotient.eq_zero_iff_mem.mp
      ((map_eq_zero_iff _ (IsFractionRing.injective (Poly K 4 ⧸ P) F)).mp hz))
  let y (j i : Fin b) : Multipliers K 4 (a i) q :=
    if i = j then ⟨X l ^ (q - a i), by
      rw [Multipliers, ite_eq_left (ha i)]
      exact isHomogeneous_X_pow l _⟩ else 0
  choose z hz using fun j => honto (y j)
  let W : Matrix (Fin (b + 3)) (Fin b) F := fun i j =>
    φ ((z j i).val) / (φ (X l)) ^ (q - a j)
  have hW : A.map φ * W = 1 := by
    ext i j
    have he := congrFun (shiftedMatrixMap_val hA q (z j)) i
    rw [hz, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct] at he
    rw [Matrix.mul_apply, Matrix.one_apply]
    change (∑ k, φ (A i k) * (φ ((z j k).val) / (φ (X l)) ^ (q - a j))) = _
    simp_rw [← mul_div_assoc, ← map_mul]
    rw [← Finset.sum_div, ← map_sum, ← he]
    by_cases hij : i = j
    · subst j
      simp [y, pow_ne_zero _ hX]
    · simp [y, hij]
  have hi : ∀ w, (Aᵀ.map φ) *ᵥ w = 0 → w = 0 := by
    intro w hw
    rw [Matrix.transpose_map] at hw
    have hm : Wᵀ * (A.map φ)ᵀ = 1 := by
      rw [← Matrix.transpose_mul, hW, Matrix.transpose_one]
    calc
      w = Wᵀ *ᵥ ((A.map φ)ᵀ *ᵥ w) := by rw [Matrix.mulVec_mulVec, hm, Matrix.one_mulVec]
      _ = 0 := by rw [hw, Matrix.mulVec_zero]
  obtain ⟨p, hp⟩ := signedCrossPivot_of_kernel_zero (Aᵀ.map φ) hi
  let f : Fin b → Fin (b + 3) := fun i => p.symm (Sum.inl i)
  have hmem : (Aᵀ.submatrix f id).det ∈ P := hP.1 (Ideal.subset_span ⟨f, rfl⟩)
  have hφ : φ (Aᵀ.submatrix f id).det = 0 := by
    change algebraMap (Poly K 4 ⧸ P) F (Ideal.Quotient.mk P _) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr hmem, map_zero]
  have hmap : ((Aᵀ.map φ).submatrix f id).det = φ (Aᵀ.submatrix f id).det :=
    (RingHom.map_det φ _).symm
  exact hp (hmap.trans hφ)

variable [CharZero K]

/-- A homogeneous rank-three kernel section has the full saturated ideal
of its skew presentation if the rectangular block splits on projective
charts and a coordinate is regular for the full ideal. Surjectivity on
one entire shifted degree certifies the required chart splitting. -/
theorem mem_sectionSaturation_iff_of_shiftedSurjective
    (B : Matrix (Fin (b + 3)) (Fin (b + 3)) (Poly K 4))
    (A : Matrix (Fin b) (Fin (b + 3)) (Poly K 4))
    (hB : ∀ i j, B i j = -B j i)
    (a : Fin b → ℕ) (c : Fin (b + 3) → ℕ) (q : ℕ)
    (hA : MatrixHasShifts A a c) (ha : ∀ i, a i ≤ q)
    (honto : Function.Surjective (shiftedMatrixMap A a c q))
    (l₀ : Fin 4)
    (hreg : ∀ p, X l₀ * p ∈ FrobergFour.PfaffianResolution.maximalPfaffianIdeal
        (Poly K 4) (b + 1) (sectionMatrix B A) →
      p ∈ FrobergFour.PfaffianResolution.maximalPfaffianIdeal
        (Poly K 4) (b + 1) (sectionMatrix B A)) (p : Poly K 4) :
    (∀ l : Fin 4, ∃ v : ℕ, X l ^ v * p ∈ Ideal.span (Set.range (sectionCoordinates B A))) ↔
      p ∈ FrobergFour.PfaffianResolution.maximalPfaffianIdeal (Poly K 4) (b + 1)
        (sectionMatrix B A) :=
  mem_sectionSaturation_iff X B A hB
    (coordinates_mem_maximalMinors_radical_of_shiftedSurjective A a c q hA ha honto) l₀ hreg p

end Cover
end FrobergFour.Mixed.RankThree

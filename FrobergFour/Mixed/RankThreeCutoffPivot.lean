module

public import FrobergFour.Mixed.RankThreeFamily
public import FrobergFour.Mixed.RankThreeGeometryRank

/-! An invertible pivot for the rank-three presentation at a normalized point. -/

@[expose] public section

noncomputable section

namespace FrobergFour.Mixed.RankThree

open FrobergFourMixed Matrix MvPolynomial
open scoped BigOperators

variable {G T : Type*} [Field G] [Field T] [Algebra G T]

/-- Surjectivity on homogeneous sections gives a right inverse on every
normalized point and an invertible choice of pivot columns. -/
theorem presentation_point_pivot {b : ℕ}
    (A : Matrix (Fin b) (Fin (b+3)) (Poly G 4)) (rsh : Fin b → ℕ)
    (csh : Fin (b+3) → ℕ) (q : ℕ)
    (hA : MatrixHasShifts A rsh csh)
    (honto : Function.Surjective (shiftedMatrixMap A rsh csh q))
    (hrow : ∀ i, rsh i ≤ q)
    (p : Fin 4) (z : Fin 4 → T) (hz : z p = 1) :
    let P := A.map (aeval z : Poly G 4 →ₐ[G] T).toRingHom
    (∃ R : Matrix (Fin (b+3)) (Fin b) T, P * R = 1) ∧
      P.rank = b ∧
      ∃ e : Fin (b+3) ≃ Fin b ⊕ Fin 3,
        (P.submatrix id (fun i => e.symm (.inl i))).det ≠ 0 := by
  classical
  let f := (aeval z : Poly G 4 →ₐ[G] T).toRingHom
  let l : Forms G 4 1 := ⟨X p, isHomogeneous_X G p⟩
  have hl : f l.val = 1 := (aeval_X z p).trans hz
  obtain ⟨R, hR⟩ := FrobergFourMixed.RankThree.presentation_chart_split hA honto hrow l f hl
  have hlrank : b ≤ (A.map f).rank := by
    have h := Matrix.rank_mul_le_left (A.map f) R
    rw [hR, Matrix.rank_one, Fintype.card_fin] at h
    exact h
  have hrrank : (A.map f).rank ≤ b := by
    simpa only [Fintype.card_fin] using Matrix.rank_le_card_height (A.map f)
  have hrank := le_antisymm hrrank hlrank
  exact ⟨⟨R, hR⟩, hrank, exists_sectionPivot_of_rank _ hrank⟩

variable {b : ℕ}

/-- The generic rectangular map has a right inverse and an invertible pivot
at every normalized point of projective space. -/
theorem baseBundleMap_point_pivot (N : ℕ)
    (e : Fin (b + 3) → ℕ) (s : Fin b → ℕ) (σ : Type*)
    (he : Monotone e) (heN : ∀ i, e i ≤ N) (hsN : ∀ i, s i ≤ N)
    (hspread : ∀ i j, s i ≤ s j + 1)
    (hdom : ∀ j, e ⟨j.val + 3, by omega⟩ ≤ s j)
    (hsum : (∑ i, e i) = (∑ j, s j) + 2 * N)
    [Algebra (BundleBaseField 4 N e s σ) T]
    (p : Fin 4) (z : Fin 4 → T) (hz : z p = 1) :
    let P := (baseBundleMap 4 N e s σ).map (aeval z).toRingHom
    (∃ R : Matrix (Fin (b+3)) (Fin b) T, P * R = 1) ∧
      P.rank = b ∧
      ∃ v : Fin (b+3) ≃ Fin b ⊕ Fin 3,
        (P.submatrix id (fun i => v.symm (.inl i))).det ≠ 0 :=
  presentation_point_pivot (baseBundleMap 4 N e s σ) (fun i => N - s i) (fun i => N - e i) N
    (baseBundleMap_has_normalizedShifts 4 N e s σ)
    (baseBundleMap_surjective N N e s σ (by omega) he heN hsN hspread hdom hsum)
    (fun _ => Nat.sub_le _ _) p z hz

/-- A pivot detected at a normalized point is already nonzero as a
polynomial in the four coordinates. -/
theorem baseBundleMap_exists_pivot (N : ℕ)
    (e : Fin (b + 3) → ℕ) (s : Fin b → ℕ) (σ : Type*)
    (he : Monotone e) (heN : ∀ i, e i ≤ N) (hsN : ∀ i, s i ≤ N)
    (hspread : ∀ i j, s i ≤ s j + 1)
    (hdom : ∀ j, e ⟨j.val + 3, by omega⟩ ≤ s j)
    (hsum : (∑ i, e i) = (∑ j, s j) + 2 * N) :
    ∃ v : Fin (b+3) ≃ Fin b ⊕ Fin 3,
      ((baseBundleMap 4 N e s σ).submatrix id (fun i => v.symm (.inl i))).det ≠ 0 := by
  let F := BundleBaseField 4 N e s σ
  let x : Fin 4 → F := Pi.single 0 1
  obtain ⟨v, hv⟩ := (baseBundleMap_point_pivot N e s σ he heN hsN hspread hdom hsum 0 x
    (by simp [x])).2.2
  refine ⟨v, fun h => hv ?_⟩
  change ((aeval x).toRingHom.mapMatrix
    ((baseBundleMap 4 N e s σ).submatrix id (fun i => v.symm (.inl i)))).det = 0
  rw [← RingHom.map_det, h, map_zero]

end FrobergFour.Mixed.RankThree

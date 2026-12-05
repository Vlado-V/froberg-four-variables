module

public import FrobergFour.Mixed.OddColumnRaising
public import FrobergFour.Mixed.PfaffianPlaneWitness
public import FrobergFour.PfaffianHomotopy
import Lean.Elab.Tactic.Omega

/-! Lift the ternary Pfaffian witness and all previously introduced linear
factors to the actual four-variable family used in the odd raising step. -/

@[expose] public section

noncomputable section

namespace FrobergFourMixed.OddPlaneSpecialization

open MvPolynomial Finset FrobergFour.Pfaffian FrobergFour.PfaffianHomotopy
open scoped BigOperators

variable {K : Type*} [Field K] [CharZero K] {d : ℕ}

/-- A fixed linear combination of the Pfaffians multiplied by the initial
segment of independently parametrized linear factors for that row. -/
def factoredPfaffianRow
    (A : Matrix (Fin (2 * d + 1)) (Fin (2 * d + 1)) (Poly K 4))
    (c : Fin 6 → Fin (2 * d + 1) → K) (e : Fin 6 → ℕ)
    (F : Fin 6 → ℕ → Forms K 4 1) (i : Fin 6) : Poly K 4 :=
  (∑ k, C (c i k) * signedMaximalPfaffians _ d A k) *
    (∏ k ∈ range (e i), (F i k).val)

theorem factoredPfaffianRow_homogeneous
    (A : Matrix (Fin (2 * d + 1)) (Fin (2 * d + 1)) (Poly K 4))
    (hA : ∀ i j, A i j = -A j i) (hdeg : ∀ i j, (A i j).IsHomogeneous 1)
    (c : Fin 6 → Fin (2 * d + 1) → K) (e : Fin 6 → ℕ)
    (F : Fin 6 → ℕ → Forms K 4 1) (i : Fin 6) :
    (factoredPfaffianRow A c e F i).IsHomogeneous (d + e i) := by
  apply IsHomogeneous.mul
  · apply IsHomogeneous.sum
    intro k _
    exact (signedMaximalPfaffians_linear d A hA hdeg k).C_mul _
  · simpa using IsHomogeneous.prod (range (e i)) (fun k => (F i k).val)
      (fun _ => 1) (fun k _ => (F i k).property)

theorem factoredPfaffianRow_mem_ideal
    (A : Matrix (Fin (2 * d + 1)) (Fin (2 * d + 1)) (Poly K 4))
    (c : Fin 6 → Fin (2 * d + 1) → K) (e : Fin 6 → ℕ)
    (F : Fin 6 → ℕ → Forms K 4 1) (i : Fin 6) :
    factoredPfaffianRow A c e F i ∈ Ideal.span (Set.range (signedMaximalPfaffians _ d A)) := by
  apply Ideal.mul_mem_right
  apply Submodule.sum_mem
  intro k _
  exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨k, rfl⟩)

/-- Specializing only each new final factor to the plane equation gives the
literal raised row, while the existing factors are preserved. -/
theorem factoredPfaffianRow_append_factor
    (A : Matrix (Fin (2 * d + 1)) (Fin (2 * d + 1)) (Poly K 4))
    (c : Fin 6 → Fin (2 * d + 1) → K) (e : Fin 6 → ℕ)
    (F : Fin 6 → ℕ → Forms K 4 1) (L : Forms K 4 1) (raised : Finset (Fin 6)) (i : Fin 6) :
    factoredPfaffianRow A c (fun j => if j ∈ raised then e j + 1 else e j)
      (fun j k => if j ∈ raised ∧ k = e j then L else F j k) i =
      OddColumnRaising.raiseSelected L.val (factoredPfaffianRow A c e F) raised i := by
  by_cases hi : i ∈ raised
  · have hp : (∏ k ∈ range (e i), (if k = e i then L else F i k).val) =
        ∏ k ∈ range (e i), (F i k).val := by
      apply Finset.prod_congr rfl
      intro k hk
      rw [ite_eq_right (Nat.ne_of_lt (mem_range.mp hk))]
    simp only [factoredPfaffianRow, OddColumnRaising.raiseSelected, hi, ite_true, true_and]
    rw [Finset.prod_range_succ, hp]
    simp [mul_assoc, mul_comm]
  · simp [factoredPfaffianRow, OddColumnRaising.raiseSelected, hi]

theorem coordinateSection_factoredPfaffianRow
    (A : Matrix (Fin (2 * d + 1)) (Fin (2 * d + 1)) (Poly K 4))
    (hA : ∀ i j, A i j = -A j i)
    (c : Fin 6 → Fin (2 * d + 1) → K) (e : Fin 6 → ℕ)
    (F : Fin 6 → ℕ → Forms K 4 1) (i : Fin 6) :
    coordinateSection 3 (factoredPfaffianRow A c e F i) =
      (∑ k, C (c i k) * signedMaximalPfaffians _ d
        (fun u v => coordinateSection 3 (A u v)) k) *
      (∏ k ∈ range (e i), coordinateSection 3 (F i k).val) := by
  rw [factoredPfaffianRow, map_mul, map_sum, map_prod]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  rw [map_mul, algHom_C]
  congr 1
  exact map_signedMaximalPfaffians _ (coordinateSection (K := K) 3).toRingHom d A hA k

/-- Lift a single ternary Pfaffian matrix and put repeated copies of each
direction into every earlier factor slot of its chosen row. -/
theorem exists_factored_plane_witness (K : Type*) [Field K] [CharZero K]
    (d : ℕ) (e : Fin 6 → ℕ) (j : Fin 4 ↪ Fin 6) :
    ∃ A : Matrix (Fin (2 * d + 1)) (Fin (2 * d + 1)) (Poly K 4),
      (∀ i j, A i j = -A j i) ∧ (∀ i j, (A i j).IsHomogeneous 1) ∧
      ∃ (c : Fin 6 → Fin (2 * d + 1) → K) (F : Fin 6 → ℕ → Forms K 4 1), ∀ i : Fin 4,
        coordinateSection 3 (factoredPfaffianRow A c e F (j i)) =
          FourPowerSpan.binaryQuadraticDirections K i ^ (d + e (j i)) := by
  classical
  obtain ⟨B, hB, hdeg, D, hD⟩ :=
    PfaffianBinary.exists_ternary_four_power_pfaffian_combinations K d
  let A : Matrix (Fin (2 * d + 1)) (Fin (2 * d + 1)) (Poly K 4) :=
    fun i j => rename Fin.succ (B i j)
  have hA (i j) : A i j = -A j i := by
    change rename Fin.succ (B i j) = -rename Fin.succ (B j i)
    rw [hB i j, map_neg]
  have hAdeg (i j) : (A i j).IsHomogeneous 1 := (hdeg i j).rename_isHomogeneous
  let c : Fin 6 → Fin (2 * d + 1) → K := Function.extend j D 0
  let L (i : Fin 4) : Forms K 4 1 :=
    ⟨rename Fin.succ (FourPowerSpan.binaryQuadraticDirections K i),
      (FourPowerSpan.binaryQuadraticDirections_homogeneous K i).rename_isHomogeneous⟩
  let F (i : Fin 6) (_ : ℕ) : Forms K 4 1 := Function.extend j L 0 i
  refine ⟨A, hA, hAdeg, c, F, ?_⟩
  intro i
  rw [coordinateSection_factoredPfaffianRow A hA c e F]
  have hB' : (fun u v => coordinateSection 3 (A u v)) = B := by
    funext u v
    exact coordinateSection_rename 3 (B u v)
  have hc : c (j i) = D i := j.injective.extend_apply _ _ _
  have hF (k) : coordinateSection 3 (F (j i) k).val =
      FourPowerSpan.binaryQuadraticDirections K i := by
    have hf : F (j i) k = L i := j.injective.extend_apply _ _ _
    rw [hf]
    exact coordinateSection_rename 3 _
  rw [hB', hc, hD, Finset.prod_congr rfl (fun k _ => hF k)]
  simp only [prod_const, card_range, pow_add]

private theorem exists_four_unchanged (raised : Finset (Fin 6)) (h : raised.card ≤ 2) :
    ∃ j : Fin 4 ↪ Fin 6, ∀ i, j i ∉ raised := by
  classical
  let S := (univ : Finset (Fin 6)) \ raised
  have hS : 4 ≤ Fintype.card S := by
    simp only [Fintype.card_coe, S, card_sdiff_of_subset (subset_univ _), card_univ,
      Fintype.card_fin]
    omega
  let j := (Fin.castLEEmb hS).trans (Fintype.equivFin S).symm.toEmbedding
  exact ⟨j.trans (Function.Embedding.subtype _), fun i => (mem_sdiff.mp (j i).property).2⟩

/-- The actual four-variable specialization of the odd matrix and row
factor parameters makes the unchanged rows fill the section in the next
degree of the raising induction. -/
theorem exists_factored_plane_spanning (K : Type*) [Field K] [CharZero K]
    (d : ℕ) (hd : 1 ≤ d) (s : ℕ) (e : Fin 6 → ℕ) (he : (∑ i, e i) ≤ 2 * s)
    (raised : Finset (Fin 6)) (hraised : raised.card ≤ 2) :
    ∃ A : Matrix (Fin (2 * d + 1)) (Fin (2 * d + 1)) (Poly K 4),
      (∀ i j, A i j = -A j i) ∧ (∀ i j, (A i j).IsHomogeneous 1) ∧
      ∃ (c : Fin 6 → Fin (2 * d + 1) → K) (F : Fin 6 → ℕ → Forms K 4 1),
        ∀ f : Forms K 4 (2 * d - 1 + s), f.val ∈
          Ideal.span {X 0} ⊔ OddColumnRaising.unchangedIdeal (factoredPfaffianRow A c e F) raised := by
  obtain ⟨j, hj⟩ := exists_four_unchanged raised hraised
  obtain ⟨A, hA, hdeg, c, F, h⟩ := exists_factored_plane_witness K d e j
  refine ⟨A, hA, hdeg, c, F, ?_⟩
  have hsum : (∑ i : Fin 4, e (j i)) ≤ ∑ i : Fin 6, e i := by
    rw [← Finset.sum_map (univ : Finset (Fin 4)) j e]
    exact Finset.sum_le_sum_of_subset (subset_univ _)
  have hdegree : (∑ i : Fin 4, (d + e (j i))) ≤ 2 * (2 * d - 1 + s) + 2 := by
    simp only [Finset.sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    omega
  apply OddColumnRaising.coordinateSection_unchanged_four_powers
    (factoredPfaffianRow A c e F) raised j hj (fun i => d + e (j i)) (fun i => by omega)
    (fun _ => 1) (fun _ => one_ne_zero) (fun i => by simpa using h i)
    (2 * d - 1 + s) hdegree

end FrobergFourMixed.OddPlaneSpecialization

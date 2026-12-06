module

public import FrobergFour.Mixed.CoordinateAtOne
public import FrobergFour.Mixed.PfaffianGeometryRegularTriples
public import FrobergFour.Mixed.PointChartEvaluation

/-! Dehomogenizing a presentation of the syzygies of a homogeneous ideal.
The element defining the affine chart is regular modulo the ideal because
its constant component is a unit. -/

@[expose] public section

noncomputable section

namespace FrobergFour.Mixed.RankThree

open FrobergFourMixed FrobergFour.PfaffianHomotopy MvPolynomial Matrix
open scoped BigOperators Matrix

attribute [local instance] MvPolynomial.gradedAlgebra

variable {K : Type*} [Field K] {n : ℕ}

/-- Multiplication by the equation of the chart is injective modulo every
homogeneous ideal, including those with torsion at the coordinate itself. -/
theorem mem_of_coordinate_sub_one_mul_mem (Q : Ideal (Poly K (n + 1)))
    (hQ : Q.IsHomogeneous (Forms K (n + 1))) {a : Poly K (n + 1)}
    (ha : (X 0 - 1) * a ∈ Q) : a ∈ Q := by
  let l : Forms K (n + 1) 1 := ⟨X 0, isHomogeneous_X K 0⟩
  have hc (v : ℕ) : l.val * (projectMultiplier 1 v a).val - homogeneousComponent v a ∈ Q := by
    have h := homogeneousComponent_mem_of_mem hQ ha v
    change homogeneousComponent v ((l.val - 1) * a) ∈ Q at h
    rwa [sub_mul, one_mul, map_sub, homogeneousComponent_mul_project] at h
  have hall (v : ℕ) : homogeneousComponent v a ∈ Q := by
    induction v with
    | zero => simpa [projectMultiplier] using (Q.neg_mem (hc 0))
    | succ v ih =>
      have h := hc (v + 1)
      simp only [projectMultiplier, Nat.le_add_left, ite_true, Nat.add_sub_cancel] at h
      simpa only [sub_sub_cancel] using Q.sub_mem (Q.mul_mem_left l.val ih) h
  rw [← sum_homogeneousComponent (φ := a)]
  exact Q.sum_mem fun v _ => hall v

/-- Every affine relation is the dehomogenization of a polynomial syzygy.
A lifted relation initially maps to a multiple of the chart equation. Its
quotient lies in the homogeneous ideal and supplies a correction. -/
theorem coordinateAtOne_syzygies_exact {I : Type*} [Fintype I]
    (M : Matrix I I (Poly K (n + 1))) (p : I → Poly K (n + 1))
    (hQ : (Ideal.span (Set.range p)).IsHomogeneous (Forms K (n + 1)))
    (hex : Function.Exact M.mulVecLin (rowMap _ p)) :
    Function.Exact (M.map (coordinateAtOne n)).mulVecLin
      (rowMap _ ((coordinateAtOne n) ∘ p)) := by
  classical
  let φ := (coordinateAtOne (K := K) n).toRingHom
  let Q := Ideal.span (Set.range p)
  let H : Poly K (n + 1) := X 0 - 1
  have hφH : φ H = 0 := by simp [φ, H]
  have hrow (x : I → Poly K (n + 1)) :
      φ (rowMap _ p x) = rowMap _ (φ ∘ p) (φ ∘ x) := by
    change φ (∑ i, p i * x i) = ∑ i, φ (p i) * φ (x i)
    simp only [map_sum, map_mul]
  intro y
  constructor
  · intro hy
    choose x hx using fun i => coordinateAtOne_surjective (K := K) n (y i)
    have hxy : φ ∘ x = y := funext hx
    have hz : coordinateAtOne n (rowMap _ p x) = 0 := by
      change φ (rowMap _ p x) = 0
      rwa [hrow, hxy]
    obtain ⟨a, ha⟩ := (coordinateAtOne_eq_zero_iff n).mp hz
    have hHa : H * a ∈ Q := by
      rw [← ha]
      exact Q.sum_mem fun i _ => Q.mul_mem_right _ (Ideal.subset_span ⟨i, rfl⟩)
    have hqa := mem_of_coordinate_sub_one_mul_mem Q hQ hHa
    obtain ⟨u, hu⟩ := Ideal.mem_span_range_iff_exists_fun.mp hqa
    have hru : rowMap _ p u = a := by
      change (∑ i, p i * u i) = a
      simpa only [smul_eq_mul, mul_comm (u _)] using hu
    have hsyz : rowMap _ p (x - H • u) = 0 := by
      rw [map_sub, map_smul, hru, ha, smul_eq_mul, sub_self]
    obtain ⟨v, hv⟩ := (hex _).mp hsyz
    refine ⟨φ ∘ v, ?_⟩
    funext i
    have hh := (RingHom.map_mulVec φ M v i).symm
    change (M.map φ *ᵥ (φ ∘ v)) i = y i
    rw [hh, show M *ᵥ v = x - H • u from hv]
    change φ (x i - H * u i) = y i
    rw [map_sub, map_mul, hφH, zero_mul, sub_zero]
    exact hx i
  · rintro ⟨v, rfl⟩
    choose w hw using fun i => coordinateAtOne_surjective (K := K) n (v i)
    have hwv : φ ∘ w = v := funext hw
    have hMw : φ ∘ (M *ᵥ w) = M.map φ *ᵥ v := by
      rw [← hwv]
      exact funext (RingHom.map_mulVec φ M w)
    change rowMap _ (φ ∘ p) (M.map φ *ᵥ v) = 0
    rw [← hMw, ← hrow]
    exact (congrArg φ ((hex _).mpr ⟨w, rfl⟩)).trans (map_zero φ)

open FrobergFour.Pfaffian FrobergFour.PfaffianResolution

/-- Vanishing in a positive degree on the coordinate plane supplies a regular triple. The affine
presentation has as its generators the signed Pfaffians of the actual
dehomogenized alternating matrix. -/
theorem coordinateAtOne_pfaffian_syzygies_exact [CharZero K] {d t : ℕ}
    (M : Matrix (OddIndex d) (OddIndex d) (Poly K 4))
    (hM : ∀ i j, M i j = - M j i) (e : OddIndex d → ℕ)
    (hp : ∀ i, (signedMaximalPfaffians (Poly K 4) d M i).IsHomogeneous (e i))
    (ht : 0 < t) (hSection : hilbertFunction K 3
      (maximalPfaffianIdeal (Poly K 3) d (M.map (coordinateSection 3))) t = 0) :
    Function.Exact (M.map (coordinateAtOne 3)).mulVecLin
      (rowMap (Poly K 3) (signedMaximalPfaffians (Poly K 3) d (M.map (coordinateAtOne 3)))) := by
  obtain ⟨v, hv, hreg, _⟩ :=
    exists_regularTriples_pfaffian_of_coordinateSection_hilbert_zero ht M hM e hp hSection
  have hex := (pfaffianComplex_acyclic_of_regularTriple (Poly K 4) d M hM
    hreg (hv 0) (hv 1) (hv 2)).2.2
  have hQ := PointChart.degreeIdeal_isHomogeneous (pfaffianForms M e hp)
  have hmap : (coordinateAtOne 3) ∘ signedMaximalPfaffians (Poly K 4) d M =
      signedMaximalPfaffians (Poly K 3) d (M.map (coordinateAtOne 3)) := by
    exact funext (map_signedMaximalPfaffians (Poly K 4) (coordinateAtOne 3).toRingHom d M hM)
  rw [← hmap]
  exact coordinateAtOne_syzygies_exact M _ hQ hex

end FrobergFour.Mixed.RankThree

module

public import FrobergFour.Mixed.PfaffianGeometryExact

/-! Deleting selected generator rows from the weighted Pfaffian presentation. -/

@[expose] public section

noncomputable section

open scoped BigOperators

namespace FrobergFourMixed

open Function Matrix Module MvPolynomial
open FrobergFour.Pfaffian FrobergFour.PfaffianResolution
open RingTheory.Sequence

section Projection

variable {K V W Z U E : Type*} [Field K]
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  [AddCommGroup Z] [Module K Z] [AddCommGroup U] [Module K U]
  [AddCommGroup E] [Module K E]

/-- Generation after deleting some coordinates of a presentation gives
generation modulo the images of the deleted coordinates. -/
theorem range_eq_sup_of_projected_span (f : W →ₗ[K] V) (d : Z →ₗ[K] W)
    (π : W →ₗ[K] U) (g : E →ₗ[K] W) (hzero : f.comp d = 0)
    (hspan : (π.comp d).range ⊔ (π.comp g).range = ⊤) :
    f.range = π.ker.map f ⊔ (f.comp g).range := by
  apply le_antisymm
  · rintro v ⟨x, rfl⟩
    have hπ : π x ∈ (π.comp d).range ⊔ (π.comp g).range := by
      rw [hspan]
      trivial
    obtain ⟨_, ⟨y, rfl⟩, _, ⟨z, rfl⟩, hyz⟩ := Submodule.mem_sup.mp hπ
    let x' := x - d y - g z
    have hx' : x' ∈ π.ker := by
      change π x' = 0
      simp only [x', map_sub]
      change π (d y) + π (g z) = π x at hyz
      rw [← hyz, add_sub_cancel_left, sub_self]
    have hd : f (d y) = 0 := LinearMap.congr_fun hzero y
    apply Submodule.mem_sup.mpr
    refine ⟨f x', ⟨x', hx', rfl⟩, f (g z), ⟨z, rfl⟩, ?_⟩
    simp [x', hd]
  · apply sup_le
    · rintro _ ⟨x, _, rfl⟩
      exact ⟨x, rfl⟩
    · exact LinearMap.range_comp_le_range _ _

end Projection

variable {K : Type*} [Field K] [CharZero K] {n d r : ℕ}

/-- The coordinate projection onto the rows that were omitted as generators. -/
def shiftedProjection (e : OddIndex d → ℕ) (q : ℕ) (T : Set (OddIndex d)) :
    ShiftedForms K n e q →ₗ[K] ShiftedForms K n (fun i : T => e i.val) q :=
  LinearMap.pi (fun i => LinearMap.proj i.val)

omit [CharZero K] in
theorem shiftedProjection_apply (e : OddIndex d → ℕ) (q : ℕ) (T : Set (OddIndex d))
    (x : ShiftedForms K n e q) (i : T) :
    shiftedProjection e q T x i = x i.val := rfl

/-- In the actual weighted Pfaffian ideal, a spanning projected relation
matrix with added columns fills the degree piece using the retained
Pfaffians and the additional generators. -/
theorem weightedPfaffian_mem_degree_of_projected_span
    (B : Matrix (OddIndex d) (OddIndex d) (Poly K n))
    (hB : ∀ i j, B i j = -B j i) (e : OddIndex d → ℕ) (θ q : ℕ)
    (hθ : ∀ i, e i ≤ θ)
    (hp : ∀ i, (signedMaximalPfaffians (Poly K n) d B i).IsHomogeneous (e i))
    (hM : MatrixHasShifts B e (fun i => θ - e i))
    {x y z : Poly K n} (hreg : IsWeaklyRegular (Poly K n) [x, y, z])
    (hx : x ∈ maximalPfaffianIdeal (Poly K n) d B)
    (hy : y ∈ maximalPfaffianIdeal (Poly K n) d B)
    (hz : z ∈ maximalPfaffianIdeal (Poly K n) d B)
    (T : Set (OddIndex d)) (a : Fin r → ℕ) (g : (i : Fin r) → Forms K n (a i))
    (extra : ShiftedForms K n a q →ₗ[K] ShiftedForms K n e q)
    (hExtra : (multiplication (pfaffianForms B e hp) q).comp extra = multiplication g q)
    (hSpan :
      ((shiftedProjection e q T).comp (shiftedMatrixMap B e (fun i => θ - e i) q)).range ⊔
        ((shiftedProjection e q T).comp extra).range = ⊤)
    (p : Forms K n q) (h : p.val ∈ maximalPfaffianIdeal (Poly K n) d B) :
    p.val ∈ Ideal.span
      (Set.range (fun i : (Tᶜ : Set (OddIndex d)) => (pfaffianForms B e hp i.val).val) ∪
        Set.range (fun i => (g i).val)) := by
  let f := pfaffianForms B e hp
  let m := multiplication f q
  let D := shiftedMatrixMap B e (fun i => θ - e i) q
  let π : ShiftedForms K n e q →ₗ[K] ShiftedForms K n (fun i : T => e i.val) q :=
    shiftedProjection e q T
  let I := Ideal.span
    (Set.range (fun i : (Tᶜ : Set (OddIndex d)) => (f i.val).val) ∪
      Set.range (fun i => (g i).val))
  have hex := (weightedPfaffian_exact B hB e θ q hθ hp hM hreg hx hy hz).2.2
  have hz₀ : m.comp D = 0 := by
    apply LinearMap.ext
    intro v
    exact hex.apply_apply_eq_zero v
  have hrange := range_eq_sup_of_projected_span m D π extra hz₀ hSpan
  have hmem : p ∈ m.range := by
    rw [range_multiplication_eq_ker]
    change (formToRingQuotient K n (degreeIdeal K n e f) q) p = 0
    change Ideal.Quotient.mk (degreeIdeal K n e f) p.val = 0
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (by simpa only [f, degreeIdeal_pfaffianForms] using h)
  rw [hrange, hExtra] at hmem
  obtain ⟨_, ⟨u, hπ, rfl⟩, _, ⟨v, rfl⟩, huv⟩ := Submodule.mem_sup.mp hmem
  change p.val ∈ I
  rw [← huv, Submodule.coe_add]
  apply I.add_mem
  · rw [multiplication_val]
    apply Submodule.sum_mem
    intro i _
    by_cases hi : i ∈ T
    · have hzero : u i = 0 := congrFun (LinearMap.mem_ker.mp hπ) ⟨i, hi⟩
      rw [hzero, Submodule.coe_zero, mul_zero]
      exact I.zero_mem
    · exact I.mul_mem_right _ (Ideal.subset_span (Or.inl ⟨⟨i, hi⟩, rfl⟩))
  · rw [multiplication_val]
    apply Submodule.sum_mem
    intro i _
    exact I.mul_mem_right _ (Ideal.subset_span (Or.inr ⟨i, rfl⟩))

omit [CharZero K] in
/-- A homogeneous column of combinations defines an actual form of its
prescribed degree. -/
def pfaffianCombination {e : OddIndex d → ℕ} {a : Fin r → ℕ}
    (f : (i : OddIndex d) → Forms K n (e i))
    (P : Matrix (OddIndex d) (Fin r) (Poly K n)) (hP : MatrixHasShifts P e a)
    (j : Fin r) : Forms K n (a j) :=
  ⟨∑ i, (f i).val * P i j, by
    apply IsHomogeneous.sum
    intro i _
    have h := hP i j
    by_cases hij : e i ≤ a j
    · have h' : (P i j).IsHomogeneous (a j - e i) := by
        simpa [Multipliers, hij] using h
      simpa only [Nat.add_sub_of_le hij] using (f i).property.mul h'
    · have h' : P i j = 0 := by simpa [Multipliers, hij] using h
      rw [h', mul_zero]
      exact isHomogeneous_zero (Fin n) K _⟩

omit [CharZero K] in
/-- Multiplication by the forms assembled from the extra columns is exactly
the composite of the column map with the original generator row. -/
theorem multiplication_comp_shiftedMatrixMap {e : OddIndex d → ℕ} {a : Fin r → ℕ}
    (f : (i : OddIndex d) → Forms K n (e i))
    (P : Matrix (OddIndex d) (Fin r) (Poly K n)) (hP : MatrixHasShifts P e a)
    (q : ℕ) :
    (multiplication f q).comp (shiftedMatrixMap P e a q) =
      multiplication (pfaffianCombination f P hP) q := by
  apply LinearMap.ext
  intro u
  apply Subtype.ext
  simp only [LinearMap.comp_apply, multiplication_val, pfaffianCombination]
  have hv := shiftedMatrixMap_val hP q u
  change (∑ i, (f i).val * ((shiftedMatrixMap P e a q u) i).val) =
    ∑ j, (∑ i, (f i).val * P i j) * (u j).val
  have hEntry (i : OddIndex d) :
      ((shiftedMatrixMap P e a q u) i).val = P.mulVec (fun j => (u j).val) i :=
    congrFun hv i
  simp_rw [hEntry]
  simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]

/-- Surjectivity of the projected relation matrix together with the
additional columns gives equality of the two degree pieces. -/
theorem weightedPfaffian_degree_eq_of_augmented_span
    (B : Matrix (OddIndex d) (OddIndex d) (Poly K n))
    (hB : ∀ i j, B i j = -B j i) (e : OddIndex d → ℕ) (θ q : ℕ)
    (hθ : ∀ i, e i ≤ θ)
    (hp : ∀ i, (signedMaximalPfaffians (Poly K n) d B i).IsHomogeneous (e i))
    (hM : MatrixHasShifts B e (fun i => θ - e i))
    {x y z : Poly K n} (hreg : IsWeaklyRegular (Poly K n) [x, y, z])
    (hx : x ∈ maximalPfaffianIdeal (Poly K n) d B)
    (hy : y ∈ maximalPfaffianIdeal (Poly K n) d B)
    (hz : z ∈ maximalPfaffianIdeal (Poly K n) d B)
    (T : Set (OddIndex d)) (a : Fin r → ℕ)
    (P : Matrix (OddIndex d) (Fin r) (Poly K n)) (hP : MatrixHasShifts P e a)
    (hSpan :
      ((shiftedProjection e q T).comp (shiftedMatrixMap B e (fun i => θ - e i) q)).range ⊔
        ((shiftedProjection e q T).comp (shiftedMatrixMap P e a q)).range = ⊤)
    (p : Forms K n q) :
    p.val ∈ maximalPfaffianIdeal (Poly K n) d B ↔
    p.val ∈ Ideal.span
      (Set.range (fun i : (Tᶜ : Set (OddIndex d)) => (pfaffianForms B e hp i.val).val) ∪
        Set.range (fun i => (pfaffianCombination (pfaffianForms B e hp) P hP i).val)) := by
  constructor
  · exact weightedPfaffian_mem_degree_of_projected_span B hB e θ q hθ hp hM hreg hx hy hz
      T a _ _ (multiplication_comp_shiftedMatrixMap _ P hP q) hSpan p
  · apply Ideal.span_le.mpr _
    rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · exact Ideal.subset_span ⟨i.val, rfl⟩
    · change (∑ j, (pfaffianForms B e hp j).val * P j i) ∈ _
      apply Submodule.sum_mem
      intro j _
      exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨j, rfl⟩)

end FrobergFourMixed

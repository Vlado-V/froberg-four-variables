module

public import FrobergFour.Mixed.TwoDegreeReduction
public import FrobergFour.Mixed.PfaffianGeometryRetained
public import FrobergFour.IncidenceChart

/-! The weighted skew tensor representation of a Koszul boundary. -/

@[expose] public section

noncomputable section

open scoped BigOperators Matrix

namespace FrobergFourMixed

open Matrix

variable {K : Type*} [Field K] {n r : ℕ}

private theorem sum_pair_first {R : Type*} [AddCommMonoid R]
    (g : Fin r → Fin r → R) (i : Fin r) :
    (∑ p : KoszulPair r, if i = p.val.1 then g p.val.1 p.val.2 else 0) =
      ∑ j : Fin r, if i < j then g i j else 0 := by
  classical
  simp only [← Finset.sum_filter]
  apply Finset.sum_bij (fun p _ => p.val.2)
  · intro p hp
    have h := (Finset.mem_filter.mp hp).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa only [h] using p.property⟩
  · intro p hp q hq h
    exact Subtype.ext (Prod.ext
      ((Finset.mem_filter.mp hp).2.symm.trans (Finset.mem_filter.mp hq).2) h)
  · intro j hj
    exact ⟨⟨(i,j), (Finset.mem_filter.mp hj).2⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩
  · intro p hp
    rw [(Finset.mem_filter.mp hp).2]

private theorem sum_pair_second {R : Type*} [AddCommMonoid R]
    (g : Fin r → Fin r → R) (i : Fin r) :
    (∑ p : KoszulPair r, if i = p.val.2 then g p.val.1 p.val.2 else 0) =
      ∑ j : Fin r, if j < i then g j i else 0 := by
  classical
  simp only [← Finset.sum_filter]
  apply Finset.sum_bij (fun p _ => p.val.1)
  · intro p hp
    have h := (Finset.mem_filter.mp hp).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa only [h] using p.property⟩
  · intro p hp q hq h
    exact Subtype.ext (Prod.ext h
      ((Finset.mem_filter.mp hp).2.symm.trans (Finset.mem_filter.mp hq).2))
  · intro j hj
    exact ⟨⟨(j,i), (Finset.mem_filter.mp hj).2⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩
  · intro p hp
    rw [(Finset.mem_filter.mp hp).2]

def skewTensorKoszulCofactors {e : Fin r → ℕ} {t : ℕ}
    (Z : Matrix (Fin r) (Fin r) (Poly K n))
    (hdeg : ∀ i j, Z i j ∈ Multipliers K n (e i + e j) t)
    (p : KoszulPair r) : Multipliers K n (e p.val.1 + e p.val.2) t :=
  ⟨Z p.val.1 p.val.2, hdeg _ _⟩

theorem koszulBoundary_skewTensor_val [CharZero K] {e : Fin r → ℕ}
    (f : (i : Fin r) → Forms K n (e i)) (t : ℕ)
    (Z : Matrix (Fin r) (Fin r) (Poly K n)) (hZ : Zᵀ = -Z)
    (hdeg : ∀ i j, Z i j ∈ Multipliers K n (e i + e j) t)
    (i : Fin r) :
    (koszulBoundary f t (skewTensorKoszulCofactors Z hdeg) i).val =
      ∑ j, Z i j * (f j).val := by
  classical
  rw [koszulBoundary_val]
  change (∑ p : KoszulPair r,
    ((if i = p.val.1 then (f p.val.2).val * Z p.val.1 p.val.2 else 0) -
      (if i = p.val.2 then (f p.val.1).val * Z p.val.1 p.val.2 else 0))) = _
  rw [Finset.sum_sub_distrib, sum_pair_first (fun i j => (f j).val * Z i j),
    sum_pair_second (fun j i => (f j).val * Z j i), ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rcases lt_trichotomy i j with hij | hij | hji
  · simp [hij, not_lt_of_gt hij, mul_comm]
  · subst j
    have hd := FrobergFour.Incidence.skew_diag_zero Z hZ i
    simp [hd]
  · have hz := congrFun (congrFun hZ i) j
    change Z j i = -Z i j at hz
    simp [not_lt_of_gt hji, hji, hz, mul_comm]

/-- The coefficient vector obtained from a weighted skew tensor is an
boundary on the corresponding list of homogeneous generators. -/
theorem mem_koszulBoundary_of_skew_tensor [CharZero K] {e : Fin r → ℕ}
    (f : (i : Fin r) → Forms K n (e i)) (t : ℕ)
    (Z : Matrix (Fin r) (Fin r) (Poly K n)) (hZ : Zᵀ = -Z)
    (hdeg : ∀ i j, Z i j ∈ Multipliers K n (e i + e j) t)
    (a : (i : Fin r) → Multipliers K n (e i) t)
    (ha : (fun i => (a i).val) = Z *ᵥ (fun j => (f j).val)) :
    a ∈ (koszulBoundary f t).range := by
  refine ⟨skewTensorKoszulCofactors Z hdeg, ?_⟩
  funext i
  apply Subtype.ext
  rw [koszulBoundary_skewTensor_val f t Z hZ hdeg]
  exact (congrFun ha i).symm

private theorem retainedIdeal_eq_masked {e : Fin r → ℕ}
    (f : (i : Fin r) → Forms K n (e i)) (T : Set (Fin r)) [DecidablePred (· ∈ T)] :
    retainedIdeal f T = degreeIdeal K n e (fun i => if i ∈ T then f i else 0) := by
  apply le_antisymm
  · apply Ideal.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact Ideal.subset_span ⟨i.val, by simp [i.property]⟩
  · apply Ideal.span_le.mpr
    rintro _ ⟨i, rfl⟩
    change ((if i ∈ T then f i else 0) : Forms K n (e i)).val ∈ retainedIdeal f T
    by_cases hi : i ∈ T
    · rw [ite_eq_left hi]
      exact Ideal.subset_span ⟨⟨i, hi⟩, rfl⟩
    · simp [hi]

theorem projectMultiplier_add_left {s d t : ℕ} (h : s ≤ t) (p : Poly K n) :
    (projectMultiplier (s + d) t p).val = (projectMultiplier d (t - s) p).val := by
  have hEquiv : s + d ≤ t ↔ d ≤ t - s := by omega
  have hSub : t - (s + d) = t - s - d := by omega
  simp only [projectMultiplier, hEquiv, hSub]

/-- If an unretained coefficient belongs to the retained ideal, remove it
by a genuine degreewise Koszul boundary. The new coefficients of this
boundary lie in every ideal containing all the original generators. -/
theorem exists_boundary_cancel_unretained [CharZero K] {e : Fin r → ℕ}
    (f : (i : Fin r) → Forms K n (e i)) (t : ℕ) (T : Set (Fin r))
    (x : (i : Fin r) → Multipliers K n (e i) t)
    (hx : ∀ i, i ∉ T → (x i).val ∈ retainedIdeal f T)
    (J : Ideal (Poly K n)) (hJ : ∀ i, (f i).val ∈ J) :
    ∃ b ∈ (koszulBoundary f t).range, (∀ i, i ∉ T → b i = x i) ∧
      ∀ i, (b i).val ∈ J := by
  classical
  let g : (i : Fin r) → Forms K n (e i) := fun i => if i ∈ T then f i else 0
  have hRow (i : Fin r) :
      ∃ C : (j : Fin r) → Multipliers K n (e i + e j) t,
        (∀ j, j ∉ T → (C j).val = 0) ∧
        (i ∈ T → ∀ j, (C j).val = 0) ∧
        (i ∉ T → ∑ j, (C j).val * (f j).val = (x i).val) := by
    by_cases hi : i ∈ T
    · exact ⟨0, by simp, by simp, fun h => (h hi).elim⟩
    by_cases hti : e i ≤ t
    · have hix : (x i).val.IsHomogeneous (t - e i) := by
        simpa [Multipliers, hti] using (x i).property
      have hMem : (x i).val ∈ degreeIdeal K n e g := by
        rw [← retainedIdeal_eq_masked f T]
        exact hx i hi
      obtain ⟨z, hz⟩ := Ideal.mem_span_range_iff_exists_fun.mp hMem
      let C : (j : Fin r) → Multipliers K n (e i + e j) t := fun j =>
        if j ∈ T then projectMultiplier (e i + e j) t (z j) else 0
      refine ⟨C, fun j hj => by simp [C, hj], fun h => (hi h).elim, fun _ => ?_⟩
      have h := congrArg (MvPolynomial.homogeneousComponent (t - e i)) hz
      rw [map_sum, MvPolynomial.homogeneousComponent_eq_self hix] at h
      rw [← h]
      apply Finset.sum_congr rfl
      intro j _
      by_cases hj : j ∈ T
      · rw [show (C j).val = (projectMultiplier (e i + e j) t (z j)).val by simp [C, hj],
          projectMultiplier_add_left hti, mul_comm _ (f j).val]
        have hg : (g j).val = (f j).val := by simp [g, hj]
        rw [hg, mul_comm (z j), homogeneousComponent_mul_project]
      · simp [C, g, hj]
    · have hz : (x i).val = 0 := by simpa [Multipliers, hti] using (x i).property
      exact ⟨0, by simp, by simp, by simp [hz]⟩
  choose C hC using hRow
  let A : Matrix (Fin r) (Fin r) (Poly K n) := fun i j => (C i j).val
  let Z := A - Aᵀ
  have hZ : Zᵀ = -Z := by simp [Z, Matrix.transpose_sub, neg_sub]
  have hDeg (i j : Fin r) : Z i j ∈ Multipliers K n (e i + e j) t := by
    change (C i j).val - (C j i).val ∈ _
    exact Submodule.sub_mem _ (C i j).property
      (by simpa only [Nat.add_comm (e j) (e i)] using (C j i).property)
  let b := koszulBoundary f t (skewTensorKoszulCofactors Z hDeg)
  have hB (i : Fin r) : (b i).val = ∑ j, Z i j * (f j).val :=
    koszulBoundary_skewTensor_val f t Z hZ hDeg i
  refine ⟨b, ⟨skewTensorKoszulCofactors Z hDeg, rfl⟩, ?_, ?_⟩
  · intro i hi
    apply Subtype.ext
    rw [hB, ← (hC i).2.2 hi]
    apply Finset.sum_congr rfl
    intro j _
    change ((C i j).val - (C j i).val) * (f j).val = _
    rw [(hC j).1 i hi, sub_zero]
  · intro i
    rw [hB]
    exact Ideal.sum_mem _ (fun j _ => Ideal.mul_mem_left _ _ (hJ j))

end FrobergFourMixed

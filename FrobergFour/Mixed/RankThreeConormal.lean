module

public import FrobergFour.Mixed.ConormalRelationLift
public import FrobergFour.Mixed.FilteredChartResidue
public import FrobergFour.Mixed.PfaffianGeometryGrading

/-! Lifting conormal relations for a section of a rank-three kernel bundle. -/

@[expose] public section

noncomputable section

open scoped BigOperators

namespace FrobergFour.Mixed.RankThree

open FrobergFourMixed MvPolynomial

variable {K E : Type*} [Field K] [Field E] [Algebra K E]
variable {I J : Type*} [Fintype I] [Fintype J] {n : ℕ}

/-- Surjectivity on global sections puts the row coefficients of a conormal
tuple in their complementary residue degrees. -/
theorem rowCoefficients_mem_residueOrthogonal
    (φ : Poly K n →ₐ[K] E) (ρ : E →ₗ[K] K)
    (e : I → ℕ) (s : J → ℕ) (A : Matrix J I (Poly K n))
    (hSections : ∀ z : (j : J) → Forms K n (s j),
      ∃ v : (i : I) → Forms K n (e i),
        ∀ j, ∑ i, A j i * (v i).val = (z j).val)
    (u : J → E)
    (hx : ∀ i, (∑ j, φ (A j i) * u j) ∈
      residueOrthogonal ρ (chartFormEvaluation φ (e i)).range) :
    ∀ j, u j ∈ residueOrthogonal ρ (chartFormEvaluation φ (s j)).range := by
  classical
  intro j
  apply (mem_residueOrthogonal _ _ _).2
  rintro _ ⟨z, rfl⟩
  let Z (k : J) : Forms K n (s k) := (Pi.single (M := fun k => Forms K n (s k)) j z) k
  obtain ⟨v, hv⟩ := hSections Z
  have hprod :
      chartFormEvaluation φ (s j) z * u j =
        ∑ i, φ (v i).val * ∑ k, φ (A k i) * u k := by
    calc
      _ = ∑ k, φ (Z k).val * u k := by
        rw [Finset.sum_eq_single j]
        · simp [Z]
        · intro k _ hk
          simp [Z, Pi.single_eq_of_ne hk]
        · simp
      _ = ∑ k, ∑ i, φ (v i).val * (φ (A k i) * u k) := by
        apply Finset.sum_congr rfl
        intro k _
        rw [← hv k, map_sum, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro i _
        rw [map_mul]
        ring
      _ = _ := by
        simp_rw [Finset.mul_sum]
        exact Finset.sum_comm
  rw [hprod, map_sum]
  apply Finset.sum_eq_zero
  intro i _
  exact (mem_residueOrthogonal _ _ _).1 (hx i) _ ⟨v i, rfl⟩

/-- The row representation of an orthogonal conormal tuple lifts to
a homogeneous polynomial relation with the prescribed point values. -/
theorem exists_liftedRowRelation
    (φ : Poly K n →ₐ[K] E) (ρ : E →ₗ[K] K)
    {m b : ℕ} (e : Fin m → ℕ) (s : Fin b → ℕ) (τ : ℕ)
    (f : (i : Fin m) → Forms K n (e i)) (A : Matrix (Fin b) (Fin m) (Poly K n))
    (hA : MatrixHasShifts A.transpose e s)
    (hRows : ∀ j, ∑ i, (f i).val * A j i = 0)
    (hSections : ∀ z : (j : Fin b) → Forms K n (s j),
      ∃ v : (i : Fin m) → Forms K n (e i),
        ∀ j, ∑ i, A j i * (v i).val = (z j).val)
    (hDual : ∀ d, residueOrthogonal ρ (chartFormEvaluation φ d).range =
      (φ.toLinearMap.comp (Multipliers K n d τ).subtype).range)
    (u : Fin b → E)
    (hx : ∀ i, (∑ j, φ (A j i) * u j) ∈
      residueOrthogonal ρ (chartFormEvaluation φ (e i)).range) :
    (fun i => ∑ j, φ (A j i) * u j) ∈ ChartRelationImage φ f τ := by
  classical
  have hu := rowCoefficients_mem_residueOrthogonal φ ρ e s A hSections u hx
  simp_rw [hDual] at hu
  choose U hU using hu
  let x := shiftedMatrixMap A.transpose e s τ U
  have hval (i : Fin m) : (x i).val = ∑ j, A j i * (U j).val :=
    congrFun (shiftedMatrixMap_val hA τ U) i
  have hk : x ∈ (multiplication f τ).ker := by
    apply LinearMap.mem_ker.mpr
    apply Subtype.ext
    rw [multiplication_val, Submodule.coe_zero]
    simp_rw [hval, Finset.mul_sum]
    rw [Finset.sum_comm]
    simp_rw [← mul_assoc, ← Finset.sum_mul, hRows, zero_mul, Finset.sum_const_zero]
  refine ⟨⟨x, hk⟩, ?_⟩
  funext i
  rw [chartRelationEvaluation_apply]
  change φ (x i).val = _
  rw [hval, map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_mul]
  exact congrArg (φ (A j i) * ·) (hU j)

/-- When the tail forms are combinations of the auxiliary coordinates, a
lift of the auxiliary coefficients can be substituted into the relation.
The residual discrepancies are absorbed by the retained forms. -/
theorem substituteAuxiliaryRelations
    {R : Type*} [CommRing R] {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    (f x : A → R) (g z : B → R) (y : C → R) (M : B → C → R) (H : B → A → R)
    (hRelation : (∑ i, f i * x i) + (∑ j, g j * z j) = 0)
    (hDiscrepancy : ∀ j, z j - (∑ k, M j k * y k) = ∑ i, f i * H j i) :
    (∑ i, f i * (x i + ∑ j, g j * H j i)) +
      (∑ k, (∑ j, M j k * g j) * y k) = 0 := by
  have hAux :
      (∑ j, g j * z j) =
        (∑ k, (∑ j, M j k * g j) * y k) +
          (∑ i, f i * ∑ j, g j * H j i) := by
    calc
      _ = ∑ j, g j * ((∑ k, M j k * y k) + ∑ i, f i * H j i) := by
        apply Finset.sum_congr rfl
        intro j _
        rw [← hDiscrepancy]
        ring
      _ = _ := by
        simp only [mul_add, Finset.sum_add_distrib]
        congr 1
        · simp_rw [Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro k _
          apply Finset.sum_congr rfl
          intro j _
          ring
        · simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro i _
          apply Finset.sum_congr rfl
          intro j _
          ring
  simp only [mul_add, Finset.sum_add_distrib]
  rw [add_assoc, add_comm (∑ i, f i * ∑ j, g j * H j i), ← hAux]
  exact hRelation

attribute [local instance] MvPolynomial.gradedAlgebra

/-- Homogeneous projection turns the substituted polynomial relation into a
graded relation. Corrections belonging to the point ideal disappear under
evaluation, so the point values of the retained and added coefficients agree
with their prescribed lifts. -/
theorem chartRelationImage_of_lift_and_auxiliaryCorrection
    (φ : Poly K n →ₐ[K] E) {m c k r : ℕ} (ι : Fin r ≃ Fin m ⊕ Fin k)
    (τ : ℕ) (a : Fin m → ℕ) (d : Fin k → ℕ)
    (f : (i : Fin m) → Forms K n (a i)) (g : Fin c → Poly K n)
    (B : Matrix (Fin c) (Fin k) (Poly K n))
    (F : (i : Fin r) → Forms K n (Sum.elim a d (ι i)))
    (hF : ∀ i, (F i).val =
      Sum.elim (fun j => (f j).val) (fun l => ∑ j, B j l * g j) (ι i))
    (x : (i : Fin m) → Multipliers K n (a i) τ) (z : Fin c → Poly K n)
    (y : (l : Fin k) → Multipliers K n (d l) τ)
    (Q : Ideal (Poly K n)) (hQ : Q.IsHomogeneous (Forms K n))
    (hφ : ∀ p ∈ Q, φ p = 0) (hg : ∀ j, g j ∈ Q)
    (hRelation : (∑ i, (f i).val * (x i).val) + (∑ j, g j * z j) = 0)
    (hDiscrepancy : ∀ j, z j - (∑ l, B j l * (y l).val) ∈
      Ideal.span (Set.range (fun i => (f i).val))) :
    (fun i => Sum.elim (fun j => φ (x j).val) (fun l => φ (y l).val) (ι i))
      ∈ ChartRelationImage φ F τ := by
  classical
  have hCoeff (j : Fin c) : ∃ h : Fin m → Poly K n,
      z j - (∑ l, B j l * (y l).val) = ∑ i, (f i).val * h i := by
    obtain ⟨h, e⟩ := Ideal.mem_span_range_iff_exists_fun.mp (hDiscrepancy j)
    exact ⟨h, by simpa only [mul_comm (h _)] using e.symm⟩
  choose H hH using hCoeff
  let P (i : Fin m) : Poly K n := ∑ j, g j * H j i
  have hP (i : Fin m) : P i ∈ Q :=
    Q.sum_mem fun j _ => Ideal.mul_mem_right _ _ (hg j)
  let w (i : Fin r) : Poly K n :=
    Sum.elim (fun j => (x j).val + P j) (fun l => (y l).val) (ι i)
  have hw : ∑ i, (F i).val * w i = 0 := by
    simp_rw [hF, w]
    let summand (i : Fin m ⊕ Fin k) : Poly K n :=
      Sum.elim (fun j => (f j).val) (fun l => ∑ j, B j l * g j) i *
        Sum.elim (fun j => (x j).val + P j) (fun l => (y l).val) i
    change (∑ i, summand (ι i)) = 0
    rw [ι.sum_comp, Fintype.sum_sum_type]
    exact substituteAuxiliaryRelations (fun i => (f i).val) (fun i => (x i).val) g z
      (fun l => (y l).val) B H hRelation hH
  let v (i : Fin r) := projectMultiplier (Sum.elim a d (ι i)) τ (w i)
  have hv : v ∈ (multiplication F τ).ker := by
    apply LinearMap.mem_ker.mpr
    apply Subtype.ext
    rw [multiplication_val, Submodule.coe_zero]
    have hproj := congrArg (MvPolynomial.homogeneousComponent τ) hw
    simpa only [map_sum, homogeneousComponent_mul_project, map_zero] using hproj
  refine ⟨⟨v, hv⟩, ?_⟩
  funext i
  rw [chartRelationEvaluation_apply]
  change φ (projectMultiplier _ τ ((Sum.elim _ _ (ι i)))).val = _
  generalize ι i = label
  cases label with
  | inl j =>
    simp only [Sum.elim_inl]
    have hproj : projectMultiplier (a j) τ ((x j).val + P j) =
        x j + projectMultiplier (a j) τ (P j) := by
      apply Subtype.ext
      change ((projectMultiplierLinear (a j) τ) ((x j).val + P j)).val = _
      rw [map_add]
      change (projectMultiplier (a j) τ (x j).val).val + _ = _
      rw [projectMultiplier_val_eq_self]
      rfl
    have hvan : φ (projectMultiplier (a j) τ (P j)).val = 0 := by
      apply hφ
      change (if a j ≤ τ then MvPolynomial.homogeneousComponent (τ - a j) (P j) else 0) ∈ Q
      split_ifs
      · exact homogeneousComponent_mem_of_mem hQ (hP j) _
      · exact Q.zero_mem
    rw [hproj, Submodule.coe_add, map_add, hvan, add_zero]
  | inr l =>
    simp only [Sum.elim_inr, projectMultiplier_val_eq_self]

/-- A lifted conormal relation only needs the product of a tail cofactor and
a replacement matrix entry in the common auxiliary cofactor degree. -/
theorem auxiliaryCombination_mem_complement
    {L : Type*} [Fintype L]
    (φ : Poly K n →ₐ[K] E) (ρ : E →ₗ[K] K)
    (τ p : ℕ) (d : L → ℕ) (B : L → Poly K n)
    (hp : ∀ l, p ≤ d l) (hB : ∀ l, (B l).IsHomogeneous (d l - p))
    (w : L → E) (hw : ∀ l, w l ∈ affineGrade φ ((τ : ℤ) - d l))
    (hDual : residueOrthogonal ρ (chartFormEvaluation φ p).range =
      affineGrade φ ((τ : ℤ) - p)) :
    (∑ l, φ (B l) * w l) ∈ residueOrthogonal ρ (chartFormEvaluation φ p).range := by
  rw [hDual]
  refine Submodule.sum_mem _ ?_
  intro l _
  have hBl : φ (B l) ∈ affineGrade φ ((d l - p : ℕ) : ℤ) := by
    rw [affineGrade_nat]
    exact ⟨⟨B l, hB l⟩, rfl⟩
  have hprod := affineGrade_mul φ hBl (hw l)
  have hdegree : ((d l - p : ℕ) : ℤ) + ((τ : ℤ) - d l) = (τ : ℤ) - p := by
    rw [Int.ofNat_sub (hp l)]
    omega
  rwa [hdegree] at hprod

/-- The row description of the conormal kernel and the low-degree
point ideal give the lift in (4.4) at the complementary degree. -/
theorem conormal_residue_le_chartRelationImage_of_rows
    (φ : Poly K n →ₐ[K] E) (ρ : E →ₗ[K] K)
    {m c k b u r : ℕ} (ι : Fin r ≃ Fin m ⊕ Fin k) (κ : Fin u ≃ Fin m ⊕ Fin c)
    (τ p : ℕ) (a : Fin m → ℕ) (d : Fin k → ℕ)
    (f : (i : Fin m) → Forms K n (a i)) (g : Fin c → Poly K n)
    (B : Matrix (Fin c) (Fin k) (Poly K n))
    (hB : MatrixHasShifts B (fun _ => p) d) (hp : ∀ l, p ≤ d l)
    (F : (i : Fin r) → Forms K n (Sum.elim a d (ι i)))
    (hF : ∀ i, (F i).val =
      Sum.elim (fun j => (f j).val) (fun l => ∑ j, B j l * g j) (ι i))
    (S : (i : Fin u) → Forms K n (Sum.elim a (fun _ => p) (κ i)))
    (hS : ∀ i, (S i).val = Sum.elim (fun j => (f j).val) g (κ i))
    (s : Fin b → ℕ) (A : Matrix (Fin b) (Fin u) (Poly K n))
    (hA : MatrixHasShifts A.transpose (fun i => Sum.elim a (fun _ => p) (κ i)) s)
    (hRows : ∀ j, ∑ i, (S i).val * A j i = 0)
    (hSections : ∀ z : (j : Fin b) → Forms K n (s j),
      ∃ v : (i : Fin u) → Forms K n (Sum.elim a (fun _ => p) (κ i)),
        ∀ j, ∑ i, A j i * (v i).val = (z j).val)
    (hDual : ∀ d, residueOrthogonal ρ (chartFormEvaluation φ d).range =
      (φ.toLinearMap.comp (Multipliers K n d τ).subtype).range)
    (Q : Ideal (Poly K n)) (hQ : Q.IsHomogeneous (Forms K n))
    (hφ : ∀ q ∈ Q, φ q = 0) (hg : ∀ j, g j ∈ Q)
    (hLow : ∀ z : Multipliers K n p τ, φ z.val = 0 →
      z.val ∈ Ideal.span (Set.range (fun i => (f i).val)))
    (H : Submodule E (Fin r → E))
    (hConormal : ∀ w ∈ H, ∃ v : Fin b → E, ∀ i,
      (∑ j, φ (A j i) * v j) =
        Sum.elim (fun j => w (ι.symm (.inl j)))
          (fun j => ∑ l, φ (B j l) * w (ι.symm (.inr l))) (κ i)) :
    ChartResidueSubspace φ (fun i => Sum.elim a d (ι i)) H ρ ≤ ChartRelationImage φ F τ := by
  classical
  intro w hw
  have hW (i : Fin r) : w i ∈
      residueOrthogonal ρ (chartFormEvaluation φ (Sum.elim a d (ι i))).range :=
    Submodule.mem_pi.mp hw.2 i (Set.mem_univ i)
  have hi (j : Fin m) :
      w (ι.symm (.inl j)) ∈ residueOrthogonal ρ (chartFormEvaluation φ (a j)).range := by
    simpa using hW (ι.symm (.inl j))
  have hj (l : Fin k) :
      w (ι.symm (.inr l)) ∈ residueOrthogonal ρ (chartFormEvaluation φ (d l)).range := by
    simpa using hW (ι.symm (.inr l))
  have hAux (j : Fin c) : (∑ l, φ (B j l) * w (ι.symm (.inr l))) ∈
      residueOrthogonal ρ (chartFormEvaluation φ p).range := by
    apply auxiliaryCombination_mem_complement φ ρ τ p d (B j) hp
    · intro l
      change B j l ∈ Forms K n (d l - p)
      simpa only [Multipliers, ite_eq_left (hp l)] using hB j l
    · intro l
      rw [affineGrade_multipliers, ← hDual]
      exact hj l
    · rw [affineGrade_multipliers, hDual]
  obtain ⟨v, hv⟩ := hConormal w hw.1
  have hOrth (i : Fin u) : (∑ j, φ (A j i) * v j) ∈
      residueOrthogonal ρ (chartFormEvaluation φ (Sum.elim a (fun _ => p) (κ i))).range := by
    rw [hv i]
    cases h : κ i with
    | inl j => exact hi j
    | inr j => exact hAux j
  obtain ⟨relation, hval⟩ := exists_liftedRowRelation φ ρ _ s τ S A hA hRows hSections hDual v hOrth
  let x (i : Fin m) : Multipliers K n (a i) τ :=
    (projectMultiplier (a i) τ (relation.val (κ.symm (.inl i))).val)
  let z (j : Fin c) : Multipliers K n p τ :=
    (projectMultiplier p τ (relation.val (κ.symm (.inr j))).val)
  have hx (i : Fin m) : (x i).val = (relation.val (κ.symm (.inl i))).val := by
    apply projectMultiplier_val_eq_self
      (x := ⟨(relation.val (κ.symm (.inl i))).val, by
        simpa using (relation.val (κ.symm (.inl i))).property⟩)
  have hz (j : Fin c) : (z j).val = (relation.val (κ.symm (.inr j))).val := by
    apply projectMultiplier_val_eq_self
      (x := ⟨(relation.val (κ.symm (.inr j))).val, by
        simpa using (relation.val (κ.symm (.inr j))).property⟩)
  have hRx (i : Fin m) : φ (x i).val = w (ι.symm (.inl i)) := by
    rw [hx, ← chartRelationEvaluation_apply φ S τ, hval]
    simpa only [Equiv.apply_symm_apply, Sum.elim_inl] using hv (κ.symm (.inl i))
  have hRz (j : Fin c) : φ (z j).val = ∑ l, φ (B j l) * w (ι.symm (.inr l)) := by
    rw [hz, ← chartRelationEvaluation_apply φ S τ, hval]
    simpa only [Equiv.apply_symm_apply, Sum.elim_inr] using hv (κ.symm (.inr j))
  simp_rw [hDual] at hj
  choose y hy using hj
  change ∀ l, φ (y l).val = w (ι.symm (.inr l)) at hy
  let Z := shiftedMatrixMap B (fun _ => p) d τ y
  have hZ (j : Fin c) : (Z j).val = ∑ l, B j l * (y l).val :=
    congrFun (shiftedMatrixMap_val hB τ y) j
  have hDiff (j : Fin c) : (z j).val - ∑ l, B j l * (y l).val ∈
      Ideal.span (Set.range (fun i => (f i).val)) := by
    rw [← hZ j]
    apply hLow (z j - Z j)
    change φ ((z j).val - (Z j).val) = 0
    rw [map_sub, hRz, hZ, map_sum]
    simp_rw [map_mul, hy, sub_self]
  have hR :
      (∑ i, (f i).val * (x i).val) + (∑ j, g j * (z j).val) = 0 := by
    have hR := congrArg Subtype.val (LinearMap.mem_ker.mp relation.property)
    rw [multiplication_val, Submodule.coe_zero] at hR
    rw [← κ.symm.sum_comp, Fintype.sum_sum_type] at hR
    simpa only [hS, Equiv.apply_symm_apply, Sum.elim_inl, Sum.elim_inr, hx, hz] using hR
  convert chartRelationImage_of_lift_and_auxiliaryCorrection φ ι τ a d f g B F hF
    x (fun j => (z j).val) y Q hQ hφ hg hR hDiff using 1
  funext i
  rw [← ι.symm_apply_apply i]
  cases ι i
  · simp only [Equiv.apply_symm_apply, Sum.elim_inl, hRx]
  · simp only [Equiv.apply_symm_apply, Sum.elim_inr, hy]

/-- Transport the graded lifting statement to degree arrays indexed by
the original lists of generators. -/
theorem conormal_residue_le_chartRelationImage_of_rows_reindexed
    (φ : Poly K n →ₐ[K] E) (ρ : E →ₗ[K] K)
    {m c k b u r : ℕ} (ι : Fin r ≃ Fin m ⊕ Fin k) (κ : Fin u ≃ Fin m ⊕ Fin c)
    (τ p : ℕ) (a : Fin m → ℕ) (d : Fin k → ℕ)
    (D : Fin r → ℕ) (e : Fin u → ℕ)
    (hD : D = fun i => Sum.elim a d (ι i))
    (he : e = fun i => Sum.elim a (fun _ => p) (κ i))
    (f : (i : Fin m) → Forms K n (a i)) (g : Fin c → Poly K n)
    (B : Matrix (Fin c) (Fin k) (Poly K n))
    (hB : MatrixHasShifts B (fun _ => p) d) (hp : ∀ l, p ≤ d l)
    (F : (i : Fin r) → Forms K n (D i))
    (hF : ∀ i, (F i).val =
      Sum.elim (fun j => (f j).val) (fun l => ∑ j, B j l * g j) (ι i))
    (S : (i : Fin u) → Forms K n (e i))
    (hS : ∀ i, (S i).val = Sum.elim (fun j => (f j).val) g (κ i))
    (s : Fin b → ℕ) (A : Matrix (Fin b) (Fin u) (Poly K n))
    (hA : MatrixHasShifts A.transpose e s)
    (hRows : ∀ j, ∑ i, (S i).val * A j i = 0)
    (hSections : ∀ z : (j : Fin b) → Forms K n (s j),
      ∃ v : (i : Fin u) → Forms K n (e i),
        ∀ j, ∑ i, A j i * (v i).val = (z j).val)
    (hDual : ∀ d, residueOrthogonal ρ (chartFormEvaluation φ d).range =
      (φ.toLinearMap.comp (Multipliers K n d τ).subtype).range)
    (Q : Ideal (Poly K n)) (hQ : Q.IsHomogeneous (Forms K n))
    (hφ : ∀ q ∈ Q, φ q = 0) (hg : ∀ j, g j ∈ Q)
    (hLow : ∀ z : Multipliers K n p τ, φ z.val = 0 →
      z.val ∈ Ideal.span (Set.range (fun i => (f i).val)))
    (H : Submodule E (Fin r → E))
    (hConormal : ∀ w ∈ H, ∃ v : Fin b → E, ∀ i,
      (∑ j, φ (A j i) * v j) =
        Sum.elim (fun j => w (ι.symm (.inl j)))
          (fun j => ∑ l, φ (B j l) * w (ι.symm (.inr l))) (κ i)) :
    ChartResidueSubspace φ D H ρ ≤ ChartRelationImage φ F τ := by
  subst D
  subst e
  exact conormal_residue_le_chartRelationImage_of_rows φ ρ ι κ τ p a d f g B hB hp F hF
    S hS s A hA hRows hSections hDual Q hQ hφ hg hLow H hConormal

/-- Once the orthogonal conormal relations lift at the complementary
degree, the first variation is maximal rank at the tested degree. -/
theorem generic_vanish_of_rankThreeLift [CharZero K]
    {r : ℕ} {d : Fin r → ℕ}
    (φ : Poly K n →ₐ[K] E) (l : Forms K n 1) (hl : φ l.val = 1)
    (f : (i : Fin r) → Forms K n (d i)) (τ t : ℕ) (ht : τ < t)
    (hfull : Function.Surjective (chartFormEvaluation φ t))
    (hker : (chartFormEvaluation φ t).ker = (multiplication f t).range)
    (hrel : (chartRelationEvaluation φ f t).ker ≤
      (koszulBoundary f t).range.comap (multiplication f t).ker.subtype)
    (H : Submodule E (Fin r → E)) (ρ : E →ₗ[K] K) (hρ : ρ ≠ 0)
    (hUH : ChartRelationImage φ f t ≤ H.restrictScalars K)
    (hLift : ChartResidueSubspace φ d H ρ ≤ ChartRelationImage φ f τ) :
    genericHilbertFunction n d t = 0 ∨ genericFirstKoszulHomology n d t = 0 := by
  let _ : Module.Finite K E := Module.Finite.of_surjective _ hfull
  obtain ⟨hWU, hGW⟩ := conormal_residue_lift_stability φ f H ρ τ t ht l hl hLift
  exact generic_vanish_of_conormal φ l hl f t hfull hker hrel H ρ hρ hUH hWU hGW

end FrobergFour.Mixed.RankThree

module

public import FrobergFour.Toeplitz
public import Mathlib.LinearAlgebra.Isomorphisms

/-! The balanced split witness in Section 7 of revision d3706ec3. -/

@[expose] public section

noncomputable section
namespace FrobergFour.CommonDeletion
open MvPolynomial Matrix
variable (K : Type*) [Field K]

abbrev Ring := Toeplitz.Ring K
abbrev Row (p q : ℕ) := Fin p ⊕ Fin q
abbrev Column (p q : ℕ) := Row p q ⊕ Fin 6
abbrev SplitColumn (p q : ℕ) := Fin (p + 3) ⊕ Fin (q + 3)
def Balanced (p q : ℕ) : Prop := p = q ∨ p = q + 1

def cubicVariable (a : ℤ) : Ring K :=
  if h : 0 ≤ a ∧ a < 4 then X ⟨a.toNat, by omega⟩ else 0

theorem cubicVariable_homogeneous (a : ℤ) : (cubicVariable K a).IsHomogeneous 1 := by
  unfold cubicVariable
  split
  · exact MvPolynomial.isHomogeneous_X K _
  · exact (MvPolynomial.homogeneousSubmodule (Fin 4) K 1).zero_mem

theorem matrix_eq_variable (p : ℕ) (i : Fin p) (j : Fin (p + 3)) :
    Toeplitz.matrix K p i j = cubicVariable K ((j.val : ℤ) - i.val) := by
  unfold Toeplitz.matrix cubicVariable
  split
  next h =>
    have h' : 0 ≤ (j.val : ℤ) - i.val ∧ (j.val : ℤ) - i.val < 4 := by omega
    rw [dite_eq_left h']
    congr 1
    apply Fin.ext
    dsimp
    omega
  next h =>
    have h' : ¬(0 ≤ (j.val : ℤ) - i.val ∧ (j.val : ℤ) - i.val < 4) := by omega
    rw [dite_eq_right h']

def offDiagonal (p q : ℕ) : Matrix (Fin p) (Fin q) (Ring K) :=
  fun u v => cubicVariable K ((q : ℤ) + 1 - u.val - v.val)

def alternatingBlock (p q : ℕ) : Matrix (Row p q) (Row p q) (Ring K) :=
  Matrix.fromBlocks 0 (offDiagonal K p q) (-(offDiagonal K p q).transpose) 0

theorem alternatingBlock_skew (p q : ℕ) :
    (alternatingBlock K p q).transpose = -alternatingBlock K p q := by
  ext i j
  cases i <;> cases j <;> simp [alternatingBlock]

theorem alternatingBlock_diagonal (p q : ℕ) (i : Row p q) :
    alternatingBlock K p q i i = 0 := by cases i <;> rfl

theorem alternatingBlock_homogeneous (p q : ℕ) (i j : Row p q) :
    (alternatingBlock K p q i j).IsHomogeneous 1 := by
  cases i with
  | inl u =>
    cases j with
    | inl v => exact (MvPolynomial.homogeneousSubmodule (Fin 4) K 1).zero_mem
    | inr v => exact cubicVariable_homogeneous K _
  | inr v =>
    cases j with
    | inl u => exact (cubicVariable_homogeneous K _).neg
    | inr u => exact (MvPolynomial.homogeneousSubmodule (Fin 4) K 1).zero_mem

/-- Exterior column three is U_(q+3) in the odd case and V_1 in the even case. -/
def exteriorColumns (p q : ℕ) : Matrix (Row p q) (Fin 6) (Ring K)
  | Sum.inl u => ![cubicVariable K (-(u.val : ℤ)), cubicVariable K (1 - (u.val : ℤ)),
      cubicVariable K ((q : ℤ) + 2 - u.val),
      if p = q then 0 else cubicVariable K ((q : ℤ) + 3 - u.val), 0, 0]
  | Sum.inr v => ![0, 0, 0, if p = q then cubicVariable K (1 - (v.val : ℤ)) else 0,
      cubicVariable K (-(v.val : ℤ)), cubicVariable K ((q : ℤ) + 2 - v.val)]

def matrix (p q : ℕ) : Matrix (Row p q) (Column p q) (Ring K) :=
  fun i j => Sum.elim (alternatingBlock K p q i) (exteriorColumns K p q i) j

theorem exteriorColumns_homogeneous (p q : ℕ) (i : Row p q) (j : Fin 6) :
    (exteriorColumns K p q i j).IsHomogeneous 1 := by
  cases i <;> fin_cases j <;> dsimp [exteriorColumns]
  all_goals first
    | exact cubicVariable_homogeneous K _
    | exact (MvPolynomial.homogeneousSubmodule (Fin 4) K 1).zero_mem
    | split_ifs <;> first
      | exact cubicVariable_homogeneous K _
      | exact (MvPolynomial.homogeneousSubmodule (Fin 4) K 1).zero_mem

theorem matrix_homogeneous (p q : ℕ) (i : Row p q) (j : Column p q) :
    (matrix K p q i j).IsHomogeneous 1 := by
  cases j with
  | inl j => exact alternatingBlock_homogeneous K p q i j
  | inr j => exact exteriorColumns_homogeneous K p q i j

def rowEquiv (p q : ℕ) : Row p q ≃ Fin (p + q) := finSumFinEquiv
def columnEquiv (p q : ℕ) : Column p q ≃ Fin (p + q + 6) :=
  (Equiv.sumCongr (rowEquiv p q) (Equiv.refl (Fin 6))).trans finSumFinEquiv

def finiteAlternatingBlock (p q : ℕ) : Matrix (Fin (p + q)) (Fin (p + q)) (Ring K) :=
  (alternatingBlock K p q).submatrix (rowEquiv p q).symm (rowEquiv p q).symm

def finiteMatrix (p q : ℕ) : Matrix (Fin (p + q)) (Fin (p + q + 6)) (Ring K) :=
  (matrix K p q).submatrix (rowEquiv p q).symm (columnEquiv p q).symm

theorem finiteAlternatingBlock_skew (p q : ℕ) :
    (finiteAlternatingBlock K p q).transpose = -finiteAlternatingBlock K p q := by
  funext i j
  exact congrFun (congrFun (alternatingBlock_skew K p q) ((rowEquiv p q).symm i))
    ((rowEquiv p q).symm j)

theorem finiteAlternatingBlock_diagonal (p q : ℕ) (i : Fin (p + q)) :
    finiteAlternatingBlock K p q i i = 0 := alternatingBlock_diagonal K p q _

def presentation (p q : ℕ) : (Column p q → Ring K) →ₗ[Ring K] (Row p q → Ring K) :=
  (matrix K p q).mulVecLin

theorem finiteMatrix_mulVec (p q : ℕ) (x : Column p q → Ring K) :
    (finiteMatrix K p q) *ᵥ (fun j => x ((columnEquiv p q).symm j)) =
      fun i => presentation K p q x ((rowEquiv p q).symm i) := by
  simpa [finiteMatrix, presentation, Function.comp_def] using
    Matrix.submatrix_mulVec_equiv (matrix K p q)
      (fun j => x ((columnEquiv p q).symm j)) (rowEquiv p q).symm (columnEquiv p q).symm

theorem finiteMatrix_homogeneous (p q : ℕ) (i : Fin (p + q)) (j : Fin (p + q + 6)) :
    (finiteMatrix K p q i j).IsHomogeneous 1 := matrix_homogeneous K p q _ _

abbrev Cokernel (p q : ℕ) := (Row p q → Ring K) ⧸ LinearMap.range (presentation K p q)

def splitMatrix (p q : ℕ) : Matrix (Row p q) (SplitColumn p q) (Ring K) :=
  Matrix.fromBlocks (Toeplitz.matrix K p) 0 0 (Toeplitz.matrix K q)

def uInternal (p q : ℕ) (h : Balanced p q) (v : Fin q) : Fin (p + 3) :=
  ⟨q + 1 - v.val, by rcases h with rfl | rfl <;> omega⟩

def vInternal (p q : ℕ) (u : Fin p) : Fin (q + 3) := ⟨q + 1 - u.val, by omega⟩

theorem internalU_column (p q : ℕ) (h : Balanced p q) (u : Fin p) :
    (matrix K p q).col (Sum.inl (Sum.inl u)) =
      -(splitMatrix K p q).col (Sum.inr (vInternal p q u)) := by
  funext i
  cases i with
  | inl i => simp [matrix, alternatingBlock, splitMatrix]
  | inr v =>
    change -cubicVariable K ((q : ℤ) + 1 - u.val - v.val) =
      -Toeplitz.matrix K q v (vInternal p q u)
    rw [matrix_eq_variable]
    congr 2
    dsimp [vInternal]
    rcases h with rfl | rfl <;> omega

theorem internalV_column (p q : ℕ) (h : Balanced p q) (v : Fin q) :
    (matrix K p q).col (Sum.inl (Sum.inr v)) =
      (splitMatrix K p q).col (Sum.inl (uInternal p q h v)) := by
  funext i
  cases i with
  | inl u =>
    change cubicVariable K ((q : ℤ) + 1 - u.val - v.val) =
      Toeplitz.matrix K p u (uInternal p q h v)
    rw [matrix_eq_variable]
    congr 1
    dsimp [uInternal]
    omega
  | inr v => rfl

def exteriorSplitColumn (p q : ℕ) (h : Balanced p q) : Fin 6 → SplitColumn p q :=
  ![Sum.inl ⟨0, by omega⟩, Sum.inl ⟨1, by omega⟩,
    Sum.inl ⟨q + 2, by rcases h with rfl | rfl <;> omega⟩,
    if hp : p = q then Sum.inr ⟨1, by omega⟩
      else Sum.inl ⟨q + 3, by rcases h with h | h <;> omega⟩,
    Sum.inr ⟨0, by omega⟩, Sum.inr ⟨q + 2, by omega⟩]

theorem exterior_column (p q : ℕ) (h : Balanced p q) (j : Fin 6) :
    (matrix K p q).col (Sum.inr j) = (splitMatrix K p q).col (exteriorSplitColumn p q h j) := by
  by_cases hp : p = q <;> funext i <;> cases i <;> fin_cases j <;>
    simp [matrix, exteriorColumns, exteriorSplitColumn, splitMatrix, matrix_eq_variable, hp]

theorem common_columns_in_split (p q : ℕ) (h : Balanced p q) (j : Column p q) :
    (matrix K p q).col j ∈ Submodule.span (Ring K) (Set.range (splitMatrix K p q).col) := by
  cases j with
  | inl j =>
    cases j with
    | inl u =>
      rw [internalU_column K p q h]
      exact Submodule.neg_mem _ (Submodule.subset_span ⟨_, rfl⟩)
    | inr v =>
      rw [internalV_column K p q h]
      exact Submodule.subset_span ⟨_, rfl⟩
  | inr j =>
    rw [exterior_column K p q h]
    exact Submodule.subset_span ⟨_, rfl⟩

theorem splitU_column_in_common (p q : ℕ) (h : Balanced p q) (j : Fin (p + 3)) :
    (splitMatrix K p q).col (Sum.inl j) ∈ Submodule.span (Ring K) (Set.range (matrix K p q).col) := by
  have hext (k : Fin 6) (hk : exteriorSplitColumn p q h k = Sum.inl j) :
      (splitMatrix K p q).col (Sum.inl j) ∈ Submodule.span (Ring K) (Set.range (matrix K p q).col) := by
    rw [← hk, ← exterior_column]
    exact Submodule.subset_span ⟨_, rfl⟩
  by_cases h₀ : j.val = 0
  · apply hext 0
    change Sum.inl (⟨0, _⟩ : Fin (p + 3)) = Sum.inl j
    exact congrArg Sum.inl (Fin.ext h₀.symm)
  by_cases h₁ : j.val = 1
  · apply hext 1
    change Sum.inl (⟨1, _⟩ : Fin (p + 3)) = Sum.inl j
    exact congrArg Sum.inl (Fin.ext h₁.symm)
  by_cases h₂ : j.val = q + 2
  · apply hext 2
    change Sum.inl (⟨q + 2, _⟩ : Fin (p + 3)) = Sum.inl j
    exact congrArg Sum.inl (Fin.ext h₂.symm)
  by_cases h₃ : j.val = q + 3
  · apply hext 3
    have hp : p ≠ q := by rcases h with rfl | rfl <;> omega
    simp only [exteriorSplitColumn, dite_eq_right hp]
    exact congrArg Sum.inl (Fin.ext h₃.symm)
  let v : Fin q := ⟨q + 1 - j.val, by rcases h with h | h <;> omega⟩
  have hj : uInternal p q h v = j := by
    apply Fin.ext
    dsimp [uInternal, v]
    rcases h with h | h <;> omega
  rw [← hj, ← internalV_column K p q h]
  exact Submodule.subset_span ⟨_, rfl⟩

theorem splitV_column_in_common (p q : ℕ) (h : Balanced p q) (j : Fin (q + 3)) :
    (splitMatrix K p q).col (Sum.inr j) ∈ Submodule.span (Ring K) (Set.range (matrix K p q).col) := by
  have hext (k : Fin 6) (hk : exteriorSplitColumn p q h k = Sum.inr j) :
      (splitMatrix K p q).col (Sum.inr j) ∈ Submodule.span (Ring K) (Set.range (matrix K p q).col) := by
    rw [← hk, ← exterior_column]
    exact Submodule.subset_span ⟨_, rfl⟩
  by_cases h₀ : j.val = 0
  · apply hext 4
    change Sum.inr (⟨0, _⟩ : Fin (q + 3)) = Sum.inr j
    exact congrArg Sum.inr (Fin.ext h₀.symm)
  by_cases h₂ : j.val = q + 2
  · apply hext 5
    change Sum.inr (⟨q + 2, _⟩ : Fin (q + 3)) = Sum.inr j
    exact congrArg Sum.inr (Fin.ext h₂.symm)
  by_cases h₁ : p = q ∧ j.val = 1
  · apply hext 3
    simp only [exteriorSplitColumn, dite_eq_left h₁.1]
    exact congrArg Sum.inr (Fin.ext h₁.2.symm)
  let u : Fin p := ⟨q + 1 - j.val, by rcases h with h | h <;> omega⟩
  have hj : vInternal p q u = j := by
    apply Fin.ext
    dsimp [vInternal, u]
    omega
  have hc : (matrix K p q).col (Sum.inl (Sum.inl u)) = -(splitMatrix K p q).col (Sum.inr j) := by
    rw [internalU_column K p q h, hj]
  rw [← neg_neg ((splitMatrix K p q).col (Sum.inr j)), ← hc]
  exact Submodule.neg_mem _ (Submodule.subset_span ⟨_, rfl⟩)

theorem range_presentation (p q : ℕ) (h : Balanced p q) :
    LinearMap.range (presentation K p q) = LinearMap.range (splitMatrix K p q).mulVecLin := by
  rw [presentation, Matrix.range_mulVecLin, Matrix.range_mulVecLin]
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨j, rfl⟩
    exact common_columns_in_split K p q h j
  · apply Submodule.span_le.mpr
    rintro _ ⟨j, rfl⟩
    cases j with
    | inl u => exact splitU_column_in_common K p q h u
    | inr v => exact splitV_column_in_common K p q h v

def rowSplit (p q : ℕ) : (Row p q → Ring K) ≃ₗ[Ring K]
    ((Fin p → Ring K) × (Fin q → Ring K)) where
  toFun x := (fun i => x (Sum.inl i), fun j => x (Sum.inr j))
  invFun x := Sum.elim x.1 x.2
  left_inv x := by funext i; cases i <;> rfl
  right_inv x := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem splitMatrix_apply (p q : ℕ) (x : SplitColumn p q → Ring K) :
    (splitMatrix K p q).mulVecLin x =
      Sum.elim (Toeplitz.presentation K p (fun a => x (Sum.inl a)))
        (Toeplitz.presentation K q (fun b => x (Sum.inr b))) := by
  simp [splitMatrix, Matrix.fromBlocks_mulVec, Toeplitz.presentation, Function.comp_def]

def quotientProjection (p q : ℕ) :
    (Row p q → Ring K) →ₗ[Ring K] (Toeplitz.Module K p × Toeplitz.Module K q) :=
  ((LinearMap.range (Toeplitz.presentation K p)).mkQ.prodMap
    (LinearMap.range (Toeplitz.presentation K q)).mkQ).comp (rowSplit K p q).toLinearMap

theorem quotientProjection_surjective (p q : ℕ) : Function.Surjective (quotientProjection K p q) := by
  intro y
  obtain ⟨u, hu⟩ := (LinearMap.range (Toeplitz.presentation K p)).mkQ_surjective y.1
  obtain ⟨v, hv⟩ := (LinearMap.range (Toeplitz.presentation K q)).mkQ_surjective y.2
  refine ⟨Sum.elim u v, ?_⟩
  exact Prod.ext hu hv

theorem ker_quotientProjection (p q : ℕ) (h : Balanced p q) :
    LinearMap.ker (quotientProjection K p q) = LinearMap.range (presentation K p q) := by
  rw [range_presentation K p q h]
  ext x
  change (((LinearMap.range (Toeplitz.presentation K p)).mkQ (fun i => x (Sum.inl i)),
    (LinearMap.range (Toeplitz.presentation K q)).mkQ (fun j => x (Sum.inr j))) = 0) ↔ _
  rw [Prod.mk_eq_zero, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero,
    Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  constructor
  · rintro ⟨⟨u, hu⟩, ⟨v, hv⟩⟩
    refine ⟨Sum.elim u v, ?_⟩
    rw [splitMatrix_apply]
    funext i
    cases i with
    | inl i => exact congrFun hu i
    | inr i => exact congrFun hv i
  · rintro ⟨y, rfl⟩
    rw [splitMatrix_apply]
    exact ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩

/-- The balanced alternating-plus-six-column presentation has precisely the
actual direct-sum Toeplitz cokernel. -/
def cokernelEquiv (p q : ℕ) (h : Balanced p q) :
    Cokernel K p q ≃ₗ[Ring K] (Toeplitz.Module K p × Toeplitz.Module K q) :=
  (Submodule.quotEquivOfEq _ _ (ker_quotientProjection K p q h).symm).trans
    ((quotientProjection K p q).quotKerEquivOfSurjective (quotientProjection_surjective K p q))

@[simp] theorem cokernelEquiv_mk (p q : ℕ) (h : Balanced p q) (x : Row p q → Ring K) :
    cokernelEquiv K p q h ((LinearMap.range (presentation K p q)).mkQ x) =
      quotientProjection K p q x := rfl

def rowClassU (p q : ℕ) (i : Fin p) : Cokernel K p q :=
  (LinearMap.range (presentation K p q)).mkQ (Pi.single (Sum.inl i) 1)

def toeplitzRow (p : ℕ) (i : Fin p) : Toeplitz.Module K p :=
  (LinearMap.range (Toeplitz.presentation K p)).mkQ (Pi.single i 1)

theorem quotientProjection_single_U (p q : ℕ) (i : Fin p) :
    quotientProjection K p q (Pi.single (Sum.inl i) 1) = (toeplitzRow K p i, 0) := by
  classical
  apply Prod.ext
  · change (LinearMap.range (Toeplitz.presentation K p)).mkQ
      (fun j => (Pi.single (Sum.inl i) (1 : Ring K) : Row p q → Ring K) (Sum.inl j)) = _
    congr 1
    funext j
    simp [Pi.single_apply]
  · change (LinearMap.range (Toeplitz.presentation K q)).mkQ
      (fun j => (Pi.single (Sum.inl i) (1 : Ring K) : Row p q → Ring K) (Sum.inr j)) = 0
    simp
    exact ⟨0, map_zero _⟩

@[simp] theorem cokernelEquiv_rowClassU (p q : ℕ) (h : Balanced p q) (i : Fin p) :
    cokernelEquiv K p q h (rowClassU K p q i) = (toeplitzRow K p i, 0) := by
  rw [rowClassU, cokernelEquiv_mk]
  exact quotientProjection_single_U K p q i

/-- Arbitrary additional columns, still in the same fixed target row space. -/
def appendedMatrix (p q h : ℕ) (F : Fin h → Row p q → Ring K) :
    Matrix (Row p q) (Column p q ⊕ Fin h) (Ring K) :=
  fun i j => Sum.elim (matrix K p q i) (fun a => F a i) j

def appendedPresentation (p q h : ℕ) (F : Fin h → Row p q → Ring K) :=
  (appendedMatrix K p q h F).mulVecLin

abbrev AppendedCokernel (p q h : ℕ) (F : Fin h → Row p q → Ring K) :=
  (Row p q → Ring K) ⧸ LinearMap.range (appendedPresentation K p q h F)

def extraRelations (p q h : ℕ) (F : Fin h → Row p q → Ring K) : Submodule (Ring K) (Cokernel K p q) :=
  (Submodule.span (Ring K) (Set.range F)).map (LinearMap.range (presentation K p q)).mkQ

theorem range_appendedPresentation (p q h : ℕ) (F : Fin h → Row p q → Ring K) :
    LinearMap.range (appendedPresentation K p q h F) =
      LinearMap.range (presentation K p q) ⊔ Submodule.span (Ring K) (Set.range F) := by
  rw [appendedPresentation, Matrix.range_mulVecLin]
  have hcol : (appendedMatrix K p q h F).col = Sum.elim (matrix K p q).col F := by
    funext j i
    cases j <;> rfl
  rw [hcol]
  rw [Set.Sum.elim_range, Submodule.span_union, ← Matrix.range_mulVecLin]
  rfl

theorem extraRelations_eq_span (p q h : ℕ) (F : Fin h → Row p q → Ring K) :
    extraRelations K p q h F = Submodule.span (Ring K)
      (Set.range fun j => (LinearMap.range (presentation K p q)).mkQ (F j)) := by
  rw [extraRelations, Submodule.map_span, ← Set.range_comp]
  rfl

/-- Appending columns is exactly quotienting the original cokernel by their
actual residue classes. -/
def appendedEquiv (p q h : ℕ) (F : Fin h → Row p q → Ring K) :
    AppendedCokernel K p q h F ≃ₗ[Ring K] (Cokernel K p q ⧸ extraRelations K p q h F) :=
  (Submodule.quotEquivOfEq _ _ (range_appendedPresentation K p q h F)).trans
    (Submodule.quotientQuotientEquivQuotientSup
      (LinearMap.range (presentation K p q)) (Submodule.span (Ring K) (Set.range F))).symm

def splitExtraRelations (p q h : ℕ) (F : Fin h → Row p q → Ring K) :
    Submodule (Ring K) (Toeplitz.Module K p × Toeplitz.Module K q) :=
  Submodule.span (Ring K) (Set.range fun j => quotientProjection K p q (F j))

theorem map_extraRelations (p q h : ℕ) (hb : Balanced p q) (F : Fin h → Row p q → Ring K) :
    (extraRelations K p q h F).map (cokernelEquiv K p q hb).toLinearMap = splitExtraRelations K p q h F := by
  rw [extraRelations_eq_span, Submodule.map_span, ← Set.range_comp]
  rfl

def appendedSplitEquiv (p q h : ℕ) (hb : Balanced p q) (F : Fin h → Row p q → Ring K) :
    AppendedCokernel K p q h F ≃ₗ[Ring K]
      ((Toeplitz.Module K p × Toeplitz.Module K q) ⧸ splitExtraRelations K p q h F) :=
  (appendedEquiv K p q h F).trans
    (Submodule.Quotient.equiv _ _ (cokernelEquiv K p q hb) (map_extraRelations K p q h hb F))

/-- The fixed appended column `ell_i U_(r_i)` of Section 7.3. -/
def rowColumns (p q h : ℕ) (ell : Fin h → Ring K) (r : Fin h → Fin p) :
    Fin h → Row p q → Ring K :=
  fun j => ell j • Pi.single (Sum.inl (r j)) 1

theorem rowColumns_homogeneous (p q h : ℕ) (ell : Fin h → Ring K) (r : Fin h → Fin p)
    (hl : ∀ j, (ell j).IsHomogeneous 1) (j : Fin h) (i : Row p q) :
    (rowColumns K p q h ell r j i).IsHomogeneous 1 := by
  classical
  by_cases hi : i = Sum.inl (r j)
  · subst i
    simpa [rowColumns, Pi.single_apply] using hl j
  · have hz : rowColumns K p q h ell r j i = 0 := by
      simp [rowColumns, Ne.symm hi]
    rw [hz]
    exact (MvPolynomial.homogeneousSubmodule (Fin 4) K 1).zero_mem

@[simp] theorem quotientProjection_rowColumns (p q h : ℕ) (ell : Fin h → Ring K)
    (r : Fin h → Fin p) (j : Fin h) :
    quotientProjection K p q (rowColumns K p q h ell r j) = (ell j • toeplitzRow K p (r j), 0) := by
  classical
  change quotientProjection K p q (ell j • Pi.single (Sum.inl (r j) : Row p q) 1) = _
  rw [(quotientProjection K p q).map_smul, quotientProjection_single_U]
  change (ell j • toeplitzRow K p (r j), ell j • (0 : Toeplitz.Module K q)) = _
  rw [smul_zero]

def chosenRow (p q h s : ℕ) (hb : Balanced p q) (hs : h * (s + 1) + 3 * s + 1 ≤ q)
    (i : Fin (h + 1)) : Fin p :=
  ⟨s + i.val * (s + 1), by
    have hi := Nat.mul_le_mul_right (s + 1) (Nat.le_of_lt_succ i.isLt)
    rcases hb with hb | hb <;> omega⟩

theorem chosenRow_margins (p q h s : ℕ) (hb : Balanced p q)
    (hs : h * (s + 1) + 3 * s + 1 ≤ q) (i : Fin (h + 1)) :
    s ≤ (chosenRow p q h s hb hs i).val ∧
      (chosenRow p q h s hb hs i).val + s < p := by
  dsimp [chosenRow]
  have hi := Nat.mul_le_mul_right (s + 1) (Nat.le_of_lt_succ i.isLt)
  rcases hb with hb | hb <;> omega

theorem chosenRow_disjoint (p q h s : ℕ) (hb : Balanced p q)
    (hs : h * (s + 1) + 3 * s + 1 ≤ q) (i j : Fin (h + 1)) (hij : i < j) :
    (chosenRow p q h s hb hs i).val < (chosenRow p q h s hb hs j).val - s := by
  dsimp [chosenRow]
  simp only [Nat.add_sub_cancel_left]
  have hij' : i.val + 1 ≤ j.val := hij
  have hm := Nat.mul_le_mul_right (s + 1) hij'
  nlinarith

end FrobergFour.CommonDeletion

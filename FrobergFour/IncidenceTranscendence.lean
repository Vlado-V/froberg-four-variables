module

public import FrobergFour.IncidenceChart
public import Mathlib.LinearAlgebra.Matrix.BaseChange
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
public import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure

/- Reused from the earlier equal-degree Fröberg development by Vlado Vojdanovski. -/

@[expose] public section

/-!
Transcendence counting for avoidance of the lower alternating-rank locus.

Four independent coefficient parameters cannot all be expressed rationally
in three point coordinates. On any Schur chart, a zero residual block
expresses its free upper coefficients in precisely this way. The results
below prove that obstruction using the algebraic-independence matroid.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace FrobergFour.Incidence

open scoped IntermediateField.algebraAdjoinAdjoin

variable {k E : Type*} [Field k] [Field E] [Algebra k E]

/-- Independence persists after adjoining a disjoint collection of
coefficient parameters and passing to its rational function field. -/
theorem independent_over_disjoint_coefficientField {ι : Type*}
    (v : ι → E) (hv : AlgebraicIndependent k v) {s t : Set ι}
    (hst : Disjoint s t) :
    AlgebraicIndependent (IntermediateField.adjoin k (v '' s))
      (fun i : t => v i) := by
  have h : AlgebraicIndependent (Algebra.adjoin k (v '' s))
      (fun i : t => v i) := hv.adjoin_of_disjoint hst
  exact h.extendScalars _

/-- Rational expressions in a set of elements are algebraic over the
subalgebra they generate, even when that subalgebra is not a field. -/
theorem isAlgebraic_of_mem_fieldAdjoin {s : Set E} {x : E}
    (hx : x ∈ IntermediateField.adjoin k s) :
    IsAlgebraic (Algebra.adjoin k s) x := by
  have h : IsAlgebraic (Algebra.adjoin k s)
      (⟨x, hx⟩ : IntermediateField.adjoin k s) :=
    Algebra.IsAlgebraic.isAlgebraic _
  exact h.algebraMap

/-- An independent finite family contained in a rationally generated field
has cardinality at most the number of generators. -/
theorem independent_card_le_of_mem_fieldAdjoin {ι κ : Type*}
    [Fintype ι] [Fintype κ] (v : ι → E) (w : κ → E)
    (hv : AlgebraicIndependent k v)
    (hmem : ∀ i, v i ∈ IntermediateField.adjoin k (Set.range w)) :
    Fintype.card ι ≤ Fintype.card κ := by
  let M := AlgebraicIndependent.matroid k E
  have hi : M.Indep (Set.range v) := hv.to_subtype_range
  have hcl : Set.range v ⊆ M.closure (Set.range w) := by
    rintro _ ⟨i, rfl⟩
    rw [AlgebraicIndependent.matroid_closure_eq]
    change IsAlgebraic (Algebra.adjoin k (Set.range w)) (v i)
    exact isAlgebraic_of_mem_fieldAdjoin (hmem i)
  have hcard : Cardinal.mk (Set.range v) ≤ Cardinal.mk (Set.range w) := by
    calc
      _ ≤ M.cRk (M.closure (Set.range w)) := hi.cardinalMk_le_cRk_of_subset hcl
      _ = M.cRk (Set.range w) := M.cRk_closure _
      _ ≤ _ := M.cRk_le_cardinalMk _
  have hnat := Cardinal.toNat_le_toNat hcard (by simp)
  change Nat.card (Set.range v) ≤ Nat.card (Set.range w) at hnat
  rw [Nat.card_range_of_injective hv.injective] at hnat
  simpa only [Nat.card_eq_fintype_card] using
    hnat.trans (Nat.card_le_card_of_surjective _ Set.rangeFactorization_surjective)

variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- Inverting the pivot introduces no elements outside a specified
intermediate field containing the pivot coefficients. -/
theorem inverse_entries_mem (F : IntermediateField k E)
    (A : Matrix m m E) [Invertible A] (hA : ∀ i j, A i j ∈ F) :
    ∀ i j, (⅟A) i j ∈ F := by
  exact Matrix.mem_subfield_of_mul_eq_one_of_mem_subfield_right
    (Equiv.refl m) F.toSubfield (mul_invOf_self A) hA

omit [Fintype n] [DecidableEq n] in
/-- The entire Schur correction uses rational expressions in pivot and
off-diagonal coefficients. -/
theorem schurCorrection_entries_mem (F : IntermediateField k E)
    (A : Matrix m m E) [Invertible A] (B : Matrix m n E)
    (hA : ∀ i j, A i j ∈ F) (hB : ∀ i j, B i j ∈ F) :
    ∀ i j, (B.transpose * ⅟A * B) i j ∈ F := by
  have hi := inverse_entries_mem F A hA
  intro i j
  change (∑ a, (∑ b, B b i * (⅟A) b a) * B a j) ∈ F
  apply F.sum_mem
  intro a _
  apply F.mul_mem _ (hB a j)
  apply F.sum_mem
  intro b _
  exact F.mul_mem (hB b i) (hi b a)

omit [Fintype n] [DecidableEq n] in
/-- A vanishing Schur block can solve at most as many independent residual
coefficient parameters as there are point coordinates. -/
theorem independentResidual_card_le_coordinates {ι κ : Type*}
    [Fintype ι] [Fintype κ]
    (c : ι → E) (x : κ → E) (hc : AlgebraicIndependent k c)
    (A : Matrix m m E) [Invertible A] (B : Matrix m n E)
    (D : Matrix n n E) (positions : ι → n × n) (tail : ι → E)
    (hA : ∀ i j, A i j ∈ IntermediateField.adjoin k (Set.range x))
    (hB : ∀ i j, B i j ∈ IntermediateField.adjoin k (Set.range x))
    (htail : ∀ i, tail i ∈ IntermediateField.adjoin k (Set.range x))
    (hD : ∀ i, D (positions i).1 (positions i).2 = c i + tail i)
    (hzero : skewSchur A B D = 0) : Fintype.card ι ≤ Fintype.card κ := by
  apply independent_card_le_of_mem_fieldAdjoin c x hc
  let F := IntermediateField.adjoin k (Set.range x)
  have hcor := schurCorrection_entries_mem F A B hA hB
  intro i
  have heq := congrArg (fun M => M (positions i).1 (positions i).2) hzero
  change D (positions i).1 (positions i).2 +
    (B.transpose * ⅟A * B) (positions i).1 (positions i).2 = 0 at heq
  rw [hD i] at heq
  have hcval : c i = -(tail i +
      (B.transpose * ⅟A * B) (positions i).1 (positions i).2) := by
    linear_combination heq
  rw [hcval]
  exact F.neg_mem (F.add_mem (htail i) (hcor _ _))

/-- In particular, four free residual coefficients rule out a rank drop
to the pivot size at any point with only three affine coordinates. -/
theorem no_rank_drop_of_four_independent_residual_coefficients
    (c : Fin 4 → E) (x : Fin 3 → E) (hc : AlgebraicIndependent k c)
    (A : Matrix m m E) [Invertible A] (B : Matrix m n E)
    (D : Matrix n n E) (positions : Fin 4 → n × n) (tail : Fin 4 → E)
    (hskew : A.transpose = -A)
    (hA : ∀ i j, A i j ∈ IntermediateField.adjoin k (Set.range x))
    (hB : ∀ i j, B i j ∈ IntermediateField.adjoin k (Set.range x))
    (htail : ∀ i, tail i ∈ IntermediateField.adjoin k (Set.range x))
    (hD : ∀ i, D (positions i).1 (positions i).2 = c i + tail i) :
    ¬ (Matrix.fromBlocks A B (-B.transpose) D).rank ≤ Fintype.card m := by
  intro hRank
  have hzero := (rank_le_pivot_iff A B D hskew).mp hRank
  have hcCount := independentResidual_card_le_coordinates c x hc A B D
    positions tail hA hB htail hD hzero
  simp at hcCount

end FrobergFour.Incidence

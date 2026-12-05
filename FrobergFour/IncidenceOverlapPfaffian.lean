module

public import FrobergFour.IncidenceOverlap
public import FrobergFour.PfaffianCongruence
public import FrobergFour.PfaffianHomotopy

/- Reused from the earlier equal-degree Fröberg development by Vlado Vojdanovski. -/

@[expose] public section

/-! The simultaneous Schur-chart witness satisfies the actual Pfaffian equations. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace FrobergFour.Incidence

open FrobergFour.Pfaffian FrobergFour.PfaffianCongruence FrobergFour.PfaffianHomotopy

variable (k : Type*) [Field k] [CharZero k]

/-- The rank-factorized Vandermonde witness satisfies every actual maximal
Pfaffian, by mapping a divided exterior power above the pivot dimension. -/
theorem commonChartMatrix_maximalPfaffians_zero (m : ℕ)
    (nodes : Fin (2*m+3) → k) :
    ∀ i, signedMaximalPfaffians k (m+1) (commonChartMatrix k m nodes) i = 0 := by
  have hz : pfaffianForm k (m+1) (standardAlternating k m) = 0 :=
    exterior_above_dimension k (2*m) (2*(m+1)) (by omega) _
  have hmap := pfaffianForm_matrixCoordinateMap k (m+1)
    (chartVandermonde k m nodes).transpose (standardAlternating k m)
  rw [hz, map_zero] at hmap
  have hform : pfaffianForm k (m+1) (commonChartMatrix k m nodes) = 0 := by
    simpa only [Matrix.transpose_transpose, commonChartMatrix] using hmap.symm
  have hskew : ∀ i j, commonChartMatrix k m nodes i j = -commonChartMatrix k m nodes j i :=
    fun i j => congrArg (fun M => M j i) (commonChartMatrix_transpose k m nodes)
  intro i
  rw [signedMaximalPfaffians_eq_top k (m+1) _ hskew i, hform, map_zero, map_zero]

/-- One explicit point belongs to every principal top chart and to the
actual Pfaffian incidence, over every characteristic-zero field. -/
theorem exists_common_pfaffian_chart_witness (m : ℕ) :
    ∃ M : Matrix (Fin (2*m+3)) (Fin (2*m+3)) k,
      M.transpose = -M ∧
      (∀ i, signedMaximalPfaffians k (m+1) M i = 0) ∧
      (∀ e : Fin (2*m) → Fin (2*m+3), Function.Injective e → (M.submatrix e e).det ≠ 0) := by
  let nodes : Fin (2*m+3) → k := fun i => (i.val : k)
  have hnodes : Function.Injective nodes := by
    intro i j hij
    apply Fin.ext
    change (i.val : k) = (j.val : k) at hij
    exact_mod_cast hij
  exact ⟨commonChartMatrix k m nodes, commonChartMatrix_transpose k m nodes,
    commonChartMatrix_maximalPfaffians_zero k m nodes,
    fun e he => commonChartMatrix_principal_det_ne_zero k m nodes hnodes e he⟩

end FrobergFour.Incidence

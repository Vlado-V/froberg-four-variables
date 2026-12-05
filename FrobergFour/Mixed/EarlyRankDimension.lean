module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Lean.Elab.Tactic.Omega

/-! Dimension estimates for the mixed-degree early-rank argument. -/

@[expose] public section

open scoped BigOperators

namespace FrobergFourMixed.Early

/-- Sum the parity bounds for all pairing ranks, then use the lower bound on the
span of coefficient derivatives to bound the original cokernel. -/
theorem cokernel_le_of_weighted_dimension_bounds {ι : Type*} [Fintype ι]
    (b h : ι → ℕ) {c N L : ℕ} (hc : c ≤ N) (hh : ∀ i, h i ≤ b i)
    (hL : c + ∑ i, h i ≤ L) (hweighted : ∀ i, b i * L ≤ N * h i) :
    c ≤ N - ∑ i, b i := by
  let B := ∑ i, b i
  let H := ∑ i, h i
  change c ≤ N - B
  have hHB : H ≤ B := Finset.sum_le_sum fun i _ => hh i
  have hsum : B * L ≤ N * H := by
    simpa only [B, H, Finset.sum_mul, Finset.mul_sum] using
      (Finset.sum_le_sum (s := Finset.univ) fun i _ => hweighted i)
  have hmain : B * (c + H) ≤ N * H :=
    (Nat.mul_le_mul_left B hL).trans hsum
  by_cases hzero : B = 0
  · simpa [hzero] using hc
  have hpos : 0 < B := Nat.pos_of_ne_zero hzero
  by_cases hBN : B ≤ N
  · have hp : B * c ≤ (N - B) * H := by
      have hr : N * H = B * H + (N - B) * H := by
        rw [← Nat.add_mul, Nat.add_sub_of_le hBN]
      rw [Nat.mul_add, hr] at hmain
      omega
    exact Nat.le_of_mul_le_mul_left
      (hp.trans ((Nat.mul_le_mul_left (N - B) hHB).trans_eq (Nat.mul_comm _ _))) hpos
  · have hNB : N ≤ B := Nat.le_of_lt (lt_of_not_ge hBN)
    have hcancel := Nat.le_of_mul_le_mul_left
      (hmain.trans (Nat.mul_le_mul_right H hNB)) hpos
    omega

/-- A subspace that contains the kernel and maps onto `W` has room for both
the kernel and `W`. -/
theorem finrank_ker_add_le_of_le_map {K E V : Type*} [Field K]
    [AddCommGroup E] [Module K E] [FiniteDimensional K E]
    [AddCommGroup V] [Module K V]
    (f : E →ₗ[K] V) {I : Submodule K E} {W : Submodule K V}
    (hker : f.ker ≤ I) (hW : W ≤ I.map f) :
    Module.finrank K f.ker + Module.finrank K W ≤ Module.finrank K I := by
  have hdim := (f.domRestrict I).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict,
    (Submodule.comapSubtypeEquivOfLe hker).finrank_eq] at hdim
  rw [← hdim, Nat.add_comm (Module.finrank K f.ker)]
  exact Nat.add_le_add_right (Submodule.finrank_mono hW) _

end FrobergFourMixed.Early

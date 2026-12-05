module

public import FrobergFour.Mixed.ReflectionGeneric
public import FrobergFour.Mixed.NoPairRatio
import Lean.Elab.Tactic.Omega

/-! The middle-degree reflection case of Lemma 3.3. -/

@[expose] public section

noncomputable section

open scoped BigOperators

namespace FrobergFourMixed

/-- If the first six degrees are large in aggregate and the target is past
the middle of the first-four complete intersection, reflection reduces the
desired upper bound to a smaller total generator degree. -/
theorem genericHilbertFunction_reflection_bound {r : ℕ}
    (d : Fin 4 → ℕ) (e : Fin (r+2) → ℕ) (t : ℕ)
    (hd : ∀ i, 0 < d i) (he : ∀ i, 0 < e i) (het : ∀ i, e i ≤ t)
    (hsort : Monotone e) (hlarge : 3*t+5 ≤ (∑ i, d i) + e 0 + e 1)
    (hmid : MonomialCI.topDegree d < 2*t)
    (hind : ∀ (s : ℕ) (D : Fin s → ℕ), (∀ i, 0 < D i) →
      (∑ i, D i) < (∑ i, Fin.append d e i) →
      ∀ u, genericHilbertFunction 4 D u = predictedHilbertFunction 4 D u) :
    genericHilbertFunction 4 (Fin.append d e) t ≤
      (predictionCoefficient 4 (Fin.append d e) t).toNat := by
  by_cases htop : MonomialCI.topDegree d < t
  · rw [genericHilbertFunction_zero_of_topDegree_lt d e t htop]
    exact Nat.zero_le _
  let σ := MonomialCI.topDegree d
  let h := 2*t-σ
  let v := σ-t
  have hvh : v+h = t := by dsimp [v, h, σ]; omega
  have hvhh : 2*v+h = σ := by dsimp [v, h, σ]; omega
  have hpos : 0 < h := by dsimp [h, σ]; omega
  by_cases hsmall : ∃ i, e i ≤ h
  · obtain ⟨i, hi⟩ := hsmall
    have hh : MonomialCI.topDegree d ≤ 2*(t-e i)+e i := by
      have hEt := het i
      dsimp [h, σ] at hi
      omega
    rw [genericHilbertFunction_zero_of_tail_lefschetz d hd e i t (het i) hh]
    exact Nat.zero_le _
  have heh (i) : h < e i := Nat.lt_of_not_ge (fun hi => hsmall ⟨i, hi⟩)
  let e' (i : Fin (r+2)) := e i - h
  have hShift : (fun i => e' i + h) = e := by
    funext i
    exact Nat.sub_add_cancel (heh i).le
  have hposTail (i) : 0 < e' i := Nat.sub_pos_of_lt (heh i)
  have hσ : σ+4 = ∑ i, d i := by
    unfold σ MonomialCI.topDegree
    calc
      _ = (∑ i, (d i - 1)) + ∑ _i : Fin 4, 1 := by simp
      _ = ∑ i, (d i - 1 + 1) := Finset.sum_add_distrib.symm
      _ = _ := Finset.sum_congr rfl (fun i _ => Nat.sub_add_cancel (hd i))
  have hpair (i j : Fin (r+2)) (hij : i < j) : 3*t < σ + e i + e j := by
    have hi : (0 : Fin (r+2)) ≤ i := Fin.zero_le _
    have hj : (1 : Fin (r+2)) ≤ j := by
      apply Fin.one_le_of_ne_zero
      intro heq
      exact (not_lt_of_ge (Fin.zero_le i)) (heq ▸ hij)
    have h₁ := hsort hi
    have h₂ := hsort hj
    omega
  have hpairs₁ (i j : Fin (r+2)) (hij : i < j) : v < e' i + e' j := by
    have hp := hpair i j hij
    have h₁ := heh i
    have h₂ := heh j
    dsimp [e', h, v] at *
    omega
  have hpairs₂ (i j : Fin (r+2)) (hij : i < j) : v+h < (e' i+h) + (e' j+h) := by
    rw [hvh, congrFun hShift i, congrFun hShift j]
    have hp := hpair i j hij
    dsimp [σ] at hp
    omega
  have hsumTail : (∑ i, e' i) < ∑ i, e i := by
    apply Finset.sum_lt_sum
    · intro i _
      exact Nat.sub_le _ _
    · refine ⟨0, Finset.mem_univ _, ?_⟩
      exact Nat.sub_lt (he 0) hpos
  have hsmallSum : (∑ i, Fin.append d e' i) < (∑ i, Fin.append d e i) := by
    simpa only [Fin.sum_univ_add, Fin.append_left, Fin.append_right,
      Nat.add_lt_add_iff_left] using hsumTail
  have hposList : ∀ i, 0 < Fin.append d e' i := by
    intro i
    induction i using Fin.addCases with
    | left j => simpa only [Fin.append_left] using hd j
    | right j => simpa only [Fin.append_right] using hposTail j
  have hle := genericHilbertFunction_reflection_le (by decide : 0 < 4)
    d hd e' v h hvhh
  rw [hShift, hvh, hind _ _ hposList hsmallSum] at hle
  have hvt : v ≤ MonomialCI.topDegree d := Nat.sub_le _ _
  have htrunc := predictedHilbertFunction_append_ci_eq_toNat_of_no_pairs
    (by decide : 0 < 4) d e' hd hvt hpairs₁
  have hCI := MonomialCI.finrank_degreePiece_complement ℚ d v hvt
  have hbase : predictionCoefficient 4 d (v+h) = predictionCoefficient 4 d v := by
    rw [← MonomialCI.hilbertFunction_eq_predictionCoefficient ℚ (by decide : 0 < 4) d (v+h),
      ← MonomialCI.hilbertFunction_eq_predictionCoefficient ℚ (by decide : 0 < 4) d v]
    change hilbertFunction ℚ 4 (MonomialCI.ideal ℚ d) v =
      hilbertFunction ℚ 4 (MonomialCI.ideal ℚ d) (MonomialCI.topDegree d-v) at hCI
    rw [show MonomialCI.topDegree d-v = v+h by change σ-v = v+h; omega] at hCI
    exact congrArg (fun x : ℕ => (x : ℤ)) hCI.symm
  have hsigned := predictionCoefficient_append_shift_eq_of_no_pairs
    4 d e' hpairs₁ hpairs₂ hbase
  rw [hShift, hvh] at hsigned
  rwa [htrunc, ← hsigned] at hle

end FrobergFourMixed

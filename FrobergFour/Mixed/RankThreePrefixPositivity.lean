module

public import FrobergFour.Mixed.DegreeInduction
public import FrobergFour.Mixed.ReflectionGeneric
import Lean.Elab.Tactic.Omega

/-! The prefix Hilbert-function estimates used in the rank-three shift choice. -/

@[expose] public section

noncomputable section

namespace FrobergFourMixed.RankThree

open scoped BigOperators

/-- Adding equations makes the generic degree piece smaller. -/
theorem genericHilbertFunction_le_prefix {r m : ℕ} (hm : m ≤ r)
    (d : ℕ → ℕ) (n t : ℕ) :
    genericHilbertFunction n (fun i : Fin r => d i) t ≤
      genericHilbertFunction n (fun i : Fin m => d i) t := by
  let D (i : Fin r) := d i.val
  let P (i : Fin m) := d i.val
  let e : Fin m ↪ Fin r := Fin.castLEEmb hm
  let K := GenericField n D
  let f := coefficientForms K n D (genericCoefficients n D)
  let g (i : Fin m) : Forms K n (P i) := f (e i)
  have he : ∀ i, D (e i) = P i := fun _ => rfl
  have hsub : hilbertFunction K n (degreeIdeal K n P g) t =
      genericHilbertFunction n P t :=
    genericHilbertFunction_of_coefficient_sublist D P e he t
  have hle : degreeIdeal K n P g ≤ degreeIdeal K n D f := by
    apply Ideal.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact Ideal.subset_span ⟨e i, rfl⟩
  have hquot := hilbertFunction_le_of_ideal_le hle t
  rw [hsub] at hquot
  exact hquot

/-- The positivity of the degree-(t) quotient implies positivity of the
signed coefficient in degree (t-1) for every prefix. -/
theorem prefix_prediction_pos {r t : ℕ} (d : ℕ → ℕ) (hr : 4 ≤ r) (ht : 0 < t)
    (hcut : IsCutoffTest hr (fun i : Fin r => d i) t)
    (hd : ∀ i < r, 0 < d i)
    (hnz : 0 < genericHilbertFunction 4 (fun i : Fin r => d i) t)
    (hind : ∀ m (e : Fin m → ℕ), (∀ i, 0 < e i) →
      (∑ i, e i) < (∑ i : Fin r, d i) →
      ∀ v, genericHilbertFunction 4 e v = predictedHilbertFunction 4 e v)
    (m : ℕ) (hm : m ≤ r) :
    0 < predictionCoefficient 4 (fun i : Fin m => d i) (t-1) := by
  by_cases he : m = r
  · subst m
    apply predictionCoefficient_pos_of_lt_firstNonpositive hr
    rcases hcut with h | h <;> omega
  have hmr : m < r := lt_of_le_of_ne hm he
  have hsum : (∑ i : Fin m, d i) < ∑ i : Fin r, d i := by
    rw [Fin.sum_univ_eq_sum_range, Fin.sum_univ_eq_sum_range]
    have hR : m + (r-m) = r := by omega
    conv_rhs => rw [← hR, Finset.sum_range_add]
    have hpart : d m ≤ ∑ j ∈ Finset.range (r-m), d (m+j) := by
      simpa using Finset.single_le_sum (s := Finset.range (r-m))
        (f := fun j => d (m+j)) (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega : 0 < r-m))
    have hdm := hd m hmr
    omega
  have hpos := hnz.trans_le (genericHilbertFunction_le_prefix hm d 4 t)
  rw [hind m _ (fun i => hd i (i.isLt.trans_le hm)) hsum t] at hpos
  by_contra! hnon
  rw [predictedHilbertFunction,
    positiveTruncation_zero_of_nonpositive (Nat.sub_le t 1) hnon] at hpos
  exact (Nat.lt_irrefl 0) hpos

/-- Positivity after five general equations forces the first-five degree sum
to exceed the middle-degree bound for the first four equations and the fifth
Lefschetz power. -/
theorem five_degree_bound {r t : ℕ} (d : ℕ → ℕ) (hr : 5 ≤ r)
    (hd : ∀ i < r, 0 < d i) (hdt : d 4 ≤ t)
    (hnz : 0 < genericHilbertFunction 4 (fun i : Fin r => d i) t) :
    2*t+5 ≤ ∑ i ∈ Finset.range 5, d i := by
  let a (i : Fin 4) := d i.val
  let b (_ : Fin 1) := d 4
  have hab : Fin.append a b = (fun i : Fin 5 => d i.val) := by
    funext i
    induction i using Fin.addCases with
    | left j => simp [a]
    | right j =>
      rw [Fin.append_right]
      simp [b]
  have hpos := hnz.trans_le (genericHilbertFunction_le_prefix hr d 4 t)
  by_contra! hsum
  have htop : MonomialCI.topDegree a + 4 = ∑ i ∈ Finset.range 4, d i := by
    unfold MonomialCI.topDegree
    have hn : (∑ _i : Fin 4, (1 : ℕ)) = 4 := by simp
    conv_lhs =>
      arg 2
      rw [← hn]
    rw [← Finset.sum_add_distrib]
    have ha (i : Fin 4) : 1 ≤ a i := hd i.val (i.isLt.trans_le (by omega))
    simp only [Nat.sub_add_cancel (ha _)]
    exact Fin.sum_univ_eq_sum_range d 4
  rw [Finset.sum_range_succ, ← htop] at hsum
  have hzero := genericHilbertFunction_zero_of_tail_lefschetz a
    (fun i => hd i.val (i.isLt.trans_le (by omega))) b 0 t hdt (by change _ ≤ 2*(t-d 4)+d 4; omega)
  rw [hab] at hzero
  omega

end FrobergFourMixed.RankThree

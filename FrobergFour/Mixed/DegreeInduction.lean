module

public import FrobergFour.Mixed.DegreeOrder
public import FrobergFour.Mixed.GenericLefschetz
public import FrobergFour.Mixed.GenericRegular
public import FrobergFour.Mixed.LinearGenerator
public import FrobergFour.Mixed.PruningGeneric

/-! Assembly by induction on the total degree.  The remaining geometric
upper bounds are needed only on sorted lists of at least six nonlinear forms,
with every generator strictly below the selected test degree. -/

@[expose] public section

noncomputable section

open scoped BigOperators

namespace FrobergFourMixed

universe u

theorem genericHilbertFunction_reindex {n r s : ℕ} (d : Fin r → ℕ)
    (e : Fin s ≃ Fin r) (t : ℕ) :
    genericHilbertFunction n (d ∘ e) t = genericHilbertFunction n d t := by
  have hle {a b : ℕ} (g : Fin a → ℕ) (E : Fin b ≃ Fin a) :
      genericHilbertFunction n (g ∘ E) t ≤ genericHilbertFunction n g t := by
    obtain ⟨f, hf⟩ := genericHilbertFunction_attained_rat (n := n) g t
    have h := genericHilbertFunction_le_tuple (d := g ∘ E) (fun i => f (E i)) t
    rwa [degreeIdeal_reindex g E f, hf] at h
  refine le_antisymm (hle d e) ?_
  have he : (d ∘ e) ∘ e.symm = d := by funext i; simp
  simpa only [he] using hle (d ∘ e) e.symm

theorem predictedHilbertFunction_reindex {n r s : ℕ} (d : Fin r → ℕ)
    (e : Fin s ≃ Fin r) (t : ℕ) :
    predictedHilbertFunction n (d ∘ e) t = predictedHilbertFunction n d t := by
  have h : predictionCoefficient n (d ∘ e) = predictionCoefficient n d := by
    funext v
    rw [predictionCoefficient, predictionSeries_reindex, predictionCoefficient]
  simp only [predictedHilbertFunction, h]

/-- Express the geometric test as an upper bound against the positive
truncation. This includes both the positive predecessor and the zero test. -/
def IsCutoffTest {r : ℕ} (hr : 4 ≤ r) (d : Fin r → ℕ) (t : ℕ) : Prop :=
  t = firstNonpositive hr d - 1 ∨ t = firstNonpositive hr d

theorem genericHilbertFunction_four_variables_of_tests
    (hthree : ∀ {r : ℕ} (d : Fin r → ℕ), (∀ i, 0 < d i) → ∀ t,
      genericHilbertFunction 3 d t = predictedHilbertFunction 3 d t)
    (hreduction : ∀ {r : ℕ} (hr : 6 ≤ r) (d : Fin r → ℕ), (∀ i, 0 < d i) →
      (∀ t, IsCutoffTest (by omega) d t →
        genericHilbertFunction 4 d t ≤ predictedHilbertFunction 4 d t) →
      ∀ v, genericHilbertFunction 4 d v = predictedHilbertFunction 4 d v)
    (hgeometric : ∀ {r : ℕ} (hr : 6 ≤ r) (d : Fin r → ℕ), Monotone d →
      (∀ (s : ℕ) (e : Fin s → ℕ), (∀ i, 0 < e i) → (∑ i, e i) < (∑ i, d i) →
        ∀ v, genericHilbertFunction 4 e v = predictedHilbertFunction 4 e v) →
      ∀ t, IsCutoffTest (by omega) d t → (∀ i, 2 ≤ d i) → (∀ i, d i < t) →
        genericHilbertFunction 4 d t ≤ predictedHilbertFunction 4 d t)
    {r : ℕ} (d : Fin r → ℕ) (hd : ∀ i, 0 < d i) (v : ℕ) :
    genericHilbertFunction 4 d v = predictedHilbertFunction 4 d v := by
  classical
  suffices hall : ∀ m (r : ℕ) (d : Fin r → ℕ), (∑ i, d i) = m → (∀ i, 0 < d i) →
      ∀ v, genericHilbertFunction 4 d v = predictedHilbertFunction 4 d v from
    hall _ r d rfl hd v
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro r d hm hd v
    by_cases hsmall : r ≤ 4
    · exact genericHilbertFunction_eq_predicted_of_le (by decide : 0 < 4) hsmall d v
    by_cases hf : r = 5
    · subst r
      obtain ⟨D, hD, hAll⟩ := rationalGenericHilbertAll_lefschetz.{0} (by decide : 0 < 4) d hd
      obtain ⟨U, hU, hDegree⟩ := genericHilbertFunction_principal_open.{0} (n := 4) d v
      obtain ⟨a, ha⟩ := exists_eval₂_rat_ne_zero (K := ℚ) (mul_ne_zero hD hU)
      rw [MvPolynomial.eval₂_mul, mul_ne_zero_iff] at ha
      exact (hDegree ℚ a ha.2).symm.trans ((hAll ℚ).2 a ha.1 v)
    have h6 : 6 ≤ r := by omega
    let e := Tuple.sort d
    let ds := d ∘ e
    have hsort : Monotone ds := Tuple.monotone_sort d
    have hpos : ∀ i, 0 < ds i := fun i => hd (e i)
    have hsum : (∑ i, ds i) = m := (Equiv.sum_comp e d).trans hm
    have hind : ∀ (s : ℕ) (g : Fin s → ℕ), (∀ i, 0 < g i) →
        (∑ i, g i) < (∑ i, ds i) → ∀ w, genericHilbertFunction 4 g w = predictedHilbertFunction 4 g w :=
      fun s g hg hlt => ih _ (hlt.trans_eq hsum) s g rfl hg
    rw [← genericHilbertFunction_reindex d e, ← predictedHilbertFunction_reindex d e]
    apply hreduction h6 ds hpos _ v
    intro t ht
    by_cases hdrop : ∃ i, t ≤ ds i
    · apply (genericHilbertFunction_test_degree_of_prune (by decide : 0 < 4) ds hpos t _ hdrop hind).le
      intro w hw
      apply predictionCoefficient_pos_of_lt_firstNonpositive (by omega : 4 ≤ r) ds
      rcases ht with ht | ht <;> omega
    have hactive (i) : ds i < t := lt_of_not_ge (fun h => hdrop ⟨i, h⟩)
    by_cases hmin : ∀ i, 2 ≤ ds i
    · exact hgeometric h6 ds hsort hind t ht hmin hactive
    cases r with
    | zero => omega
    | succ s =>
      have hhead : ds 0 = 1 := by
        push Not at hmin
        obtain ⟨i, hi⟩ := hmin
        have hle := hsort (Fin.zero_le i)
        have hp := hpos 0
        omega
      have hcons : Fin.cons 1 (Fin.tail ds) = ds := by
        simpa only [hhead] using Fin.cons_self_tail ds
      rw [← hcons]
      exact genericHilbertFunction_cons_one_le_prediction (Fin.tail ds) t
        (hthree (Fin.tail ds) (fun i => hpos i.succ) t)

/-- Descent from the proven generic Hilbert functions to a single nonempty
rational principal open, including the positive-dimensional cases. -/
theorem mainStatement_of_genericHilbertFunction
    (h : ∀ {r : ℕ} (d : Fin r → ℕ), (∀ i, 0 < d i) → ∀ t,
      genericHilbertFunction 4 d t = predictedHilbertFunction 4 d t) : MainStatement.{u} := by
  intro r d hd
  by_cases hr : 4 ≤ r
  · exact rationalGenericHilbertAll_of_genericFibre hr d (fun t _ => h d hd t)
  · exact rationalGenericHilbertAll_le_four_by_regularity (Nat.le_of_lt (lt_of_not_ge hr)) d hd

end FrobergFourMixed

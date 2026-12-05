module

public import FrobergFour.Mixed.FourVariableCases
public import FrobergFour.Mixed.PlaneColonBound
public import FrobergFour.Mixed.PlaneNoExcess
public import FrobergFour.Mixed.RetainedPlaneSegment

/-! Reduction of both plane-section branches to the negative specialization
defect at a maximal initial segment of the moving forms. -/

@[expose] public section

noncomputable section

open scoped BigOperators

namespace FrobergFourMixed

open FrobergFour.Mixed.Ternary

/-- Applying the colon bound to a selected split in the original order of
the equations, with the retained forms grouped with the fixed prefix. -/
theorem genericHilbertFunction_plane_colon_of_split {p m k : ℕ} (d : Fin p → ℕ)
    (ret : Fin m → ℕ) (move : Fin k → ℕ) (t : ℕ) (hk : 0 < k)
    (hd : ∀ i, 0 < d i) (hret : ∀ i, 0 < ret i) (hm : ∀ i, 0 < move i)
    (hpairs : ∀ i j, i < j → t < move i + move j)
    (hind : ∀ (r : ℕ) (g : Fin r → ℕ), (∀ i, 0 < g i) →
      (∑ i, g i) < (∑ i, Fin.append d (Fin.append ret (fun j => move j + 1)) i) →
      ∀ v, genericHilbertFunction 4 g v = predictedHilbertFunction 4 g v)
    (hz : 0 ≤ predictionCoefficient 3 (Fin.append d ret) (t+1))
    (hVz : predictionCoefficient 3 (Fin.append d ret) (t+1) ≤
      predictionCoefficient 4 (Fin.append d (Fin.append ret (fun j => move j+1))) (t+1))
    (hprior : ∀ v < t+1, 0 < predictionCoefficient 4
      (Fin.append d (Fin.append ret (fun j => move j+1))) v) :
    genericHilbertFunction 4 (Fin.append d (Fin.append ret (fun j => move j+1))) (t+1) ≤
      predictedHilbertFunction 4 (Fin.append d (Fin.append ret (fun j => move j+1))) (t+1) := by
  let D := Fin.append d (Fin.append ret (fun j => move j+1))
  let E := Fin.append (Fin.append d ret) (fun j => move j+1)
  let σ : Fin (p+m+k) ≃ Fin (p+(m+k)) := finCongr (Nat.add_assoc ..)
  have he : E = D ∘ σ := Fin.append_assoc d ret _
  have hsum : (∑ i, E i) = ∑ i, D i := by rw [he]; exact Equiv.sum_comp σ D
  have hco (v : ℕ) : predictionCoefficient 4 E v = predictionCoefficient 4 D v := by
    rw [he, predictionCoefficient, predictionSeries_reindex, predictionCoefficient]
  have hpos (i : Fin (p+m)) : 0 < Fin.append d ret i := by
    induction i using Fin.addCases with
    | left j => simpa only [Fin.append_left] using hd j
    | right j => simpa only [Fin.append_right] using hret j
  have hle := genericHilbertFunction_planeSpecialization_test_le_of_induction 3
    (Fin.append d ret) move t hk hpos hm hpairs
    (fun r g hg hlt => hind r g hg (hlt.trans_eq hsum))
    (fun _ => genericHilbertFunction_ternary) hz (hVz.trans_eq (hco _).symm)
    (fun v hv => (hprior v hv).trans_eq (hco v).symm)
  change genericHilbertFunction 4 E (t+1) ≤ predictedHilbertFunction 4 E (t+1) at hle
  rwa [he, genericHilbertFunction_reindex, predictedHilbertFunction_reindex] at hle

/-- At a cutoff test the no-excess and nonnegative colon cases already give
the required bound. Otherwise the selected segment has positive plane
dimension and it strictly exceeds the original signed count. -/
theorem plane_upper_or_negative_specialization_defect {p s : ℕ} (hp : p < 3)
    (d : Fin p → ℕ) (e : Fin s → ℕ) (t : ℕ) (ht : 0 < t)
    (hd : ∀ i, 0 < d i) (he : ∀ i, 2 ≤ e i)
    (hpairs : ∀ i j, i < j → t+2 ≤ e i + e j)
    (hprior : ∀ v < t, 0 < predictionCoefficient 4 (Fin.append d e) v)
    (hind : ∀ (r : ℕ) (g : Fin r → ℕ), (∀ i, 0 < g i) →
      (∑ i, g i) < (∑ i, Fin.append d e i) →
      ∀ v, genericHilbertFunction 4 g v = predictedHilbertFunction 4 g v) :
    genericHilbertFunction 4 (Fin.append d e) t ≤ predictedHilbertFunction 4 (Fin.append d e) t ∨
    ∃ m, ∃ hm : m < s,
      let retained (i : Fin m) := e (i.castLE hm.le)
      let z := predictionCoefficient 3 (Fin.append d retained) t
      0 < z ∧ z ≤ shiftedSequence (predictionCoefficient 3 d) (e ⟨m, hm⟩) t ∧
        (∀ v ≤ t, 0 < predictionCoefficient 3 (Fin.append d retained) v) ∧
        predictionCoefficient 4 (Fin.append d e) t < z := by
  have hpair (i j : Fin s) (hij : i < j) : t < e i + e j := by have := hpairs i j hij; omega
  let W := ∑ i, shiftedSequence (predictionCoefficient 3 d) (e i) t
  by_cases hfit : W ≤ predictionCoefficient 3 d t
  · left
    rw [prediction_eq_toNat_of_priorPositive hprior]
    exact (genericHilbertFunction_plane_no_excess hp d e hd t hpair hfit
      (genericHilbertFunction_ternary _ (by
        intro i
        induction i using Fin.addCases with
        | left j => simpa only [Fin.append_left] using hd j
        | right j => simpa only [Fin.append_right] using (show 0 < e j by have := he j; omega)))).le
  obtain ⟨m, hm, hz, hnext, hpos⟩ := exists_positive_retained_plane_segment hp d e hd t hpair (le_of_not_ge hfit)
  by_cases hlt : predictionCoefficient 4 (Fin.append d e) t <
      predictionCoefficient 3 (Fin.append d (fun i : Fin m => e (i.castLE hm.le))) t
  · exact Or.inr ⟨m, hm, hz, hnext, hpos, hlt⟩
  left
  obtain ⟨k, hsk⟩ : ∃ k, s = m+k := ⟨s-m, by omega⟩
  subst s
  obtain ⟨v, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht.ne'
  let R (i : Fin m) := e (i.castAdd k)
  let G (j : Fin k) := e (j.natAdd m)-1
  have hsplit : Fin.append R (fun j => G j+1) = e := by
    have htail : (fun j => G j+1) = fun j => e (j.natAdd m) := by
      funext j
      exact Nat.sub_add_cancel (by have := he (j.natAdd m); omega)
    rw [htail]
    exact Fin.append_castAdd_natAdd
  have hg (j : Fin k) : 0 < G j := by dsimp [G]; have := he (j.natAdd m); omega
  have hgp (i j : Fin k) (hij : i < j) : v < G i+G j := by
    have h := hpairs (i.natAdd m) (j.natAdd m) (Nat.add_lt_add_left hij m)
    dsimp [G]
    omega
  have hret (i : Fin m) : 0 < R i := by have := he (i.castAdd k); dsimp [R]; omega
  rw [← hsplit]
  exact genericHilbertFunction_plane_colon_of_split d R G v (by omega) hd hret hg hgp
    (by simpa only [hsplit] using hind) hz.le
    (by rw [hsplit]; exact le_of_not_gt hlt)
    (by simpa only [hsplit] using hprior)

end FrobergFourMixed

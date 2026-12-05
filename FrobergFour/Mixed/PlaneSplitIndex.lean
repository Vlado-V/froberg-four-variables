module

public import FrobergFour.Mixed.DegreeInduction
public import FrobergFour.Mixed.PlaneDescentSeries

/-! Splitting the moving list at the retained initial segment preserves its
order and reindexes the degree counts and the generic Hilbert function. -/

@[expose] public section

open scoped BigOperators

namespace FrobergFourMixed

variable {p s m : ℕ}

def planeRetainedDegrees (e : Fin s → ℕ) (hm : m ≤ s) : Fin m → ℕ :=
  fun i => e (i.castLE hm)

def planeTailIndex (hm : m ≤ s) (j : Fin (s - m)) : Fin s :=
  (Fin.natAdd m j).cast (Nat.add_sub_of_le hm)

def planeTailDegrees (e : Fin s → ℕ) (hm : m ≤ s) : Fin (s - m) → ℕ :=
  fun j => e (planeTailIndex hm j)

def planeSplitEquiv (p : ℕ) (hm : m ≤ s) : Fin ((p + m) + (s - m)) ≃ Fin (p + s) :=
  finCongr ((Nat.add_assoc p m (s - m)).trans (congrArg (p + ·) (Nat.add_sub_of_le hm)))

theorem append_planeRetained_tail (e : Fin s → ℕ) (hm : m ≤ s) :
    Fin.append (planeRetainedDegrees e hm) (planeTailDegrees e hm) =
      e ∘ Fin.cast (Nat.add_sub_of_le hm) := by
  let f := e ∘ Fin.cast (Nat.add_sub_of_le hm)
  change _ = f
  have hleft : (fun i : Fin m => f (Fin.castAdd (s - m) i)) =
      planeRetainedDegrees e hm := by
    funext i
    exact congrArg e (Fin.ext rfl)
  have hright : (fun j : Fin (s - m) => f (Fin.natAdd m j)) =
      planeTailDegrees e hm := rfl
  rw [← hleft, ← hright]
  exact Fin.append_castAdd_natAdd

theorem append_append_planeRetained_tail (d : Fin p → ℕ) (e : Fin s → ℕ) (hm : m ≤ s) :
    Fin.append (Fin.append d (planeRetainedDegrees e hm)) (planeTailDegrees e hm) =
      Fin.append d e ∘ planeSplitEquiv p hm := by
  rw [Fin.append_assoc, append_planeRetained_tail, Fin.append_cast_right]
  funext i
  exact congrArg (Fin.append d e) (Fin.ext rfl)

theorem degreeSum_planeSplit (d : Fin p → ℕ) (e : Fin s → ℕ) (hm : m ≤ s) :
    (∑ i, Fin.append (Fin.append d (planeRetainedDegrees e hm)) (planeTailDegrees e hm) i) =
      ∑ i, Fin.append d e i := by
  rw [append_append_planeRetained_tail]
  exact Equiv.sum_comp (planeSplitEquiv p hm) (Fin.append d e)

theorem predictionCoefficient_planeSplit (n : ℕ) (d : Fin p → ℕ) (e : Fin s → ℕ)
    (hm : m ≤ s) (t : ℕ) :
    predictionCoefficient n
        (Fin.append (Fin.append d (planeRetainedDegrees e hm)) (planeTailDegrees e hm)) t =
      predictionCoefficient n (Fin.append d e) t := by
  rw [append_append_planeRetained_tail, predictionCoefficient, predictionSeries_reindex,
    predictionCoefficient]

theorem genericHilbertFunction_planeSplit (n : ℕ) (d : Fin p → ℕ) (e : Fin s → ℕ)
    (hm : m ≤ s) (t : ℕ) :
    genericHilbertFunction n
        (Fin.append (Fin.append d (planeRetainedDegrees e hm)) (planeTailDegrees e hm)) t =
      genericHilbertFunction n (Fin.append d e) t := by
  rw [append_append_planeRetained_tail, genericHilbertFunction_reindex]

theorem predictedHilbertFunction_planeSplit (n : ℕ) (d : Fin p → ℕ) (e : Fin s → ℕ)
    (hm : m ≤ s) (t : ℕ) :
    predictedHilbertFunction n
        (Fin.append (Fin.append d (planeRetainedDegrees e hm)) (planeTailDegrees e hm)) t =
      predictedHilbertFunction n (Fin.append d e) t := by
  rw [append_append_planeRetained_tail, predictedHilbertFunction_reindex]

theorem planeTailIndex_strictMono (hm : m ≤ s) : StrictMono (planeTailIndex hm) := by
  intro i j h
  change m + i.val < m + j.val
  exact Nat.add_lt_add_left h m

theorem planeRetained_mono {e : Fin s → ℕ} (hm : m ≤ s) (he : Monotone e) :
    Monotone (planeRetainedDegrees e hm) :=
  fun _ _ hij => he hij

theorem planeTail_mono {e : Fin s → ℕ} (hm : m ≤ s) (he : Monotone e) :
    Monotone (planeTailDegrees e hm) :=
  he.comp (planeTailIndex_strictMono hm).monotone

theorem planeTail_at_or_after_split {e : Fin s → ℕ} (hm : m < s) (he : Monotone e)
    (j : Fin (s - m)) : e ⟨m, hm⟩ ≤ planeTailDegrees e hm.le j := by
  apply he
  change m ≤ m + j.val
  omega

theorem planeTail_cofactor_le_at_split {e : Fin s → ℕ} (hm : m < s) (he : Monotone e)
    (t : ℕ) (j : Fin (s - m)) :
    t - planeTailDegrees e hm.le j ≤ t - e ⟨m, hm⟩ :=
  Nat.sub_le_sub_left (planeTail_at_or_after_split hm he j) t

theorem planeTail_noPair {e : Fin s → ℕ} (hm : m ≤ s) {t : ℕ}
    (hpairs : ∀ i j, i < j → t < e i + e j) (i j : Fin (s - m)) (hij : i < j) :
    t < planeTailDegrees e hm i + planeTailDegrees e hm j :=
  hpairs _ _ (planeTailIndex_strictMono hm hij)

/-- Both moving degrees drop by one, so an original pair sum above (t+1)
stays above the degree (t-1) of the lowered test. -/
theorem planeTail_lowered_noPair {e : Fin s → ℕ} (hm : m ≤ s) {t : ℕ} (ht : 1 ≤ t)
    (hpairs : ∀ i j, i < j → t + 1 < e i + e j) (i j : Fin (s - m)) (hij : i < j) :
    t - 1 < (planeTailDegrees e hm i - 1) + (planeTailDegrees e hm j - 1) := by
  have h := planeTail_noPair hm hpairs i j hij
  omega

theorem planeTail_lowered_noPair_prev {e : Fin s → ℕ} (hm : m ≤ s) {t : ℕ} (ht : 1 ≤ t)
    (hpairs : ∀ i j, i < j → t + 1 < e i + e j) (i j : Fin (s - m)) (hij : i < j) :
    t - 2 < (planeTailDegrees e hm i - 1) + (planeTailDegrees e hm j - 1) := by
  have h := planeTail_lowered_noPair hm ht hpairs i j hij
  omega

theorem planeTail_lowered_add_one {e : Fin s → ℕ} (hm : m ≤ s) (he : ∀ i, 0 < e i) :
    (fun j => (planeTailDegrees e hm j - 1) + 1) = planeTailDegrees e hm := by
  funext j
  exact Nat.sub_add_cancel (he (planeTailIndex hm j))

theorem planeTail_lowered_pos {e : Fin s → ℕ} (hm : m ≤ s) (he : ∀ i, 2 ≤ e i)
    (j : Fin (s - m)) : 0 < planeTailDegrees e hm j - 1 := by
  have h := he (planeTailIndex hm j)
  change 2 ≤ planeTailDegrees e hm j at h
  omega

/-- Lowering the nonempty moving tail strictly decreases the total degree,
with the original list in its original order. -/
theorem degreeSum_planeSplit_lowered_lt (d : Fin p → ℕ) (e : Fin s → ℕ)
    (hm : m < s) (he : ∀ i, 0 < e i) :
    (∑ i, Fin.append (Fin.append d (planeRetainedDegrees e hm.le))
      (fun j => planeTailDegrees e hm.le j - 1) i) < ∑ i, Fin.append d e i := by
  have hs := degreeSum_planeSplit d e hm.le
  have htail : (∑ j, (planeTailDegrees e hm.le j - 1)) + (s - m) =
      ∑ j, planeTailDegrees e hm.le j := by
    calc
      _ = ∑ j, ((planeTailDegrees e hm.le j - 1) + 1) := by
        simp [Finset.sum_add_distrib]
      _ = _ := by rw [planeTail_lowered_add_one hm.le he]
  simp only [Fin.sum_univ_add, Fin.append_left, Fin.append_right] at hs ⊢
  omega

/-- All pairs among the moving equations still have sums above the lowered
test, including pairs that straddle the retained and moving blocks. -/
theorem planeRetained_append_lowered_noPair {e : Fin s → ℕ} (hm : m ≤ s) {t : ℕ} (ht : 1 ≤ t)
    (hpairs : ∀ i j, i < j → t + 1 < e i + e j) (i j : Fin (m + (s - m))) (hij : i < j) :
    t - 1 < Fin.append (planeRetainedDegrees e hm) (fun k => planeTailDegrees e hm k - 1) i +
      Fin.append (planeRetainedDegrees e hm) (fun k => planeTailDegrees e hm k - 1) j := by
  let p := Fin.append (planeRetainedDegrees e hm) (planeTailDegrees e hm)
  let q := Fin.append (planeRetainedDegrees e hm) (fun k => planeTailDegrees e hm k - 1)
  change t - 1 < q i + q j
  have hbound (k : Fin (m + (s - m))) : p k ≤ q k + 1 := by
    induction k using Fin.addCases with
    | left k => simp [p, q]
    | right k => simp only [p, q, Fin.append_right]; omega
  have h := hpairs (i.cast (Nat.add_sub_of_le hm)) (j.cast (Nat.add_sub_of_le hm)) hij
  have hsplit : p = e ∘ Fin.cast (Nat.add_sub_of_le hm) := append_planeRetained_tail e hm
  change t + 1 < (e ∘ Fin.cast (Nat.add_sub_of_le hm)) i +
    (e ∘ Fin.cast (Nat.add_sub_of_le hm)) j at h
  rw [← hsplit] at h
  have hi := hbound i
  have hj := hbound j
  omega

/-- The two signed coefficients of the lowered list, using the original list
before reindexing and the retained degrees after the split. -/
theorem predictionCoefficient_planeSplit_lowered_two_degrees
    (n : ℕ) (d : Fin p → ℕ) (e : Fin s → ℕ) (hm : m ≤ s) (v : ℕ)
    (he : ∀ i, 0 < e i) (hpairs : ∀ i j, i < j → v + 3 < e i + e j) :
    let retained := Fin.append d (planeRetainedDegrees e hm)
    let lowered := Fin.append retained (fun j => planeTailDegrees e hm j - 1)
    let original := Fin.append d e
    predictionCoefficient (n+1) lowered (v+1) =
        predictionCoefficient (n+1) original (v+2) -
          predictionCoefficient n retained (v+2) ∧
      predictionCoefficient (n+1) lowered v =
        predictionCoefficient (n+1) original (v+2) -
          predictionCoefficient n original (v+2) - predictionCoefficient n retained (v+1) := by
  have h := predictionCoefficient_lowered_tail_two_degrees n
    (Fin.append d (planeRetainedDegrees e hm)) (fun j => planeTailDegrees e hm j - 1) v
      (fun i j hij => by
        have hpair := planeTail_lowered_noPair hm (t := v + 2) (by omega) hpairs i j hij
        omega)
  dsimp only at h ⊢
  rw [planeTail_lowered_add_one hm he] at h
  simpa only [predictionCoefficient_planeSplit] using h

theorem predictionCoefficient_planeSplit_lowered_at
    (n : ℕ) (d : Fin p → ℕ) (e : Fin s → ℕ) (hm : m ≤ s) (t : ℕ)
    (ht : 2 ≤ t) (he : ∀ i, 0 < e i) (hpairs : ∀ i j, i < j → t + 1 < e i + e j) :
    let retained := Fin.append d (planeRetainedDegrees e hm)
    let lowered := Fin.append retained (fun j => planeTailDegrees e hm j - 1)
    let original := Fin.append d e
    predictionCoefficient (n+1) lowered (t-1) =
        predictionCoefficient (n+1) original t - predictionCoefficient n retained t ∧
      predictionCoefficient (n+1) lowered (t-2) =
        predictionCoefficient (n+1) original t -
          predictionCoefficient n original t - predictionCoefficient n retained (t-1) := by
  have h₁ : t - 2 + 1 = t - 1 := by omega
  have h₂ : t - 2 + 2 = t := by omega
  have h := predictionCoefficient_planeSplit_lowered_two_degrees n d e hm (t - 2) he
    (fun i j hij => by have hpair := hpairs i j hij; omega)
  simpa only [h₁, h₂] using h

/-- Degree induction gives the positive parts of both signed coefficients of
the lowered generic quotient. -/
theorem genericHilbertFunction_planeSplit_lowered_at
    (n : ℕ) (hp : p < n+1) (d : Fin p → ℕ) (e : Fin s → ℕ) (hm : m < s) (t : ℕ)
    (ht : 2 ≤ t) (hd : ∀ i, 0 < d i) (he : ∀ i, 2 ≤ e i)
    (hpairs : ∀ i j, i < j → t + 1 < e i + e j)
    (hind : ∀ (r : ℕ) (g : Fin r → ℕ), (∀ i, 0 < g i) →
      (∑ i, g i) < (∑ i, Fin.append d e i) →
      ∀ v, genericHilbertFunction (n+1) g v = predictedHilbertFunction (n+1) g v) :
    let retained := Fin.append d (planeRetainedDegrees e hm.le)
    let lowered := Fin.append retained (fun j => planeTailDegrees e hm.le j - 1)
    let original := Fin.append d e
    genericHilbertFunction (n+1) lowered (t-1) =
        (predictionCoefficient (n+1) original t - predictionCoefficient n retained t).toNat ∧
      genericHilbertFunction (n+1) lowered (t-2) =
        (predictionCoefficient (n+1) original t -
          predictionCoefficient n original t - predictionCoefficient n retained (t-1)).toNat := by
  let R := planeRetainedDegrees e hm.le
  let T (j : Fin (s-m)) := planeTailDegrees e hm.le j - 1
  let L := Fin.append (Fin.append d R) T
  let L' := Fin.append d (Fin.append R T)
  let equiv : Fin (p + m + (s-m)) ≃ Fin (p + (m + (s-m))) := finCongr (Nat.add_assoc ..)
  have hReindex : L = L' ∘ equiv := Fin.append_assoc d R T
  have he' (i) : 0 < e i := (by decide : 0 < 2).trans_le (he i)
  have hpos (i : Fin (p + m + (s-m))) : 0 < L i := by
    induction i using Fin.addCases with
    | right j =>
        simpa only [L, Fin.append_right] using planeTail_lowered_pos hm.le he j
    | left i =>
        simp only [L, Fin.append_left]
        induction i using Fin.addCases with
        | left j => simpa only [Fin.append_left] using hd j
        | right j =>
            simpa only [Fin.append_right, R, planeRetainedDegrees] using he' (j.castLE hm.le)
  have hpred (v : ℕ) (hv : v ≤ t - 1) :
      genericHilbertFunction (n+1) L v = (predictionCoefficient (n+1) L v).toNat := by
    have hcoef : predictionCoefficient (n+1) L v = predictionCoefficient (n+1) L' v := by
      unfold predictionCoefficient
      rw [hReindex, predictionSeries_reindex]
    rw [hind _ L hpos (degreeSum_planeSplit_lowered_lt d e hm he') v, hcoef, hReindex,
      predictedHilbertFunction_reindex]
    exact predictedHilbertFunction_append_partialCI_eq_toNat_of_no_pairs hp d (Fin.append R T)
      hd (fun i j hij => hv.trans_lt (planeRetained_append_lowered_noPair hm.le (by omega)
        hpairs i j hij))
  obtain ⟨h₁, h₂⟩ := predictionCoefficient_planeSplit_lowered_at n d e hm.le t ht he' hpairs
  exact ⟨(hpred _ le_rfl).trans (congrArg Int.toNat h₁),
    (hpred _ (by omega)).trans (congrArg Int.toNat h₂)⟩

end FrobergFourMixed

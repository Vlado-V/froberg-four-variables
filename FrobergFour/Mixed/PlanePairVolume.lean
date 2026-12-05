module

public import FrobergFour.Mixed.PlanePairSegment
public import FrobergFour.Mixed.PlaneSplitIndex

/-! The volume inequality for the ordinary two-equation plane deformation. -/

@[expose] public section

open scoped BigOperators

namespace FrobergFour.Mixed

open FrobergFourMixed

theorem planePair_ordinary_tail_degree_sum {s : ℕ} (d : Fin 2 → ℕ)
    (e : Fin (s+2) → ℕ) (hd : d 0 ≤ d 1) (hde : d 1 ≤ e 0) (he : Monotone e) {t : ℕ}
    (hmiddle : 2*t+4 ≤ d 0+d 1+e 0+e 1) : ∀ i j, i < j → t+2 ≤ e i+e j := by
  intro i j hij
  have hj : (1 : Fin (s+2)) ≤ j := by
    change 1 % (s+2) ≤ j.val
    rw [Nat.mod_eq_of_lt (by omega)]
    change i.val < j.val at hij
    omega
  have h0 := he (Fin.zero_le i)
  have h1 := he hj
  have h01 := he (Fin.zero_le (1 : Fin (s+2)))
  omega

/-- In the ordinary branch the first two retained equations and their
cofactors are both at least as large as every lowered cofactor. -/
theorem planePair_ordinary_tail_cofactor_bound {s : ℕ} (e : Fin (s+2) → ℕ) (he : Monotone e)
    {t : ℕ} (hpair : t+2 ≤ e 0+e 1) (j : Fin (s+2)) (hj : 2 ≤ j.val) :
    t-e j ≤ t-e 0 ∧ t-e j ≤ t-e 1 ∧ t-e j ≤ e 0 ∧ t-e j ≤ e 1 := by
  have h1j : (1 : Fin (s+2)) ≤ j := by
    change 1 % (s+2) ≤ j.val
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  have he01 := he (Fin.zero_le (1 : Fin (s+2)))
  have he0j := he (Fin.zero_le j)
  have he1j := he h1j
  omega

private theorem planePair_finset_sum_range {s : ℕ} (e : Fin (s+2) → ℕ) (t : ℕ)
    (A : ℕ → ℚ) :
    (∑ i ∈ Finset.range (s+2), A (if hi : i < s+2 then t - e ⟨i, hi⟩ else 0)) =
      ∑ i : Fin (s+2), A (t - e i) := by
  rw [← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro i _
  simp only [dite_eq_left i.isLt]

/-- If the original signed count is below the retained plane dimension,
the sum of the plane cofactors exceeds that dimension and the preceding
retained plane dimension by the amount required in Proposition 4.2. -/
theorem planePair_ordinary_volume {s m : ℕ} (d : Fin 2 → ℕ) (e : Fin (s+2) → ℕ)
    (hd : ∀ i, 2 ≤ d i) (hdorder : d 0 ≤ d 1) (hde : d 1 ≤ e 0) (he : Monotone e)
    (t : ℕ) (ht : ciSectionSocle (d 0) (d 1) ≤ t) (hact : ∀ i, e i < t)
    (hmiddle : 2*t+4 ≤ d 0+d 1+e 0+e 1)
    (hm : m < s+2) (hretain : 2 ≤ m)
    (hcross : predictionCoefficient 3 (Fin.append d (fun i : Fin m => e (i.castLE hm.le))) t ≤
      shiftedSequence (predictionCoefficient 3 d) (e ⟨m, hm⟩) t)
    (hV : predictionCoefficient 4 (Fin.append d e) t <
      predictionCoefficient 3 (Fin.append d (fun i : Fin m => e (i.castLE hm.le))) t) :
    predictionCoefficient 3 (Fin.append d (fun i : Fin m => e (i.castLE hm.le))) (t-1) <
      -predictionCoefficient 3 (Fin.append d e) t := by
  let a := d 0
  let b := d 1
  let P := planeSectionHilbert (fun i => ciSectionDifference a b i)
  let B := surfaceCIHilbert (fun i => ciSectionDifference a b i)
  let ρ := ciSectionSocle a b
  let y := t - e 0
  let retained (i : Fin m) := e (i.castLE hm.le)
  let z := predictionCoefficient 3 (Fin.append d retained) t
  let z' := predictionCoefficient 3 (Fin.append d retained) (t-1)
  have hdpos (i : Fin 2) : 0 < d i := (by omega : 0 < (2 : ℕ)).trans_le (hd i)
  have ha : 2 ≤ a := hd 0
  have hb : 2 ≤ b := hd 1
  have ha' : 0 < a := hdpos 0
  have hb' : 0 < b := hdpos 1
  have hact0 := hact 0
  have hact1 := hact 1
  have hy : 1 ≤ y := by dsimp [y]; omega
  have hyρ : y ≤ ρ := by dsimp [ρ, ciSectionSocle, y, a, b]; omega
  have hty : 2*y + ρ + 2 ≤ 2*t := by dsimp [ρ, ciSectionSocle, y, a, b]; omega
  have hpair' := planePair_ordinary_tail_degree_sum d e hdorder hde he hmiddle
  have hpair (i j : Fin (s+2)) (hij : i < j) : t < e i + e j := by
    have := hpair' i j hij
    omega
  have hpairR (i j : Fin m) (hij : i < j) : t-1 < retained i + retained j :=
    (Nat.sub_le _ _).trans_lt (hpair _ _ hij)
  have hymax (i : Fin (s+2)) : t - e i ≤ y := Nat.sub_le_sub_left (he (Fin.zero_le i)) _
  have hPnonneg (u : ℕ) : 0 ≤ P u := by
    unfold P planeSectionHilbert
    exact Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _)
  have hPmono : Monotone P := by
    intro u v huv
    unfold P planeSectionHilbert
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
      (fun _ _ _ => Nat.cast_nonneg _)
  have hPstable {u : ℕ} (hu : ρ ≤ u) : P u = (a : ℚ)*b :=
    ci_section_hilbert_stable ha' hb' hu
  have hPbound (u : ℕ) : P u ≤ (a : ℚ)*b :=
    (hPmono (le_max_left u ρ)).trans (hPstable (le_max_right _ _)).le
  have hPpred (u : ℕ) : (predictionCoefficient 3 d u : ℚ) = P u :=
    predictionCoefficient_three_eq_planeSectionHilbert d hdpos u
  have hBpred (u : ℕ) : (predictionCoefficient 4 d u : ℚ) = B u :=
    predictionCoefficient_four_eq_surfaceCIHilbert d hdpos u
  have hz : (z : ℚ) ≤ P y := by
    have hnext : (z : ℚ) ≤ P (t - e ⟨m, hm⟩) := by
      have hh : (z : ℚ) ≤ (shiftedSequence (predictionCoefficient 3 d) (e ⟨m, hm⟩) t : ℚ) :=
        by exact_mod_cast hcross
      simpa only [shiftedSequence, ite_eq_left (hact ⟨m, hm⟩).le, hPpred] using hh
    exact hnext.trans (hPmono (hymax ⟨m, hm⟩))
  have hz' : (z' : ℚ) = P (t-1) - ∑ i : Fin m, P (t - retained i - 1) := by
    change (predictionCoefficient 3 (Fin.append d retained) (t-1) : ℚ) = _
    rw [predictionCoefficient_append_eq_sub_of_no_pairs _ _ _ hpairR, Int.cast_sub,
      Int.cast_sum, hPpred]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    have hi : retained i < t := hact _
    rw [shiftedSequence, ite_eq_left (show retained i ≤ t-1 by omega), hPpred]
    congr 1
    omega
  let i₀ : Fin m := ⟨0, by omega⟩
  let i₁ : Fin m := ⟨1, by omega⟩
  have hi₀ : retained i₀ = e 0 := rfl
  have hi₁ : retained i₁ = e 1 := by
    apply congrArg e
    apply Fin.ext
    change 1 = 1 % (s+2)
    exact (Nat.mod_eq_of_lt (by omega)).symm
  have hprev : (z' : ℚ) ≤ (a : ℚ)*b - P (y-1) := by
    have hsum := Finset.single_le_sum (f := fun i : Fin m => P (t - retained i - 1))
      (fun i _ => hPnonneg _) (Finset.mem_univ i₀)
    rw [hi₀] at hsum
    change P (y-1) ≤ _ at hsum
    rw [hz']
    linarith only [hPbound (t-1), hsum]
  have hprev₁ : y = 1 → (z' : ℚ) ≤ (a : ℚ)*b - 2 := by
    intro hy1
    have h0 : t - retained i₀ - 1 = 0 := by rw [hi₀]; change y-1 = 0; omega
    have h1 : t - retained i₁ - 1 = 0 := by rw [hi₁]; have := hymax 1; omega
    have hzero : P 0 = 1 := by
      rw [← hPpred, predictionCoefficient_zero 3 (by decide) d hdpos]
      norm_num
    have hne : i₀ ≠ i₁ := fun h => (by decide : 0 ≠ 1) (congrArg Fin.val h)
    have hsum := Finset.sum_le_sum_of_subset_of_nonneg (f := fun i : Fin m => P (t - retained i - 1))
      (show ({i₀, i₁} : Finset (Fin m)) ⊆ Finset.univ from Finset.subset_univ _)
      (fun _ _ _ => hPnonneg _)
    rw [Finset.sum_insert (by simpa using hne), Finset.sum_singleton, h0, h1, hzero] at hsum
    rw [hz']
    linarith only [hPbound (t-1), hsum]
  have hdefect : ((y : ℚ)+2)*(z' : ℚ) ≤ ((y : ℚ)+2)*((a : ℚ)*b) - 2*(z : ℚ) :=
    plane_section_previous_defect_bound ha hb hy hz hprev hprev₁
  let ys (i : ℕ) := if hi : i < s+2 then t - e ⟨i, hi⟩ else 0
  have hsum (G : ℕ → ℚ) : (∑ i ∈ Finset.range (s+2), G (ys i)) =
      ∑ i, G (t - e i) := planePair_finset_sum_range e t G
  have hV' : B t - (∑ i ∈ Finset.range (s+2), B (ys i)) < (z : ℚ) := by
    have hh : (predictionCoefficient 4 (Fin.append d e) t : ℚ) < (z : ℚ) := by exact_mod_cast hV
    rw [predictionCoefficient_append_eq_sub_of_no_pairs _ _ _ hpair, Int.cast_sub,
      Int.cast_sum, hBpred] at hh
    simp only [shiftedSequence, ite_eq_left (hact _).le, hBpred] at hh
    rwa [hsum]
  have hex := plane_section_excess ha' hb' ht (ys := ys)
    (fun i hi => by simpa only [ys, dite_eq_left hi] using hymax ⟨i, hi⟩) hyρ hty hdefect hV'
  change (a : ℚ)*b + (z' : ℚ) < ∑ i ∈ Finset.range (s+2), P (ys i) at hex
  rw [hsum, ← hPstable ht, ← hPpred] at hex
  simp only [← hPpred] at hex
  have hgoal : (z' : ℚ) < (-predictionCoefficient 3 (Fin.append d e) t : ℤ) := by
    rw [predictionCoefficient_append_eq_sub_of_no_pairs _ _ _ hpair, Int.cast_neg, Int.cast_sub,
      Int.cast_sum]
    simp only [shiftedSequence, ite_eq_left (hact _).le]
    linarith only [hex]
  exact_mod_cast hgoal

/-- Before any pair of moving degrees contributes, the grouped lowered list
has the positive part of its signed coefficient as its prediction. -/
theorem predictedHilbertFunction_planeSplit_lowered_eq_toNat {n p s m t v : ℕ}
    (hp : p < n) (d : Fin p → ℕ) (e : Fin s → ℕ) (hm : m ≤ s)
    (hd : ∀ i, 0 < d i) (ht : 1 ≤ t) (hv : v ≤ t-1)
    (hpairs : ∀ i j, i < j → t+1 < e i+e j) :
    let lowered := Fin.append (Fin.append d (planeRetainedDegrees e hm))
      (fun j => planeTailDegrees e hm j - 1)
    predictedHilbertFunction n lowered v = (predictionCoefficient n lowered v).toNat := by
  let retained := planeRetainedDegrees e hm
  let tail (j : Fin (s-m)) := planeTailDegrees e hm j - 1
  let moving := Fin.append retained tail
  have hpair (i j : Fin (m + (s-m))) (hij : i < j) : v < moving i + moving j :=
    hv.trans_lt (planeRetained_append_lowered_noPair hm ht hpairs i j hij)
  let q := Fin.append d moving
  let σ : Fin ((p + m) + (s-m)) ≃ Fin (p + (m + (s-m))) := finCongr (Nat.add_assoc ..)
  have hsplit : Fin.append (Fin.append d retained) tail = q ∘ σ := Fin.append_assoc d retained tail
  change predictedHilbertFunction n (Fin.append (Fin.append d retained) tail) v = _
  rw [hsplit, predictedHilbertFunction_reindex q σ v]
  have hcoeff : predictionCoefficient n (q ∘ σ) v = predictionCoefficient n q v := by
    rw [predictionCoefficient, predictionSeries_reindex, predictionCoefficient]
  rw [hcoeff]
  exact predictedHilbertFunction_append_partialCI_eq_toNat_of_no_pairs hp d moving hd hpair

/-- In the ordinary plane branch the first lowered count is `V-z`, and the
second is above `V` whenever deformation is necessary. -/
theorem planePair_ordinary_lowered_bounds {s m : ℕ} (d : Fin 2 → ℕ) (e : Fin (s+2) → ℕ)
    (hd : ∀ i, 2 ≤ d i) (hdorder : d 0 ≤ d 1) (hde : d 1 ≤ e 0) (he : Monotone e)
    (t : ℕ) (ht : ciSectionSocle (d 0) (d 1) ≤ t) (hact : ∀ i, e i < t)
    (hmiddle : 2*t+4 ≤ d 0+d 1+e 0+e 1)
    (hm : m < s+2) (hretain : 2 ≤ m)
    (hcross : predictionCoefficient 3 (Fin.append d (planeRetainedDegrees e hm.le)) t ≤
      shiftedSequence (predictionCoefficient 3 d) (e ⟨m, hm⟩) t) :
    let retained := Fin.append d (planeRetainedDegrees e hm.le)
    let lowered := Fin.append retained (fun j => planeTailDegrees e hm.le j - 1)
    let V := predictionCoefficient 4 (Fin.append d e) t
    let z := predictionCoefficient 3 retained t
    predictionCoefficient 4 lowered (t-1) = V-z ∧
      (V < z → V < predictionCoefficient 4 lowered (t-2)) := by
  have ht' : 2 ≤ t := by have := hact 0; have := hd 1; omega
  have hepos (i : Fin (s+2)) : 0 < e i := by
    have := hd 1
    have := he (Fin.zero_le i)
    omega
  have hpair := planePair_ordinary_tail_degree_sum d e hdorder hde he hmiddle
  have h := predictionCoefficient_planeSplit_lowered_two_degrees 3 d e hm.le (t-2) hepos
    (fun i j hij => by have := hpair i j hij; omega)
  dsimp only at h ⊢
  rw [show t-2+1=t-1 by omega, show t-2+2=t by omega] at h
  refine ⟨h.1, fun hVz => ?_⟩
  have hx := planePair_ordinary_volume d e hd hdorder hde he t ht hact hmiddle hm hretain hcross hVz
  change predictionCoefficient 3 (Fin.append d (planeRetainedDegrees e hm.le)) (t-1) < _ at hx
  have h₂ : predictionCoefficient 4 (Fin.append (Fin.append d (planeRetainedDegrees e hm.le))
      (fun j => planeTailDegrees e hm.le j - 1)) (t-2) =
      predictionCoefficient 4 (Fin.append d e) t - predictionCoefficient 3 (Fin.append d e) t -
        predictionCoefficient 3 (Fin.append d (planeRetainedDegrees e hm.le)) (t-1) := h.2
  rw [h₂]
  omega

/-- The ordinary branch has a nonempty lowered tail, retains the first two
moving equations, and meets both signed bounds at the adjacent lowered tests. -/
theorem exists_planePair_ordinary_lowering {s : ℕ} (d : Fin 2 → ℕ) (e : Fin (s+2) → ℕ)
    (hd : ∀ i, 2 ≤ d i) (hdorder : d 0 ≤ d 1) (hde : d 1 ≤ e 0) (he : Monotone e)
    (t : ℕ) (ht : ciSectionSocle (d 0) (d 1) ≤ t) (hact : ∀ i, e i < t)
    (hmiddle : 2*t+4 ≤ d 0+d 1+e 0+e 1)
    (hexcess : predictionCoefficient 3 d t ≤
      ∑ i, shiftedSequence (predictionCoefficient 3 d) (e i) t) :
    ∃ m, ∃ hm : m < s+2, 2 ≤ m ∧
      let retained := Fin.append d (planeRetainedDegrees e hm.le)
      let lowered := Fin.append retained (fun j => planeTailDegrees e hm.le j - 1)
      let V := predictionCoefficient 4 (Fin.append d e) t
      let z := predictionCoefficient 3 retained t
      (∀ v ≤ t, 0 < predictionCoefficient 3 retained v) ∧
      z ≤ shiftedSequence (predictionCoefficient 3 d) (e ⟨m, hm⟩) t ∧
      predictionCoefficient 4 lowered (t-1) = V-z ∧
      (V < z → V < predictionCoefficient 4 lowered (t-2)) := by
  have hdpos (i : Fin 2) : 0 < d i := (show 0 < 2 by decide).trans_le (hd i)
  have hpair := planePair_ordinary_tail_degree_sum d e hdorder hde he hmiddle
  obtain ⟨m, hm, hretain, hz, hnext, hprior⟩ := exists_planePair_retained_segment d e hdpos t
    (fun i => (hact i).le) ht hmiddle (fun i j hij => by have := hpair i j hij; omega) hexcess
  exact ⟨m, hm, hretain, hprior, hnext,
    planePair_ordinary_lowered_bounds d e hd hdorder hde he t ht hact hmiddle hm hretain hnext⟩

end FrobergFour.Mixed

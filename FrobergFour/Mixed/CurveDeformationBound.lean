module

public import FrobergFour.Mixed.CurveIncidenceNumerics
public import FrobergFour.Mixed.PlaneDescentCases
public import FrobergFour.Mixed.CutoffBranches
public import FrobergFour.Mixed.PlaneSplitRank

/-! The plane-curve range of the four-variable degree induction. -/

@[expose] public section

noncomputable section

open scoped BigOperators

namespace FrobergFourMixed

open FrobergFour.Mixed

/-- In the plane curve range, cofactors are below the degree of the curve
equation and sums of two remaining generator degrees exceed the target. -/
theorem curve_tail_degree_bounds {r a t : ℕ} (e : Fin (r + 1) → ℕ)
    (hsort : Monotone e) (hactive : ∀ i, e i < t)
    (hlow : 2 * a - 2 ≤ t) (hup : t < a + e 0 - 2) :
    4 ≤ a ∧ (∀ i, 1 ≤ t - e i ∧ t - e i + 3 ≤ a) ∧
      ∀ i j, t + 4 ≤ e i + e j := by
  have hy (i : Fin (r + 1)) : 1 ≤ t - e i ∧ t - e i + 3 ≤ a := by
    have hi := hsort (Fin.zero_le i)
    have ht := hactive i
    omega
  refine ⟨by have := hy 0; omega, hy, ?_⟩
  intro i j
  have hi := (hy i).2
  have hj := (hy j).2
  have ht₁ := hactive i
  have ht₂ := hactive j
  omega

theorem predictionCoefficient_three_hypersurface (a u : ℕ) :
    (predictionCoefficient 3 (fun _ : Fin 1 => a) u : ℚ) =
      ternarySize u - (if a ≤ u then ternarySize ((u - a : ℕ) : ℚ) else 0) := by
  let S := (PowerSeries.invOneSubPow ℤ 3).val
  have hs (w : ℕ) : (PowerSeries.coeff (R := ℤ) w S : ℚ) = ternarySize w := by
    dsimp [S]
    rw [show 3 = 2 + 1 by decide, PowerSeries.invOneSubPow_val_succ_eq_mk_add_choose ℤ 2,
      PowerSeries.coeff_mk, Int.cast_natCast, Nat.add_comm 2 w]
    exact cast_ternaryNat w
  simp only [predictionCoefficient, predictionSeries, Fin.prod_univ_one]
  change (PowerSeries.coeff (R := ℤ) u ((1 - PowerSeries.X ^ a) * S) : ℚ) = _
  rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_X_pow_mul', Int.cast_sub, hs]
  split_ifs
  · exact congrArg _ (hs _)
  · rw [Int.cast_zero]

theorem curveSection_target_cast {a t : ℕ} (ha : a ≤ t) :
    (predictionCoefficient 3 (fun _ : Fin 1 => a) t : ℚ) =
      curveSize a ((t : ℚ) - 2 * a) := by
  rw [predictionCoefficient_three_hypersurface, ite_eq_left ha, Nat.cast_sub ha,
    curveSize_eq_sub]
  congr 2 <;> ring

theorem curveSection_cofactor {a t d : ℕ} (hdt : d ≤ t) (hda : t - d < a) :
    shiftedSequence (predictionCoefficient 3 (fun _ : Fin 1 => a)) d t =
      (ternaryNat (t - d) : ℤ) := by
  rw [shiftedSequence, ite_eq_left hdt]
  have h : (predictionCoefficient 3 (fun _ : Fin 1 => a) (t - d) : ℚ) =
      (ternaryNat (t - d) : ℚ) := by
    rw [predictionCoefficient_three_hypersurface, ite_eq_right (Nat.not_le.mpr hda),
      sub_zero, cast_ternaryNat]
  exact_mod_cast h

/-- The target signed coefficient after factoring out the fixed equation. -/
theorem curveOriginal_signed_cast {a t r : ℕ} (d : Fin r → ℕ) (ha : a ≤ t)
    (hd : ∀ i, d i ≤ t ∧ t - d i < a)
    (hpairs : ∀ i j : Fin r, i < j → t < d i + d j) :
    (predictionCoefficient 4 (Fin.append (fun _ : Fin 1 => a) d) t : ℚ) =
      a * curvePolynomial a ((t : ℚ) - 2 * a + 1) / 6 -
        ∑ i, quaternaryPredecessorSize (((t - d i : ℕ) : ℚ) + 1) := by
  rw [predictionCoefficient_append_eq_sub_of_no_pairs 4 _ d hpairs, Int.cast_sub, Int.cast_sum,
    predictionCoefficient_four_hypersurface, ite_eq_left ha, Nat.cast_sub ha]
  have hc (i : Fin r) :
      (shiftedSequence (predictionCoefficient 4 (fun _ : Fin 1 => a)) (d i) t : ℚ) =
        quaternaryPredecessorSize (((t - d i : ℕ) : ℚ) + 1) := by
    rw [shiftedSequence, ite_eq_left (hd i).1, predictionCoefficient_four_hypersurface,
      ite_eq_right (Nat.not_le.mpr (hd i).2), sub_zero]
  simp only [hc]
  have h := quaternary_predecessor_sub (a : ℚ) ((t : ℚ) - 2 * a + 1)
  have h₁ : 2 * (a : ℚ) + ((t : ℚ) - 2 * a + 1) = t + 1 := by ring
  have h₂ : (a : ℚ) + ((t : ℚ) - 2 * a + 1) = (t : ℚ) - a + 1 := by ring
  rw [h₁, h₂] at h
  rw [h]

/-- Cofactor degrees, indexed as a natural sequence for the incidence sums. -/
def curveCofactor {r : ℕ} (d : Fin r → ℕ) (t i : ℕ) : ℕ :=
  if hi : i < r then t - d ⟨i, hi⟩ else 0

@[simp]
theorem curveCofactor_fin {r : ℕ} (d : Fin r → ℕ) (t : ℕ) (i : Fin r) :
    curveCofactor d t i.val = t - d i := by simp [curveCofactor, i.isLt]

/-- Equation (6.1) in terms of actual signed Hilbert coefficients. Inserting
the second equation of (4.1) gives the required comparison r₂ ≥ V. -/
theorem curve_preceding_lowered_ge_target {a t r : ℕ} (d : Fin r → ℕ) {z z' : ℤ}
    (ha : 4 ≤ a) (ht : 2 * a - 2 ≤ t)
    (hd : ∀ i, d i < t ∧ t - d i + 3 ≤ a)
    (hpairs : ∀ i j : Fin r, i < j → t < d i + d j)
    (hz : z ≤ (ternaryNat (a - 3) : ℤ))
    (hz' : z' ≤ predictionCoefficient 3 (fun _ : Fin 1 => a) t)
    (hV : predictionCoefficient 4 (Fin.append (fun _ : Fin 1 => a) d) t < z) :
    predictionCoefficient 3 (Fin.append (fun _ : Fin 1 => a) d) t + z' ≤ 0 := by
  let y (i : ℕ) : ℚ := curveCofactor d t i
  have haQ : (4 : ℚ) ≤ a := by exact_mod_cast ha
  have htQ : (-2 : ℚ) ≤ (t : ℚ) - 2 * a := by
    have h : 2 * a ≤ t + 2 := by omega
    have hh : (2 : ℚ) * a ≤ (t : ℚ) + 2 := by exact_mod_cast h
    linarith
  have hadt : a ≤ t := by omega
  have hY (i : ℕ) (hi : i < r) : 0 ≤ y i ∧ y i ≤ (a : ℚ) - 3 := by
    dsimp only [y, curveCofactor]
    rw [dite_eq_left hi]
    have h : (t - d ⟨i, hi⟩ : ℕ) ≤ a - 3 := by have := (hd ⟨i, hi⟩).2; omega
    have hcast : ((a - 3 : ℕ) : ℚ) = (a : ℚ) - 3 := by
      rw [Nat.cast_sub (show 3 ≤ a by omega)]
      norm_num
    rw [← hcast]
    exact ⟨Nat.cast_nonneg _, by exact_mod_cast h⟩
  have hzQ : (z : ℚ) ≤ ternarySize ((a : ℚ) - 3) := by
    have h : (z : ℚ) ≤ (ternaryNat (a - 3) : ℚ) := by exact_mod_cast hz
    rwa [cast_ternaryNat, Nat.cast_sub (show 3 ≤ a by omega)] at h
  have hzQ' : (z' : ℚ) ≤ curveSize a ((t : ℚ) - 2 * a) := by
    have h : (z' : ℚ) ≤ (predictionCoefficient 3 (fun _ : Fin 1 => a) t : ℚ) := by
      exact_mod_cast hz'
    rwa [curveSection_target_cast hadt] at h
  have hsum4 : (∑ i ∈ Finset.range r, quaternaryPredecessorSize (y i + 1)) =
      ∑ i : Fin r, quaternaryPredecessorSize (((t - d i : ℕ) : ℚ) + 1) := by
    rw [← Fin.sum_univ_eq_sum_range]
    simp only [y, curveCofactor_fin]
  have hVQ : (predictionCoefficient 4 (Fin.append (fun _ : Fin 1 => a) d) t : ℚ) < z := by
    exact_mod_cast hV
  rw [curveOriginal_signed_cast d hadt (fun i => ⟨(hd i).1.le, by have := (hd i).2; omega⟩)
    hpairs, ← hsum4] at hVQ
  have hb := curve_plane_excess haQ htQ hY hzQ hzQ' hVQ
  have hsum3 : (∑ i ∈ Finset.range r, ternarySize (y i)) =
      ∑ i : Fin r, ternarySize ((t - d i : ℕ) : ℚ) := by
    rw [← Fin.sum_univ_eq_sum_range]
    simp only [y, curveCofactor_fin]
  rw [hsum3, ← curveSection_target_cast hadt] at hb
  have hcast : (predictionCoefficient 3 (Fin.append (fun _ : Fin 1 => a) d) t : ℚ) + z' ≤ 0 := by
    rw [predictionCoefficient_append_eq_sub_of_no_pairs 3 _ d hpairs, Int.cast_sub, Int.cast_sum]
    have hi (i : Fin r) :
        (shiftedSequence (predictionCoefficient 3 (fun _ : Fin 1 => a)) (d i) t : ℚ) =
          ternarySize ((t - d i : ℕ) : ℚ) := by
      rw [curveSection_cofactor (hd i).1.le (by have := (hd i).2; omega),
        Int.cast_natCast, cast_ternaryNat]
    simp only [hi]
    linarith only [hb]
  exact_mod_cast hcast


/-- The numerical data for the curve incidence calculation and both degrees of
the lowered quotient. The size and weights refer to the actual ternary
hypersurface Hilbert coefficients. -/
structure CurveDegreeData {r m : ℕ} (d : Fin r → ℕ) (hm : m < r) (a t : ℕ) : Prop where
  decreasing : ∀ ⦃i s⦄, i ≤ s → s < r → curveCofactor d t s ≤ curveCofactor d t i
  positive : ∀ i < r, 1 ≤ curveCofactor d t i
  small : ∀ i < r, curveCofactor d t i + 3 ≤ a
  retainedCount : 3 ≤ m
  baseSize : curveSize a ((t : ℚ) - 2 * a) =
    (predictionCoefficient 3 (fun _ : Fin 1 => a) t).toNat
  targetSize :
    (predictionCoefficient 3 (Fin.append (fun _ : Fin 1 => a) (planeRetainedDegrees d hm.le)) t).toNat =
      (predictionCoefficient 3 (fun _ : Fin 1 => a) t).toNat -
        ∑ i ∈ Finset.range m, ternaryNat (curveCofactor d t i)
  crossing : (predictionCoefficient 3 (fun _ : Fin 1 => a) t).toNat ≤
    ∑ i ∈ Finset.range (m + 1), ternaryNat (curveCofactor d t i)
  preceding : (∑ i ∈ Finset.range r, quaternaryPredecessorSize (curveCofactor d t i)) <
    a * curvePolynomial a ((t : ℚ) - 2 * a) / 6
  secondComparison :
    predictionCoefficient 4 (Fin.append (fun _ : Fin 1 => a) d) t ≤
      predictionCoefficient 4 (Fin.append (fun _ : Fin 1 => a) d) t -
      predictionCoefficient 3 (Fin.append (fun _ : Fin 1 => a) d) t -
      predictionCoefficient 3 (Fin.append (fun _ : Fin 1 => a) (planeRetainedDegrees d hm.le)) (t - 1)

private theorem curveBase_degrees {a t : ℕ} (ha : 4 ≤ a) (ht : 2 * a - 2 ≤ t) :
    (-2 : ℚ) ≤ (t : ℚ) - 2 * a ∧
      3 * (ternaryNat (a - 3) : ℤ) < predictionCoefficient 3 (fun _ : Fin 1 => a) t := by
  have htQ : (2 : ℚ) * a ≤ (t : ℚ) + 2 := by
    exact_mod_cast (show 2 * a ≤ t + 2 by omega)
  refine ⟨by linarith, ?_⟩
  have haQ : (4 : ℚ) ≤ a := by exact_mod_cast ha
  have hlow : (a : ℚ) * (3 * a - 1) / 2 ≤ curveSize a ((t : ℚ) - 2 * a) := by
    unfold curveSize
    nlinarith [mul_nonneg (show (0 : ℚ) ≤ a by positivity)
      (show 0 ≤ (t : ℚ) + 2 - 2 * a by linarith)]
  have hcast : (3 : ℚ) * (ternaryNat (a - 3) : ℚ) <
      (predictionCoefficient 3 (fun _ : Fin 1 => a) t : ℚ) := by
    rw [curveSection_target_cast (show a ≤ t by omega), cast_ternaryNat,
      Nat.cast_sub (show 3 ≤ a by omega)]
    norm_num
    unfold ternarySize
    nlinarith only [haQ, hlow]
  exact_mod_cast hcast

private theorem ternaryNat_mono {i j : ℕ} (h : i ≤ j) : ternaryNat i ≤ ternaryNat j := by
  unfold ternaryNat
  exact Nat.choose_le_choose 2 (Nat.add_le_add_right h 2)

private theorem curveRetained_coefficient {a t r m : ℕ} (d : Fin r → ℕ) (hm : m < r)
    (hd : ∀ i, d i < t ∧ t - d i + 3 ≤ a)
    (hpairs : ∀ i j : Fin r, i < j → t < d i + d j) :
    predictionCoefficient 3 (Fin.append (fun _ : Fin 1 => a) (planeRetainedDegrees d hm.le)) t =
      predictionCoefficient 3 (fun _ : Fin 1 => a) t -
        (∑ i ∈ Finset.range m, ternaryNat (curveCofactor d t i) : ℕ) := by
  rw [predictionCoefficient_append_eq_sub_of_no_pairs 3 _
    (planeRetainedDegrees d hm.le) (fun i j hij => hpairs _ _ hij)]
  congr 1
  rw [Nat.cast_sum, ← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro i _
  have hi := hd (i.castLE hm.le)
  change shiftedSequence _ (d (i.castLE hm.le)) t = _
  rw [curveSection_cofactor hi.1.le (by omega)]
  simp only [← curveCofactor_fin d t (i.castLE hm.le), Fin.val_castLE]

/-- A negative specialization defect in the curve range supplies every
numerical condition of the rank-stratum calculation. -/
theorem curveDegreeData_of_negativeDefect {a t r m : ℕ} (d : Fin r → ℕ) (hm : m < r)
    (ha : 4 ≤ a) (ht : 2 * a - 2 ≤ t) (hsort : Monotone d)
    (hd : ∀ i, d i < t ∧ t - d i + 3 ≤ a)
    (hpairs : ∀ i j : Fin r, i < j → t < d i + d j)
    (hbefore : 0 < predictionCoefficient 4 (Fin.append (fun _ : Fin 1 => a) d) (t - 1))
    (hdefect : NegativePlaneDefect (fun _ : Fin 1 => a) d hm t) :
    CurveDegreeData d hm a t := by
  let base : Fin 1 → ℕ := fun _ => a
  let retain := planeRetainedDegrees d hm.le
  let b := predictionCoefficient 3 base t
  let z := predictionCoefficient 3 (Fin.append base retain) t
  let z' := predictionCoefficient 3 (Fin.append base retain) (t - 1)
  let y := curveCofactor d t
  obtain ⟨hz, hnext, _, hV⟩ := hdefect
  change 0 < z at hz
  change z ≤ shiftedSequence (predictionCoefficient 3 base) (d ⟨m, hm⟩) t at hnext
  have hd_m := hd ⟨m, hm⟩
  rw [curveSection_cofactor hd_m.1.le (by have := hd_m.2; omega),
    ← curveCofactor_fin d t (⟨m, hm⟩ : Fin r)] at hnext
  change z ≤ (ternaryNat (y m) : ℤ) at hnext
  have hy_max (i : ℕ) (hi : i < r) : y i + 3 ≤ a := by
    simpa only [y, curveCofactor, dite_eq_left hi] using (hd ⟨i, hi⟩).2
  have hweight (i : ℕ) (hi : i < r) : ternaryNat (y i) ≤ ternaryNat (a - 3) :=
    ternaryNat_mono (by have := hy_max i hi; omega)
  have hprefix : z = b - (∑ i ∈ Finset.range m, ternaryNat (y i) : ℕ) :=
    curveRetained_coefficient d hm hd hpairs
  have hcross : b ≤ (∑ i ∈ Finset.range (m + 1), ternaryNat (y i) : ℕ) := by
    rw [Finset.sum_range_succ, Nat.cast_add]
    omega
  have hbase := (curveBase_degrees ha ht).2
  change 3 * (ternaryNat (a - 3) : ℤ) < b at hbase
  have hm3 : 3 ≤ m := by
    by_contra! hsmall
    have hsum : (∑ i ∈ Finset.range (m + 1), ternaryNat (y i)) ≤
        (m + 1) * ternaryNat (a - 3) := by
      calc
        _ ≤ ∑ _i ∈ Finset.range (m + 1), ternaryNat (a - 3) := by
          apply Finset.sum_le_sum
          intro i hi
          exact hweight i (by have := Finset.mem_range.mp hi; omega)
        _ = _ := by simp
    have hsum' := hsum.trans (Nat.mul_le_mul_right _ (show m + 1 ≤ 3 by omega))
    have hsum'' : (↑(∑ i ∈ Finset.range (m + 1), ternaryNat (y i)) : ℤ) ≤
        3 * (ternaryNat (a - 3) : ℤ) := by exact_mod_cast hsum'
    omega
  have hb : 0 ≤ b := by
    have : (0 : ℤ) ≤ ternaryNat (a - 3) := Nat.cast_nonneg _
    omega
  have hbcast : ((b.toNat : ℕ) : ℤ) = b := Int.toNat_of_nonneg hb
  have hz' : z' ≤ b := by
    have hsection := predictionCoefficient_plane_section 2 base (t - 1)
    rw [Nat.sub_add_cancel (show 1 ≤ t by omega)] at hsection
    change predictionCoefficient 2 base t = b - predictionCoefficient 3 base (t - 1) at hsection
    have hp : 0 < predictionCoefficient 2 base t :=
      predictionCoefficient_pos_of_lt (by decide) base (fun _ => by dsimp [base]; omega) t
    have hstep : predictionCoefficient 3 base (t - 1) ≤ b := by omega
    unfold z'
    rw [predictionCoefficient_append_eq_sub_of_no_pairs 3 base retain
      (fun i j hij => (Nat.sub_le _ _).trans_lt (hpairs _ _ hij))]
    suffices 0 ≤ ∑ i, shiftedSequence (predictionCoefficient 3 base) (retain i) (t - 1) by omega
    apply Finset.sum_nonneg
    intro i _
    unfold shiftedSequence
    split
    · exact (predictionCoefficient_pos_of_lt (by decide) base
        (fun _ => by dsimp [base]; omega) _).le
    · exact le_rfl
  refine ⟨?_, ?_, hy_max, hm3, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j hij hj
    change y j ≤ y i
    unfold y curveCofactor
    rw [dite_eq_left hj, dite_eq_left (hij.trans_lt hj)]
    exact Nat.sub_le_sub_left (hsort hij) _
  · intro i hi
    simpa only [y, curveCofactor, dite_eq_left hi] using
      (show 1 ≤ t - d ⟨i, hi⟩ by have := (hd ⟨i, hi⟩).1; omega)
  · change _ = (b.toNat : ℚ)
    rw [← curveSection_target_cast (show a ≤ t by omega)]
    exact_mod_cast hbcast.symm
  · let w := ∑ i ∈ Finset.range m, ternaryNat (y i)
    change z.toNat = b.toNat - w
    change z = b - (w : ℤ) at hprefix
    have hwZ : (w : ℤ) ≤ (b.toNat : ℤ) := by rw [hbcast]; omega
    have hw : w ≤ b.toNat := by exact_mod_cast hwZ
    apply Int.ofNat.inj
    change (z.toNat : ℤ) = ((b.toNat - w : ℕ) : ℤ)
    rwa [Int.toNat_of_nonneg hz.le, Nat.cast_sub hw, hbcast]
  · change b.toNat ≤ _
    exact Int.toNat_le.mpr hcross
  · rw [← Fin.sum_univ_eq_sum_range]
    simpa only [curveCofactor_fin] using
      curve_preceding_expression_bound d (show a < t by omega)
        (fun i => ⟨(hd i).1, by have := (hd i).2; omega⟩)
        (fun i j hij => (Nat.sub_le _ _).trans_lt (hpairs i j hij)) hbefore
  · have hbnd := curve_preceding_lowered_ge_target d ha ht hd hpairs
        (hnext.trans (by exact_mod_cast hweight m hm)) hz' hV
    change _ ≤ _ - _ - z'
    omega


/-- Transfer the numerical curve calculation to the actual sorted degree list
at either of the two cutoff tests. -/
theorem curveDegreeData_at_cutoff {s t m : ℕ} (D : Fin (4 + (s + 2)) → ℕ)
    (h : NonlinearDegreeTest D t) (hcurve : t < degreeAt D 0 + degreeAt D 1 - 2)
    (hm : m < (4 + (s + 2)) - 1)
    (hdef : NegativePlaneDefect (planeRetainedDegrees D (by omega : 1 ≤ 4 + (s + 2)))
      (planeTailDegrees D (by omega : 1 ≤ 4 + (s + 2))) hm t) :
    CurveDegreeData (planeTailDegrees D (by omega : 1 ≤ 4 + (s + 2))) hm (D 0) t := by
  have hlen : 1 ≤ 4 + (s + 2) := by omega
  let _ : NeZero (4 + (s + 2) - 1) := ⟨by omega⟩
  let e := planeTailDegrees D hlen
  let σ := finCongr (Nat.add_sub_of_le hlen)
  let a := D 0
  have hfixed : planeRetainedDegrees D hlen = (fun _ : Fin 1 => a) := by
    funext i
    fin_cases i
    rfl
  have hupper : t < a + e 0 - 2 := by
    have ha : degreeAt D 0 = a := (degreeAt_fin D (0 : Fin (4 + (s + 2)))).symm
    have hd : degreeAt D 1 = e 0 := (tailDegree_eq_degreeAt D hlen 0).symm
    simpa only [ha, hd] using hcurve
  have hsort : Monotone e := planeTail_mono hlen h.sorted
  have hactive (i) : e i < t := h.active (planeTailIndex hlen i)
  have ha : 4 ≤ a := by
    have h0 := hactive 0
    omega
  have hy (i) : e i < t ∧ t - e i + 3 ≤ a := by
    have hmin := hsort (Fin.zero_le i)
    have hi := hactive i
    exact ⟨hi, by omega⟩
  have hbefore : 0 < predictionCoefficient 4 (Fin.append (fun _ : Fin 1 => a) e) (t - 1) := by
    have hsplit : Fin.append (planeRetainedDegrees D hlen) e = D ∘ σ :=
      append_planeRetained_tail D hlen
    rw [← hfixed, hsplit, predictionCoefficient, predictionSeries_reindex]
    apply predictionCoefficient_pos_of_lt_firstNonpositive (by omega : 4 ≤ 4 + (s + 2)) D
    rcases h.cutoff with hcut | hcut
    · have ht := h.active 0
      omega
    · have ht := h.active 0
      omega
  rw [hfixed] at hdef
  exact curveDegreeData_of_negativeDefect e hm ha h.afterEarly hsort hy
    (fun i j hij => lt_of_lt_of_le (by omega : t < t + 2)
      (cutoff_curve_tail_pairs h.sorted hcurve i j hij)) hbefore hdef

/-- At the curve cutoff the signed comparison for the preceding lowered degree
is a consequence of the numerical data. Thus a rank witness in the actual
universal plane section supplies the required bound. -/
theorem NonlinearDegreeTest.curve_of_planeRank {s t : ℕ} {D : Fin (4 + (s + 2)) → ℕ}
    (h : NonlinearDegreeTest D t) (hcurve : t < degreeAt D 0 + degreeAt D 1 - 2)
    (hrank : let hp : 1 ≤ 4 + (s + 2) := by omega
      let e := planeTailDegrees D hp
      let d := planeRetainedDegrees D hp
      ∀ m (hm : m < (4 + (s + 2)) - 1), NegativePlaneDefect d e hm t →
        CurveDegreeData e hm (D 0) t →
        PlaneRankAt d e hm.le (by have := h.active 0; have := h.minimum 0; omega)
          (fun i => h.active (planeTailIndex hp i))) :
    PlaneDefectBound D (by omega : 1 ≤ 4 + (s + 2)) t := by
  intro m hm hdef
  have hp : 1 ≤ 4 + (s + 2) := by omega
  let d := planeRetainedDegrees D hp
  let e := planeTailDegrees D hp
  let σ := finCongr (Nat.add_sub_of_le hp)
  have hsplit : Fin.append d e = D ∘ σ := append_planeRetained_tail D hp
  have hsum : (∑ i, Fin.append d e i) = ∑ i, D i := by
    rw [hsplit]
    exact Equiv.sum_comp σ D
  have hd (i : Fin 1) : 0 < d i := by
    have hi := h.minimum (i.castLE hp)
    change 0 < D (i.castLE hp)
    omega
  have he (j) : 2 ≤ e j := h.minimum (planeTailIndex hp j)
  have hact (j) : e j < t := h.active (planeTailIndex hp j)
  have ht : 2 ≤ t := by have := h.minimum 0; have := h.active 0; omega
  have hpairs (i j : Fin (4 + (s + 2) - 1)) (hij : i < j) : t + 2 ≤ e i + e j :=
    cutoff_curve_tail_pairs h.sorted hcurve i j hij
  have hfixed : d = (fun _ : Fin 1 => D 0) := by
    funext i
    fin_cases i
    rfl
  have hprior (v : ℕ) (hv : v < t) : 0 < predictionCoefficient 4 (Fin.append d e) v := by
    rw [hsplit, predictionCoefficient, predictionSeries_reindex]
    apply predictionCoefficient_pos_of_lt_firstNonpositive (by omega : 4 ≤ 4 + (s + 2)) D
    rcases h.cutoff with hcut | hcut <;> omega
  have hdata := curveDegreeData_at_cutoff D h hcurve hm hdef
  have hprev := hdata.secondComparison
  rw [← hfixed] at hprev
  have hcoeff := (predictionCoefficient_planeSplit_lowered_at 3 d e hm.le t ht
    (fun i => (by decide : 0 < 2).trans_le (he i))
    (fun i j hij => by have := hpairs i j hij; omega)).2
  have hr₂ : predictionCoefficient 4 (Fin.append d e) t ≤
      predictionCoefficient 4 (PlaneInductionTuple.degrees d (planeRetainedDegrees e hm.le)
        (loweredMoving e hm.le)) (t - 2) := hprev.trans_eq hcoeff.symm
  have hbound := planeDefect_upper_of_split_rank d e (by decide) hm ht hd he hact hpairs hprior
    (fun k g hg hlt => h.induction k g hg (hlt.trans_eq hsum)) hdef hr₂ (hrank m hm hdef hdata)
  rwa [hsplit, genericHilbertFunction_reindex, predictedHilbertFunction_reindex] at hbound

end FrobergFourMixed

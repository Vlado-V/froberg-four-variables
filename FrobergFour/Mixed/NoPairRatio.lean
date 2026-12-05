module

public import FrobergFour.Mixed.LogConcavity
public import FrobergFour.Mixed.MonomialCIDuality
public import FrobergFour.Mixed.MonomialCIHilbert
public import FrobergFour.Mixed.TwoDegreeReduction
public import Mathlib.Algebra.BigOperators.Fin

/-! Sign propagation of the full prediction before any pair of tail
degrees can contribute to a coefficient. -/

@[expose] public section

noncomputable section

namespace FrobergFourMixed

open scoped BigOperators

/-- A single generator weight contributes a shifted coefficient when it is
small enough to occur in the tested degree. -/
def shiftedSequence (a : ℕ → ℤ) (e v : ℕ) : ℤ :=
  if e ≤ v then a (v - e) else 0

private theorem shiftedSequence_cross_mul {N : ℕ} {B : PowerSeries ℤ}
    (hminor : NonnegativeTwoMinors (seriesMatrix N B)) {u v e : ℕ}
    (huv : u ≤ v) (hv : v < N) (hbase : ∀ w ≤ v, 0 ≤ PowerSeries.coeff w B) :
    shiftedSequence (fun w => PowerSeries.coeff w B) e u * PowerSeries.coeff v B ≤
      PowerSeries.coeff u B * shiftedSequence (fun w => PowerSeries.coeff w B) e v := by
  unfold shiftedSequence
  by_cases he : e ≤ u
  · rw [ite_eq_left he, ite_eq_left (he.trans huv)]
    exact shifted_coefficient_cross_mul hminor huv hv he
  · rw [ite_eq_right he, zero_mul]
    by_cases hev : e ≤ v
    · rw [ite_eq_left hev]
      exact mul_nonneg (hbase u huv) (hbase (v - e) (Nat.sub_le _ _))
    · rw [ite_eq_right hev, mul_zero]

/-- A nonpositive coefficient propagates through the range with no tail
pair contributions, as long as the prefix coefficients stay positive. -/
theorem coefficient_nonpos_mono_of_no_pairs {ι : Type*} [Fintype ι] [LinearOrder ι]
    (d : ι → ℕ) (B : PowerSeries ℤ) {N u v : ℕ}
    (hminor : NonnegativeTwoMinors (seriesMatrix N B))
    (huv : u ≤ v) (hv : v < N) (hbase : ∀ w ≤ v, 0 < PowerSeries.coeff w B)
    (hpairs : ∀ i j : ι, i < j → v < d i + d j)
    (hs : PowerSeries.coeff u ((∏ i, (1 - PowerSeries.X ^ d i)) * B) ≤ 0) :
    PowerSeries.coeff v ((∏ i, (1 - PowerSeries.X ^ d i)) * B) ≤ 0 := by
  rw [coefficient_mul_degree_factors_of_no_pairs d B u
    (fun i j hij => lt_of_le_of_lt huv (hpairs i j hij))] at hs
  rw [coefficient_mul_degree_factors_of_no_pairs d B v hpairs]
  let b : ℕ → ℤ := fun w => PowerSeries.coeff w B
  let S (w : ℕ) := ∑ i, shiftedSequence b (d i) w
  change b u - S u ≤ 0 at hs
  change b v - S v ≤ 0
  have hsum : S u * b v ≤ b u * S v := by
    dsimp only [S]
    rw [Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ =>
      shiftedSequence_cross_mul hminor huv hv (fun w hw => (hbase w hw).le)
  have hcross : b u * b v ≤ b u * S v :=
    (mul_le_mul_of_nonneg_right (sub_nonpos.mp hs) (hbase v le_rfl).le).trans hsum
  exact sub_nonpos.mpr (le_of_mul_le_mul_left hcross (hbase u huv))

/-- Truncation only changes a later positive coefficient when a
nonpositive coefficient has appeared earlier. -/
theorem positiveTruncation_eq_toNat_of_nonpos_mono {a : ℕ → ℤ} {v : ℕ}
    (h : ∀ u ≤ v, a u ≤ 0 → a v ≤ 0) :
    positiveTruncation a v = (a v).toNat := by
  classical
  unfold positiveTruncation
  by_cases hpos : ∀ u ∈ Finset.range (v + 1), 0 < a u
  · rw [ite_eq_left hpos]
  · rw [ite_eq_right hpos]
    symm
    apply Int.toNat_of_nonpos
    push Not at hpos
    obtain ⟨u, hu, hu'⟩ := hpos
    exact h u (Nat.lt_succ_iff.mp (Finset.mem_range.mp hu)) hu'

/-- With no pair terms, the full series truncation at the tested degree is
the positive part of its signed coefficient. -/
theorem positiveTruncation_coeff_mul_degree_factors_eq_toNat_of_no_pairs
    {ι : Type*} [Fintype ι] [LinearOrder ι] (d : ι → ℕ) (B : PowerSeries ℤ) {v : ℕ}
    (hminor : NonnegativeTwoMinors (seriesMatrix (v + 1) B))
    (hbase : ∀ w ≤ v, 0 < PowerSeries.coeff w B)
    (hpairs : ∀ i j : ι, i < j → v < d i + d j) :
    positiveTruncation (fun w => PowerSeries.coeff w ((∏ i, (1 - PowerSeries.X ^ d i)) * B)) v =
      (PowerSeries.coeff v ((∏ i, (1 - PowerSeries.X ^ d i)) * B)).toNat := by
  apply positiveTruncation_eq_toNat_of_nonpos_mono
  intro u huv hs
  exact coefficient_nonpos_mono_of_no_pairs d B hminor huv (Nat.lt_succ_self v) hbase hpairs hs

theorem predictionSeries_finAppend (n : ℕ) {p q : ℕ} (d : Fin p → ℕ) (e : Fin q → ℕ) :
    predictionSeries n (Fin.append d e) =
      (∏ i, (1 - PowerSeries.X ^ e i)) * predictionSeries n d := by
  simp only [predictionSeries, Fin.prod_univ_add, Fin.append_left, Fin.append_right]
  ac_rfl

theorem predictionCoefficient_append_eq_sub_of_no_pairs (n : ℕ) {p q : ℕ}
    (d : Fin p → ℕ) (e : Fin q → ℕ) {t : ℕ}
    (hpairs : ∀ i j : Fin q, i < j → t < e i + e j) :
    predictionCoefficient n (Fin.append d e) t = predictionCoefficient n d t -
      ∑ i, shiftedSequence (predictionCoefficient n d) (e i) t := by
  unfold predictionCoefficient
  rw [predictionSeries_finAppend, coefficient_mul_degree_factors_of_no_pairs e _ t hpairs]
  rfl

/-- The positive truncation for a concatenated prediction in the range
where all tail pair degrees exceed the target. -/
theorem predictedHilbertFunction_append_eq_toNat_of_no_pairs (n : ℕ) {p q : ℕ}
    (d : Fin p → ℕ) (e : Fin q → ℕ) {t : ℕ}
    (hminor : NonnegativeTwoMinors (seriesMatrix (t + 1) (predictionSeries n d)))
    (hbase : ∀ w ≤ t, 0 < predictionCoefficient n d w)
    (hpairs : ∀ i j : Fin q, i < j → t < e i + e j) :
    predictedHilbertFunction n (Fin.append d e) t =
      (predictionCoefficient n (Fin.append d e) t).toNat := by
  unfold predictedHilbertFunction predictionCoefficient
  simp only [predictionSeries_finAppend]
  exact positiveTruncation_coeff_mul_degree_factors_eq_toNat_of_no_pairs e _ hminor hbase hpairs

/-- The top monomial of a monomial complete intersection has positive
dimension, and the degree pieces below it have positive dimension. -/
theorem predictionCoefficient_pos_of_le_ciTop {n : ℕ} (hn : 0 < n)
    (d : Fin n → ℕ) (hd : ∀ i, 0 < d i) {t : ℕ} (ht : t ≤ MonomialCI.topDegree d) :
    0 < predictionCoefficient n d t := by
  classical
  let e : Fin n ↪ Fin n := Function.Embedding.refl _
  let a := MonomialCI.topExponent d
  have ha : a.degree = MonomialCI.topDegree d := by
    simp [a, MonomialCI.topDegree, Finsupp.degree_eq_sum]
  have hb : Nonempty (MonomialCI.BoundedExponents e d Finset.univ (MonomialCI.topDegree d)) := by
    refine ⟨⟨⟨a, ha⟩, fun i _ => ?_⟩⟩
    change MonomialCI.topExponent d i < d i
    rw [MonomialCI.topExponent_apply]
    exact Nat.sub_lt (hd i) Nat.one_pos
  have hp : 0 < MonomialCI.boundedCount e d Finset.univ (MonomialCI.topDegree d) :=
    Fintype.card_pos_iff.mpr hb
  have htop : 0 < predictedHilbertFunction n d (MonomialCI.topDegree d) := by
    rw [← MonomialCI.coordinatePower_hilbertFunction ℚ hn e d,
      MonomialCI.degreeIdeal_coordinatePowerTuple, MonomialCI.hilbertFunction_partialIdeal_eq_count]
    exact hp
  unfold predictedHilbertFunction positiveTruncation at htop
  split at htop
  · rename_i hpositive
    exact hpositive t (Finset.mem_range.mpr (Nat.lt_succ_of_le ht))
  · omega

/-- A free coordinate supplies a surviving monomial in every degree of
a monomial complete intersection with fewer equations than variables. -/
theorem predictionCoefficient_pos_of_lt {n p : ℕ} (hp : p < n)
    (d : Fin p → ℕ) (hd : ∀ i, 0 < d i) (t : ℕ) :
    0 < predictionCoefficient n d t := by
  classical
  let e : Fin p ↪ Fin n := ⟨Fin.castLE hp.le, Fin.castLE_injective hp.le⟩
  let j : Fin n := ⟨p, hp⟩
  let a : Fin n →₀ ℕ := Finsupp.single j t
  have hb : Nonempty (MonomialCI.BoundedExponents e d Finset.univ t) := by
    refine ⟨⟨⟨a, Finsupp.degree_single _ _⟩, fun i _ => ?_⟩⟩
    change Finsupp.single j t (e i) < d i
    have hne : j ≠ e i := fun h => Nat.ne_of_gt i.isLt (congrArg Fin.val h)
    rw [Finsupp.single_eq_of_ne' hne]
    exact hd i
  rw [show predictionCoefficient n d t = (MonomialCI.boundedCount e d Finset.univ t : ℤ)
    from MonomialCI.coeff_partialPrediction (by omega) e d Finset.univ t]
  exact_mod_cast (Fintype.card_pos_iff.mpr hb)

/-- Complementary monomials give equal signed coefficients in complementary
degrees of a complete intersection. -/
theorem predictionCoefficient_ci_complement {n : ℕ} (hn : 0 < n)
    (d : Fin n → ℕ) {t : ℕ} (ht : t ≤ MonomialCI.topDegree d) :
    predictionCoefficient n d t =
      predictionCoefficient n d (MonomialCI.topDegree d - t) := by
  rw [← MonomialCI.hilbertFunction_eq_predictionCoefficient ℚ hn d t,
    ← MonomialCI.hilbertFunction_eq_predictionCoefficient ℚ hn d (MonomialCI.topDegree d - t)]
  exact congrArg (fun k : ℕ => (k : ℤ)) (MonomialCI.finrank_degreePiece_complement ℚ d t ht)

theorem predictedHilbertFunction_append_ci_eq_toNat_of_no_pairs {n q : ℕ} (hn : 0 < n)
    (d : Fin n → ℕ) (e : Fin q → ℕ) (hd : ∀ i, 0 < d i) {t : ℕ}
    (ht : t ≤ MonomialCI.topDegree d) (hpairs : ∀ i j : Fin q, i < j → t < e i + e j) :
    predictedHilbertFunction n (Fin.append d e) t =
      (predictionCoefficient n (Fin.append d e) t).toNat :=
  predictedHilbertFunction_append_eq_toNat_of_no_pairs n d e
    (nonnegativeTwoMinors_predictionSeries le_rfl d (t + 1))
    (fun _ hw => predictionCoefficient_pos_of_le_ciTop hn d hd (hw.trans ht)) hpairs

theorem predictedHilbertFunction_append_partialCI_eq_toNat_of_no_pairs {n p q : ℕ}
    (hp : p < n) (d : Fin p → ℕ) (e : Fin q → ℕ) (hd : ∀ i, 0 < d i) {t : ℕ}
    (hpairs : ∀ i j : Fin q, i < j → t < e i + e j) :
    predictedHilbertFunction n (Fin.append d e) t =
      (predictionCoefficient n (Fin.append d e) t).toNat :=
  predictedHilbertFunction_append_eq_toNat_of_no_pairs n d e
    (nonnegativeTwoMinors_predictionSeries hp.le d (t + 1))
    (fun w _ => predictionCoefficient_pos_of_lt hp d hd w) hpairs

/-- If the summed shifts fit in the prefix dimension at the target, they
fit in every earlier degree. -/
theorem sum_shiftedSequence_le_of_le {n p q t v : ℕ} (hp : p < n)
    (d : Fin p → ℕ) (e : Fin q → ℕ) (hd : ∀ i, 0 < d i) (hvt : v ≤ t)
    (ht : (∑ i, shiftedSequence (predictionCoefficient n d) (e i) t) ≤
      predictionCoefficient n d t) :
    (∑ i, shiftedSequence (predictionCoefficient n d) (e i) v) ≤
      predictionCoefficient n d v := by
  let b := predictionCoefficient n d
  let S (w : ℕ) := ∑ i, shiftedSequence b (e i) w
  have hb (w : ℕ) : 0 < b w := predictionCoefficient_pos_of_lt hp d hd w
  have hsum : S v * b t ≤ b v * S t := by
    dsimp only [S]
    rw [Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => shiftedSequence_cross_mul
      (B := predictionSeries n d) (nonnegativeTwoMinors_predictionSeries hp.le d (t + 1))
      hvt (Nat.lt_succ_self _) (fun w _ => (hb w).le)
  exact le_of_mul_le_mul_right
    (hsum.trans (mul_le_mul_of_nonneg_left ht (hb v).le)) (hb t)

/-- Multiplication by one linear variable turns first differences into
the prediction in one fewer variable. -/
theorem predictionCoefficient_succ_var_succ (n : ℕ) {r : ℕ} (d : Fin r → ℕ) (v : ℕ) :
    predictionCoefficient (n + 1) d (v + 1) =
      predictionCoefficient (n + 1) d v + predictionCoefficient n d (v + 1) := by
  have hseries : (1 - PowerSeries.X) * predictionSeries (n + 1) d = predictionSeries n d := by
    unfold predictionSeries
    rw [← mul_assoc, mul_comm (1 - PowerSeries.X), mul_assoc]
    have hcancel :=
      PowerSeries.one_sub_pow_mul_invOneSubPow_val_add_eq_invOneSubPow_val ℤ n 1
    simpa only [pow_one] using congrArg (fun p : PowerSeries ℤ =>
      (∏ i, (1 - PowerSeries.X ^ d i)) * p) hcancel
  have h := congrArg (PowerSeries.coeff (R := ℤ) (v + 1)) hseries
  rw [sub_mul, one_mul, map_sub, ← pow_one (PowerSeries.X : PowerSeries ℤ),
    PowerSeries.coeff_X_pow_mul'] at h
  simp only [Nat.le_add_left, Nat.add_sub_cancel_right, ite_true] at h
  unfold predictionCoefficient
  omega

/-- After increasing every tail degree by the same shift, the signed
coefficient changes only by the change in the base target coefficient. -/
theorem predictionCoefficient_append_shift_eq_of_no_pairs (n : ℕ) {p q : ℕ}
    (d : Fin p → ℕ) (e : Fin q → ℕ) {v h : ℕ}
    (hpairs₁ : ∀ i j : Fin q, i < j → v < e i + e j)
    (hpairs₂ : ∀ i j : Fin q, i < j → v + h < (e i + h) + (e j + h))
    (hbase : predictionCoefficient n d (v + h) = predictionCoefficient n d v) :
    predictionCoefficient n (Fin.append d (fun i => e i + h)) (v + h) =
      predictionCoefficient n (Fin.append d e) v := by
  rw [predictionCoefficient_append_eq_sub_of_no_pairs _ _ _ hpairs₂,
    predictionCoefficient_append_eq_sub_of_no_pairs _ _ _ hpairs₁, hbase]
  simp only [shiftedSequence, Nat.add_le_add_iff_right, Nat.add_sub_add_right]

end FrobergFourMixed

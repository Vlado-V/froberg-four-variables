module

public import FrobergFour.Mixed.CurveNumerics
public import FrobergFour.Mixed.NoPairRatio
public import Mathlib.Data.Nat.Choose.Cast

/-! Conversion of the plane-curve incidence counts to and from the
rational inequalities of Lemma 6.2. -/

@[expose] public section

namespace FrobergFour.Mixed

open scoped BigOperators

/-- Ternary dimension in natural-number form. -/
def ternaryNat (v : ℕ) : ℕ := (v + 2).choose 2

/-- Dimension of the principal annihilator in the indicated degree. -/
def shiftedTernaryNat (v j : ℕ) : ℕ :=
  if j ≤ v then ternaryNat (v - j) else 0

/-- Dimension of the ternary piece modulo the principal annihilator. -/
def principalContractionRank (v j : ℕ) : ℕ :=
  ternaryNat v - shiftedTernaryNat v j

theorem cast_ternaryNat (v : ℕ) :
    (ternaryNat v : ℚ) = ternarySize v := by
  unfold ternaryNat ternarySize
  rw [Nat.cast_choose_two]
  push_cast
  ring

theorem cast_shiftedTernaryNat (v j : ℕ) :
    (shiftedTernaryNat v j : ℚ) = shiftedTernarySize v j := by
  unfold shiftedTernaryNat shiftedTernarySize
  by_cases hj : j ≤ v
  · rw [ite_eq_left hj, ite_eq_left hj, cast_ternaryNat, Nat.cast_sub hj]
  · rw [ite_eq_right hj, ite_eq_right hj, Nat.cast_zero]

theorem shiftedTernaryNat_le (v j : ℕ) : shiftedTernaryNat v j ≤ ternaryNat v := by
  unfold shiftedTernaryNat
  by_cases hj : j ≤ v
  · rw [ite_eq_left hj]
    exact Nat.choose_le_choose 2 (by omega)
  · rw [ite_eq_right hj]
    exact Nat.zero_le _

theorem principalContractionRank_add_shifted (v j : ℕ) :
    principalContractionRank v j + shiftedTernaryNat v j = ternaryNat v :=
  Nat.sub_add_cancel (shiftedTernaryNat_le v j)

theorem cast_principalContractionRank {v j : ℕ} (hj : j ≤ v) :
    (principalContractionRank v j : ℚ) = (j : ℚ) * (2 * (v : ℚ) + 3 - j) / 2 := by
  unfold principalContractionRank
  rw [Nat.cast_sub (shiftedTernaryNat_le v j), cast_ternaryNat, cast_shiftedTernaryNat,
    shiftedTernarySize, ite_eq_left hj]
  unfold ternarySize
  ring

private theorem two_le_annihilator_parameter_count {a j : ℕ} (hj : 1 ≤ j) :
    2 ≤ a * j + ternaryNat j := by
  have hN : 3 ≤ ternaryNat j := by
    change Nat.choose 3 2 ≤ Nat.choose (j + 2) 2
    exact Nat.choose_le_choose 2 (by omega)
  omega

/-- Dominance of the retained coefficients gives (6.3), with a strict
inequality from projectivizing the parameter count. -/
theorem curve_strata_inequality {a j m : ℕ} {y : ℕ → ℕ} (hj : 1 ≤ j)
    (hy : ∀ i < m, j ≤ y i)
    (hdom : (∑ i ∈ Finset.range m, principalContractionRank (y i) j) ≤
      a * j + ternaryNat j - 2) :
    (∑ i ∈ Finset.range m, (2 * (y i : ℚ) + 3 - j)) < 2 * (a : ℚ) + j + 3 := by
  have hcast : ((∑ i ∈ Finset.range m, principalContractionRank (y i) j : ℕ) : ℚ) ≤
      ((a * j + ternaryNat j - 2 : ℕ) : ℚ) := by exact_mod_cast hdom
  push_cast [Nat.cast_sub (two_le_annihilator_parameter_count (a := a) hj), cast_ternaryNat]
    at hcast
  have hsum :
      (∑ i ∈ Finset.range m, (principalContractionRank (y i) j : ℚ)) =
        (j : ℚ) * (∑ i ∈ Finset.range m, (2 * (y i : ℚ) + 3 - j)) / 2 := by
    rw [div_eq_mul_inv, Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i hi
    rw [cast_principalContractionRank (hy i (Finset.mem_range.mp hi)), div_eq_mul_inv]
  rw [hsum] at hcast
  have hjpos : (0 : ℚ) < j := by exact_mod_cast (show 0 < j by omega)
  apply lt_of_mul_lt_mul_left _ hjpos.le
  unfold ternarySize at hcast
  nlinarith only [hcast]

/-- The bound (6.4) gives the codimension bound for the
annihilator stratum and leaves positive ambient dimension after charging
the defect of every deformed generator. -/
theorem curve_codimension_bound {a j m n c : ℕ} {y : ℕ → ℕ} (hj : 1 ≤ j)
    (hm : m ≤ n)
    (hdom : (∑ i ∈ Finset.range m, principalContractionRank (y i) j) ≤
      a * j + ternaryNat j - 2)
    (hbudget : (a : ℚ) * j + ternarySize j - 1 +
      (∑ i ∈ Finset.range n, shiftedTernarySize (y i) j) ≤ (c : ℚ)) :
    let z := c - ∑ i ∈ Finset.range m, ternaryNat (y i)
    let defect := ∑ i ∈ Finset.range n \ Finset.range m, shiftedTernaryNat (y i) j
    defect < z ∧
      a * j + ternaryNat j - 2 - (∑ i ∈ Finset.range m, principalContractionRank (y i) j) ≤
        z - 1 - defect := by
  have ha2 : 2 ≤ a * j + ternaryNat j := two_le_annihilator_parameter_count hj
  have hbNat : a * j + ternaryNat j - 1 +
      (∑ i ∈ Finset.range n, shiftedTernaryNat (y i) j) ≤ c := by
    have hcast : ((a * j + ternaryNat j - 1 +
        (∑ i ∈ Finset.range n, shiftedTernaryNat (y i) j) : ℕ) : ℚ) ≤ (c : ℚ) := by
      push_cast [Nat.cast_sub (show 1 ≤ a * j + ternaryNat j by omega),
        cast_ternaryNat, cast_shiftedTernaryNat]
      exact hbudget
    exact_mod_cast hcast
  have hsum₁ : (∑ i ∈ Finset.range m, principalContractionRank (y i) j) +
      (∑ i ∈ Finset.range m, shiftedTernaryNat (y i) j) =
        ∑ i ∈ Finset.range m, ternaryNat (y i) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => principalContractionRank_add_shifted (y i) j
  have hsum₂ : (∑ i ∈ Finset.range n \ Finset.range m, shiftedTernaryNat (y i) j) +
      (∑ i ∈ Finset.range m, shiftedTernaryNat (y i) j) =
        ∑ i ∈ Finset.range n, shiftedTernaryNat (y i) j :=
    Finset.sum_sdiff (Finset.range_mono hm)
  dsimp
  omega

theorem cast_choose_three_add (v : ℕ) :
    ((v + 3).choose 3 : ℚ) = quaternaryPredecessorSize ((v : ℚ) + 1) := by
  have h₆ : ((v + 3).descFactorial 3 : ℚ) = 6 * ((v + 3).choose 3 : ℚ) := by
    rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul]
    norm_num [Nat.factorial]
  rw [Nat.descFactorial_succ, Nat.cast_mul, Nat.cast_sub (by omega : 2 ≤ v + 3),
    Nat.cast_descFactorial_two] at h₆
  push_cast at h₆
  unfold quaternaryPredecessorSize
  linarith only [h₆]

theorem predictionCoefficient_four_hypersurface (a u : ℕ) :
    (FrobergFourMixed.predictionCoefficient 4 (fun _ : Fin 1 => a) u : ℚ) =
      quaternaryPredecessorSize ((u : ℚ) + 1) -
        (if a ≤ u then quaternaryPredecessorSize (((u - a : ℕ) : ℚ) + 1) else 0) := by
  let S := (PowerSeries.invOneSubPow ℤ 4).val
  have hcoeff (w : ℕ) : (PowerSeries.coeff (R := ℤ) w S : ℚ) =
      quaternaryPredecessorSize ((w : ℚ) + 1) := by
    dsimp [S]
    rw [show 4 = 3 + 1 by decide, PowerSeries.invOneSubPow_val_succ_eq_mk_add_choose ℤ 3,
      PowerSeries.coeff_mk, Int.cast_natCast, Nat.add_comm 3 w, cast_choose_three_add]
  simp only [FrobergFourMixed.predictionCoefficient, FrobergFourMixed.predictionSeries,
    Fin.prod_univ_one]
  change (PowerSeries.coeff (R := ℤ) u ((1 - PowerSeries.X ^ a) * S) : ℚ) = _
  rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_X_pow_mul', Int.cast_sub, hcoeff]
  split_ifs with h
  · exact congrArg _ (hcoeff _)
  · rw [Int.cast_zero]

/-- Positivity of the preceding signed coefficient bounds the sum of the
four-variable dimensions in Lemma 6.2. -/
theorem curve_preceding_expression_bound {a t r : ℕ} (d : Fin r → ℕ) (hat : a < t)
    (hd : ∀ i, d i < t ∧ t - d i < a)
    (hpairs : ∀ i j : Fin r, i < j → t - 1 < d i + d j)
    (hpositive : 0 < FrobergFourMixed.predictionCoefficient 4
      (Fin.append (fun _ : Fin 1 => a) d) (t - 1)) :
    (∑ i, quaternaryPredecessorSize ((t - d i : ℕ) : ℚ)) <
      a * curvePolynomial a ((t : ℚ) - 2 * a) / 6 := by
  let base : Fin 1 → ℕ := fun _ => a
  have hpos : (0 : ℚ) < (FrobergFourMixed.predictionCoefficient 4
      (Fin.append base d) (t - 1) : ℚ) := by exact_mod_cast hpositive
  rw [FrobergFourMixed.predictionCoefficient_append_eq_sub_of_no_pairs 4 base d hpairs,
    Int.cast_sub, Int.cast_sum, predictionCoefficient_four_hypersurface,
    ite_eq_left (show a ≤ t - 1 by omega)] at hpos
  have hs (i : Fin r) :
      (FrobergFourMixed.shiftedSequence (FrobergFourMixed.predictionCoefficient 4 base)
        (d i) (t - 1) : ℚ) = quaternaryPredecessorSize ((t - d i : ℕ) : ℚ) := by
    obtain ⟨hdi, hyi⟩ := hd i
    rw [FrobergFourMixed.shiftedSequence, ite_eq_left (show d i ≤ t - 1 by omega),
      predictionCoefficient_four_hypersurface, ite_eq_right (show ¬a ≤ t - 1 - d i by omega),
      sub_zero]
    exact congrArg quaternaryPredecessorSize (by exact_mod_cast (show t - 1 - d i + 1 =
      t - d i by omega))
  simp only [hs] at hpos
  have htQ : (((t - 1 : ℕ) : ℚ) + 1) = t := by
    exact_mod_cast (show t - 1 + 1 = t by omega)
  have haQ : (((t - 1 - a : ℕ) : ℚ) + 1) = (t : ℚ) - a := by
    rw [← Nat.cast_sub (show a ≤ t by omega)]
    exact_mod_cast (show t - 1 - a + 1 = t - a by omega)
  rw [htQ, haQ] at hpos
  have he := quaternary_predecessor_sub (a : ℚ) ((t : ℚ) - 2 * a)
  have ht₁ : 2 * (a : ℚ) + ((t : ℚ) - 2 * a) = t := by ring
  have ht₂ : (a : ℚ) + ((t : ℚ) - 2 * a) = (t : ℚ) - a := by ring
  rw [ht₁, ht₂] at he
  linarith only [hpos, he]

end FrobergFour.Mixed

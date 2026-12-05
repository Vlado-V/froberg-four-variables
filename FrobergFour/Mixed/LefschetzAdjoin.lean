module

public import FrobergFour.Mixed.AdjoinForm
public import FrobergFour.Mixed.AppendForm
public import FrobergFour.Mixed.Lefschetz
public import FrobergFour.Mixed.MonomialCIHilbert

/-! The actual Hilbert drop when a Lefschetz power is adjoined to a
coordinate-power complete intersection with arbitrary generator degrees. -/

@[expose] public section

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace FrobergFourMixed.MonomialCI

open MvPolynomial Module

variable (K : Type*) [Field K] {n : ℕ}

def linearSumPowerForm (k : ℕ) : Forms K n k :=
  ⟨linearSum K n ^ k, by simpa using (linearSum_homogeneous K n).pow k⟩

/-- Passing from homogeneous polynomial multipliers to the actual quotient
source and target preserves the rank of the Lefschetz power. -/
theorem rank_adjoin_linearSumPowerForm (d : Fin n → ℕ) (s k : ℕ) :
    finrank K ((formToRingQuotient K n (ideal K d) (s + k)).comp
      (multiplyForm (t := s + k) (linearSumPowerForm K k))).range =
    finrank K (powerMap K d s k).range := by
  have heq : Multipliers K n k (s + k) = Forms K n s := by
    simp [Multipliers]
  let e := LinearEquiv.ofEq _ _ heq
  let F := (formToRingQuotient K n (ideal K d) (s + k)).comp
    (multiplyForm (t := s + k) (linearSumPowerForm K k))
  let G := (DegreePiece K d (s + k)).subtype.comp (powerMap K d s k)
  have hmap : F = (G.comp (degreePieceMap K d s)).comp e.toLinearMap := by
    ext a
    change Ideal.Quotient.mk (ideal K d) (linearSum K n ^ k * a.val) =
      (powerMap K d s k (degreePieceMap K d s (e a))).val
    rw [powerMap_mk]
    rfl
  change finrank K F.range = _
  rw [hmap, LinearMap.range_comp_of_range_eq_top _ (LinearEquiv.range e),
    LinearMap.range_comp_of_range_eq_top _
      (LinearMap.range_eq_top.mpr (degreePieceMap_surjective K d s))]
  dsimp only [G]
  rw [LinearMap.range_comp, Submodule.finrank_map_subtype_eq]

variable [CharZero K]

/-- The fifth-form specialization, stated for any positive exponent vector
and any homogeneous power of the sum of the variables. -/
theorem hilbertFunction_adjoin_linearSumPower (d : Fin n → ℕ) (hd : ∀ i, 1 ≤ d i)
    (k t : ℕ) :
    hilbertFunction K n (Ideal.span {linearSum K n ^ k} ⊔ ideal K d) t =
      if k ≤ t then hilbertFunction K n (ideal K d) t -
        hilbertFunction K n (ideal K d) (t - k)
      else hilbertFunction K n (ideal K d) t := by
  let g : Forms K n k := linearSumPowerForm K k
  have hr := hilbertFunction_adjoin_add_rank (coordinatePowerTuple K (Function.Embedding.refl _) d) g t
  rw [degreeIdeal_coordinatePowerTuple_refl] at hr
  change hilbertFunction K n (Ideal.span {linearSum K n ^ k} ⊔ ideal K d) t +
    finrank K ((formToRingQuotient K n (ideal K d) t).comp (multiplyForm g)).range =
      hilbertFunction K n (ideal K d) t at hr
  by_cases hkt : k ≤ t
  · have he : t - k + k = t := Nat.sub_add_cancel hkt
    have hRank := rank_adjoin_linearSumPowerForm K d (t-k) k
    rw [finrank_range_powerMap K d hd, he] at hRank
    rw [ite_eq_left hkt]
    change finrank K ((formToRingQuotient K n (ideal K d) t).comp (multiplyForm g)).range =
      min (hilbertFunction K n (ideal K d) (t-k)) (hilbertFunction K n (ideal K d) t) at hRank
    omega
  · have hzero : (multiplyForm (t := t) g : Multipliers K n k t →ₗ[K] Forms K n t) = 0 := by
      apply LinearMap.ext
      intro a
      have ha : a.val = 0 := by simpa [Multipliers, hkt] using a.property
      apply Subtype.ext
      change g.val * a.val = 0
      simp [ha]
    rw [hzero, LinearMap.comp_zero, LinearMap.range_zero, finrank_bot, add_zero] at hr
    rwa [ite_eq_right hkt]

/-- The tuple of coordinate powers followed by the specified power of the
sum of the variables. -/
def coordinatePowersWithLefschetz (d : Fin n → ℕ) (k : ℕ)
    (i : Fin (n + 1)) : Forms K n (appendDegrees d k i) :=
  appendForms (coordinatePowerTuple K (Function.Embedding.refl _) d)
    (linearSumPowerForm K k) i

/-- This explicit tuple realizes the nonnegative part of the signed
coefficient in each degree. -/
theorem coordinatePowersWithLefschetz_hilbert_raw (hn : 0 < n)
    (d : Fin n → ℕ) (hd : ∀ i, 1 ≤ d i) (k t : ℕ) :
    hilbertFunction K n
      (degreeIdeal K n (appendDegrees d k) (coordinatePowersWithLefschetz K d k)) t =
        (predictionCoefficient n (appendDegrees d k) t).toNat := by
  unfold coordinatePowersWithLefschetz
  rw [degreeIdeal_appendForms, degreeIdeal_coordinatePowerTuple_refl]
  change hilbertFunction K n (Ideal.span {linearSum K n ^ k} ⊔ ideal K d) t = _
  rw [hilbertFunction_adjoin_linearSumPower K d hd, predictionCoefficient_append,
    ← hilbertFunction_eq_predictionCoefficient K hn d t]
  by_cases hk : k ≤ t
  · rw [ite_eq_left hk, ite_eq_left hk, ← hilbertFunction_eq_predictionCoefficient K hn d (t-k)]
    omega
  · rw [ite_eq_right hk, ite_eq_right hk, sub_zero, Int.toNat_natCast]

/-- The coordinate powers plus a Lefschetz power realize the full
positive-truncated formula, also when the generating degrees are different. -/
theorem coordinatePowersWithLefschetz_hilbert (hn : 0 < n)
    (d : Fin n → ℕ) (hd : ∀ i, 1 ≤ d i) (k t : ℕ) :
    hilbertFunction K n
      (degreeIdeal K n (appendDegrees d k) (coordinatePowersWithLefschetz K d k)) t =
        predictedHilbertFunction n (appendDegrees d k) t := by
  classical
  unfold predictedHilbertFunction positiveTruncation
  by_cases hp : ∀ v ∈ Finset.range (t+1), 0 < predictionCoefficient n (appendDegrees d k) v
  · rw [ite_eq_left hp]
    exact coordinatePowersWithLefschetz_hilbert_raw K hn d hd k t
  · rw [ite_eq_right hp]
    obtain ⟨s, hs⟩ := not_forall.mp hp
    have hm : s ∈ Finset.range (t+1) := Classical.byContradiction (fun hm => hs (fun h => (hm h).elim))
    have hst : s ≤ t := Nat.le_of_lt_succ (Finset.mem_range.mp hm)
    have hnpos : predictionCoefficient n (appendDegrees d k) s ≤ 0 :=
      le_of_not_gt (fun h => hs (fun _ => h))
    apply hilbertFunction_zero_of_le _ hst
    rw [coordinatePowersWithLefschetz_hilbert_raw K hn d hd, Int.toNat_eq_zero.mpr hnpos]

/-- Every list with one more degree than variables has a tuple realizing
the predicted Hilbert function. -/
theorem exists_lefschetz_witness (hn : 0 < n) (e : Fin (n + 1) → ℕ)
    (he : ∀ i, 0 < e i) :
    ∃ f : (i : Fin (n + 1)) → Forms K n (e i), ∀ t,
      hilbertFunction K n (degreeIdeal K n e f) t = predictedHilbertFunction n e t := by
  let d : Fin n → ℕ := fun i => e i.castSucc
  let k := e (Fin.last n)
  have h : appendDegrees d k = e := by
    funext i
    induction i using Fin.lastCases with
    | last => simp [k]
    | cast i => simp [d]
  rw [← h]
  exact ⟨coordinatePowersWithLefschetz K d k,
    coordinatePowersWithLefschetz_hilbert K hn d (fun i => he i.castSucc) k⟩

end FrobergFourMixed.MonomialCI

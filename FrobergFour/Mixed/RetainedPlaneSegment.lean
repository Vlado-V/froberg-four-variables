module

public import FrobergFour.Mixed.NoPairRatio
public import FrobergFour.Mixed.PruningGeneric
public import Mathlib.Algebra.BigOperators.Fin

/-! The retained initial segment of the moving equations in Section 4. -/

@[expose] public section

noncomputable section

open scoped BigOperators

namespace FrobergFourMixed

def initialWeight {r : ℕ} (w : Fin r → ℤ) (m : ℕ) (hm : m ≤ r) : ℤ :=
  ∑ i : Fin m, w (i.castLE hm)

theorem initialWeight_succ {r : ℕ} (w : Fin r → ℤ) {m : ℕ} (hm : m < r) :
    initialWeight w (m+1) hm = initialWeight w m hm.le + w ⟨m, hm⟩ := by
  unfold initialWeight
  rw [Fin.sum_univ_castSucc]
  rfl

/-- The unique threshold crossing is unnecessary: the first crossing supplies
a strictly positive residual bounded above by the next summand. -/
theorem exists_retained_initial_segment {r : ℕ} (w : Fin r → ℤ) {T : ℤ}
    (hT : 0 < T) (hfull : T ≤ ∑ i, w i) :
    ∃ m, ∃ hm : m < r, initialWeight w m hm.le < T ∧
      T - initialWeight w m hm.le ≤ w ⟨m, hm⟩ := by
  classical
  let Q (k : ℕ) := ∃ h : k ≤ r, T ≤ initialWeight w k h
  have hlast : Q r := ⟨le_rfl, by simpa [initialWeight] using hfull⟩
  let hex : ∃ k, Q k := ⟨r, hlast⟩
  obtain ⟨hkr, hit⟩ := Nat.find_spec hex
  have hkpos : 0 < Nat.find hex := by
    by_contra! hz
    have heq : Nat.find hex = 0 := by omega
    simp [heq, initialWeight] at hit
    omega
  let m := Nat.find hex - 1
  have hsucc : m+1 = Nat.find hex := by dsimp [m]; omega
  have hm : m < r := by omega
  have hprev : initialWeight w m hm.le < T := by
    apply lt_of_not_ge
    exact fun h => Nat.find_min hex (show m < Nat.find hex by omega) ⟨hm.le, h⟩
  refine ⟨m, hm, hprev, ?_⟩
  have hnext : T ≤ initialWeight w (m+1) hm := by simpa only [hsucc] using hit
  rw [initialWeight_succ] at hnext
  omega

/-- Before the first pair degree, positivity for a retained prefix at the
target implies strict positivity of each earlier signed coefficient. -/
theorem retained_prediction_positive_before {n p m : ℕ} (hp : p < n)
    (d : Fin p → ℕ) (e : Fin m → ℕ) (hd : ∀ i, 0 < d i) {t : ℕ}
    (hpair : ∀ i j, i < j → t < e i + e j)
    (ht : 0 < predictionCoefficient n (Fin.append d e) t) :
    ∀ v ≤ t, 0 < predictionCoefficient n (Fin.append d e) v := by
  intro v hv
  apply lt_of_not_ge
  intro hnon
  have hrewrite (u : ℕ) : predictionCoefficient n (Fin.append d e) u =
      PowerSeries.coeff u ((∏ i, (1 - PowerSeries.X ^ e i)) * predictionSeries n d) := by
    rw [predictionCoefficient, predictionSeries_finAppend]
  rw [hrewrite v] at hnon
  rw [hrewrite t] at ht
  apply (not_le_of_gt ht)
  exact coefficient_nonpos_mono_of_no_pairs e (predictionSeries n d)
    (nonnegativeTwoMinors_predictionSeries hp.le d (t+1)) hv (Nat.lt_succ_self t)
    (fun w _ => predictionCoefficient_pos_of_lt hp d hd w) hpair hnon

/-- Selection of the retained plane forms and positivity of their signed
Hilbert series throughout the two deformation degrees. -/
theorem exists_positive_retained_plane_segment {n p s : ℕ} (hp : p < n)
    (d : Fin p → ℕ) (e : Fin s → ℕ) (hd : ∀ i, 0 < d i) (t : ℕ)
    (hpair : ∀ i j, i < j → t < e i + e j)
    (hfull : predictionCoefficient n d t ≤
      ∑ i, shiftedSequence (predictionCoefficient n d) (e i) t) :
    ∃ m, ∃ hm : m < s,
      let retained (i : Fin m) := e (i.castLE hm.le)
      let z := predictionCoefficient n (Fin.append d retained) t
      0 < z ∧ z ≤ shiftedSequence (predictionCoefficient n d) (e ⟨m, hm⟩) t ∧
        ∀ v ≤ t, 0 < predictionCoefficient n (Fin.append d retained) v := by
  let w (i : Fin s) := shiftedSequence (predictionCoefficient n d) (e i) t
  obtain ⟨m, hm, hbefore, hcross⟩ := exists_retained_initial_segment w
    (predictionCoefficient_pos_of_lt hp d hd t) hfull
  refine ⟨m, hm, ?_⟩
  let f (i : Fin m) := e (i.castLE hm.le)
  have hf (i j : Fin m) (hij : i < j) : t < f i + f j := hpair _ _ hij
  have hz : predictionCoefficient n (Fin.append d f) t =
      predictionCoefficient n d t - initialWeight w m hm.le :=
    predictionCoefficient_append_eq_sub_of_no_pairs n d f hf
  have hpz : 0 < predictionCoefficient n (Fin.append d f) t := by omega
  exact ⟨hpz, hz ▸ hcross, retained_prediction_positive_before hp d f hd hf hpz⟩

end FrobergFourMixed

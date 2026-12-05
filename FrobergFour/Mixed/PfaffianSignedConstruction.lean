module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Int.Basic
public import Mathlib.Data.Nat.Find
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-! Integral selection of the signed weights in the positive fourth-weight
case of Lemma B.2. -/

@[expose] public section

namespace FrobergFour.Mixed

open scoped BigOperators

def signedWeightLevel {ι : Type*} (s : Finset ι) (w : ι → ℤ) (u : ℕ) : ℤ :=
  3 * (u : ℤ) + ∑ i ∈ s, max (w i - u) 0

private theorem signedWeightLevel_eq_filtered {ι : Type*} (s : Finset ι) (w : ι → ℤ)
    {u v : ℕ} (huv : u ≤ v) (hvu : v ≤ u + 1) :
    signedWeightLevel s w v = (∑ i ∈ s.filter (fun i => (u : ℤ) < w i), w i) -
      (((s.filter (fun i => (u : ℤ) < w i)).card : ℤ) - 3) * v := by
  have hsum :
      (∑ i ∈ s, max (w i - (v : ℤ)) 0) =
        ∑ i ∈ s.filter (fun i => (u : ℤ) < w i), (w i - (v : ℤ)) := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i _
    split_ifs with hi
    · exact max_eq_left (by omega)
    · exact max_eq_right (by omega)
  unfold signedWeightLevel
  rw [hsum, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  ring

/-- Once the level drops below the prescribed weight, choose the integer
levels, cancelling one pair of equal opposite weights for each collision. -/
theorem signed_weights_rounding {ι : Type*} [DecidableEq ι]
    {s : Finset ι} {w : ι → ℤ} {n : ℤ} {W : ℕ}
    (h0 : n ≤ signedWeightLevel s w 0) (hW : signedWeightLevel s w W < n) :
    ∃ (u : ℕ) (F : Finset ι) (h q : ℕ),
      F ⊆ s ∧ F.card = h + 3 ∧ 0 < h ∧ q < h ∧
        (∑ i ∈ F, w i) = n + (h : ℤ) * u + q ∧
        (∀ i ∈ F, (u : ℤ) < w i) ∧
        (0 < q → ∀ i ∈ F, (u : ℤ) + 1 < w i) ∧
        (∀ i ∈ s, i ∉ F → w i ≤ (u : ℤ) + 1) := by
  let hex : ∃ k : ℕ, signedWeightLevel s w k < n := ⟨W, hW⟩
  let U := Nat.find hex
  have hU : signedWeightLevel s w U < n := Nat.find_spec hex
  have hUpos : 0 < U := by
    by_contra hnot
    have hU0 : U = 0 := by omega
    rw [hU0] at hU
    exact hU.not_ge h0
  let u := U - 1
  have hsucc : u + 1 = U := by dsimp [u]; omega
  have hlo : n ≤ signedWeightLevel s w u :=
    le_of_not_gt (Nat.find_min hex (show u < U by omega))
  have hhi : signedWeightLevel s w (u + 1) < n := by rwa [hsucc]
  let F := s.filter (fun i => (u : ℤ) < w i)
  have hlevel0 : signedWeightLevel s w u =
      (∑ i ∈ F, w i) - ((F.card : ℤ) - 3) * u :=
    signedWeightLevel_eq_filtered s w le_rfl (Nat.le_succ u)
  have hlevel1 : signedWeightLevel s w (u + 1) =
      (∑ i ∈ F, w i) - ((F.card : ℤ) - 3) * ((u + 1 : ℕ) : ℤ) :=
    signedWeightLevel_eq_filtered s w (Nat.le_succ u) le_rfl
  have hstep : signedWeightLevel s w (u + 1) =
      signedWeightLevel s w u - ((F.card : ℤ) - 3) := by
    rw [hlevel1, hlevel0, Nat.cast_add, Nat.cast_one]
    ring
  have hF : 3 < F.card := by omega
  let h := F.card - 3
  have hh : (h : ℤ) = (F.card : ℤ) - 3 := by
    dsimp [h]
    exact Nat.cast_sub (by omega)
  let q := (signedWeightLevel s w u - n).toNat
  have hq : (q : ℤ) = signedWeightLevel s w u - n :=
    Int.toNat_of_nonneg (sub_nonneg.mpr hlo)
  have hqh : q < h := by omega
  have hsum : (∑ i ∈ F, w i) = n + (h : ℤ) * u + q := by
    rw [hh]
    omega
  let D := F.filter (fun i => w i = (u : ℤ) + 1)
  obtain ⟨C, hCD, hCcard⟩ := Finset.exists_subset_card_eq (min_le_right q D.card)
  have hCF : C ⊆ F := hCD.trans (Finset.filter_subset _ _)
  have hCs : C ⊆ s := hCF.trans (Finset.filter_subset _ _)
  have hCq : C.card ≤ q := hCcard.trans_le (min_le_left _ _)
  have hCh : C.card ≤ h := hCq.trans hqh.le
  let F' := F \ C
  have hF'card : F'.card = (h - C.card) + 3 := by
    dsimp [F']
    rw [Finset.card_sdiff_of_subset hCF]
    omega
  have hsumC : (∑ i ∈ C, w i) = (C.card : ℤ) * ((u : ℤ) + 1) := by
    rw [Finset.sum_congr rfl (fun i hi => (Finset.mem_filter.mp (hCD hi)).2),
      Finset.sum_const, nsmul_eq_mul]
  have hsumF' : (∑ i ∈ F', w i) = n + ((h - C.card : ℕ) : ℤ) * u +
      ((q - C.card : ℕ) : ℤ) := by
    have hs := Finset.sum_sdiff (f := w) hCF
    change (∑ i ∈ F', w i) + ∑ i ∈ C, w i = ∑ i ∈ F, w i at hs
    rw [hsumC, hsum] at hs
    rw [Nat.cast_sub hCh, Nat.cast_sub hCq]
    nlinarith only [hs]
  refine ⟨u, F', h - C.card, q - C.card, ?_, hF'card, by omega, by omega,
    hsumF', ?_, ?_, ?_⟩
  · exact (Finset.sdiff_subset : F \ C ⊆ F).trans (Finset.filter_subset _ _)
  · intro i hi
    exact (Finset.mem_filter.mp (Finset.mem_sdiff.mp hi).1).2
  · intro hq' i hi
    have hCeq : C = D :=
      Finset.eq_of_subset_of_card_le hCD (by omega)
    obtain ⟨hiF, hiC⟩ := Finset.mem_sdiff.mp hi
    have hiU := (Finset.mem_filter.mp hiF).2
    by_contra hfail
    have hiD : i ∈ D := Finset.mem_filter.mpr ⟨hiF, by omega⟩
    exact hiC (hCeq.symm ▸ hiD)
  · intro i hiS hiF'
    by_cases hiC : i ∈ C
    · exact (Finset.mem_filter.mp (hCD hiC)).2.le
    · have hiF : i ∉ F := fun hmem => hiF' (Finset.mem_sdiff.mpr ⟨hmem, hiC⟩)
      have hiU : ¬(u : ℤ) < w i := fun hlt => hiF (Finset.mem_filter.mpr ⟨hiS, hlt⟩)
      omega

/-- At the fourth positive weight the level is the sum of the first three. -/
theorem signedWeightLevel_at_fourth {r : ℕ} (hr : 4 ≤ r) (w : ℕ → ℤ)
    (hord : ∀ ⦃i j⦄, i ≤ j → j < r → w j ≤ w i) (h4 : 0 < w 3) :
    signedWeightLevel (Finset.range r) w (w 3).toNat = w 0 + w 1 + w 2 := by
  unfold signedWeightLevel
  rw [Int.toNat_of_nonneg h4.le]
  have hsum : (∑ i ∈ Finset.range 3, max (w i - w 3) 0) =
      ∑ i ∈ Finset.range r, max (w i - w 3) 0 := by
    apply Finset.sum_subset (Finset.range_mono (by omega))
    intro i hi hi'
    have h3i : 3 ≤ i := by simpa using hi'
    exact max_eq_right (sub_nonpos.mpr (hord h3i (Finset.mem_range.mp hi)))
  rw [← hsum]
  have h0 := hord (by decide : 0 ≤ 3) (by omega : 3 < r)
  have h1 := hord (by decide : 1 ≤ 3) (by omega : 3 < r)
  have h2 := hord (by decide : 2 ≤ 3) (by omega : 3 < r)
  norm_num [Finset.sum_range_succ, max_eq_left (sub_nonneg.mpr h0),
    max_eq_left (sub_nonneg.mpr h1), max_eq_left (sub_nonneg.mpr h2)]
  ring

/-- The nonnegative integer parameters used for the omitted Pfaffians. -/
def signedOmittedWeight (u q j : ℕ) : ℕ :=
  u + if j < q then 1 else 0

theorem signed_omitted_weight_sum {u h q : ℕ} (hq : q ≤ h) :
    (∑ j ∈ Finset.range h, (signedOmittedWeight u q j : ℤ)) =
      (h : ℤ) * u + q := by
  have hf : (Finset.range h).filter (fun j => j < q) = Finset.range q := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  have hscope (j : ℕ) :
      (signedOmittedWeight u q j : ℤ) = (u : ℤ) + if j < q then 1 else 0 := by
    by_cases hj : j < q <;> simp [signedOmittedWeight, hj]
  simp only [hscope, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [← Finset.sum_filter, hf, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]

/-- The signed construction of Lemma B.2 from the prescribed degrees, assuming
the fourth signed weight is positive. -/
theorem signed_weight_construction {r n : ℕ} {d : ℕ → ℕ}
    (hr : 4 ≤ r) (hord : ∀ ⦃i j⦄, i ≤ j → j < r → d i ≤ d j)
    (hthree : 2 * n < d 0 + d 1 + d 2) (hweight : n ≤ ∑ i ∈ Finset.range r, (n - d i))
    (h4 : d 3 < n) :
    ∃ (u : ℕ) (F : Finset ℕ) (h q : ℕ),
      F ⊆ Finset.range r ∧ F.card = h + 3 ∧ 0 < h ∧ q < h ∧
        (∑ i ∈ F, ((n : ℤ) - d i)) -
          (∑ j ∈ Finset.range h, (signedOmittedWeight u q j : ℤ)) = n ∧
        (∀ i ∈ F, ∀ j < h, (d i : ℤ) + signedOmittedWeight u q j < n) ∧
        (∀ i < r, i ∉ F → (n : ℤ) ≤ (d i : ℤ) + u + 1) := by
  let w (i : ℕ) : ℤ := (n : ℤ) - d i
  have hw4 : 0 < w 3 := by
    dsimp [w]
    exact sub_pos.mpr (by exact_mod_cast h4)
  have hword : ∀ ⦃i j⦄, i ≤ j → j < r → w j ≤ w i := by
    intro i j hij hj
    dsimp [w]
    exact sub_le_sub_left (by exact_mod_cast hord hij hj) _
  have hinit : (n : ℤ) ≤ signedWeightLevel (Finset.range r) w 0 := by
    have hterm (i : ℕ) : max (w i) 0 = ((n - d i : ℕ) : ℤ) := by
      by_cases hi : d i ≤ n
      · rw [Nat.cast_sub hi]
        have hiQ : (d i : ℤ) ≤ n := by exact_mod_cast hi
        exact max_eq_left (sub_nonneg.mpr hiQ)
      · rw [Nat.sub_eq_zero_of_le (by omega), Nat.cast_zero]
        have hiQ : (n : ℤ) ≤ d i := by exact_mod_cast (show n ≤ d i by omega)
        exact max_eq_right (sub_nonpos.mpr hiQ)
    simp only [signedWeightLevel, Nat.cast_zero, mul_zero, sub_zero, hterm, zero_add,
      ← Nat.cast_sum]
    exact_mod_cast hweight
  have hfinal : signedWeightLevel (Finset.range r) w (w 3).toNat < (n : ℤ) := by
    rw [signedWeightLevel_at_fourth hr w hword hw4]
    dsimp [w]
    omega
  obtain ⟨u, F, h, q, hF, hcard, hh, hq, hsum, hlo, hhi, hout⟩ :=
    signed_weights_rounding hinit hfinal
  refine ⟨u, F, h, q, hF, hcard, hh, hq, ?_, ?_, ?_⟩
  · rw [signed_omitted_weight_sum hq.le]
    change (∑ i ∈ F, w i) - _ = _
    rw [hsum]
    ring
  · intro i hi j _
    unfold signedOmittedWeight
    by_cases hj : j < q
    · rw [ite_eq_left hj]
      have hB := hhi (by omega) i hi
      dsimp [w] at hB
      omega
    · rw [ite_eq_right hj, Nat.add_zero]
      have hB := hlo i hi
      dsimp [w] at hB
      omega
  · intro i hi hin
    have hB := hout i (Finset.mem_range.mpr hi) hin
    dsimp [w] at hB
    omega

end FrobergFour.Mixed

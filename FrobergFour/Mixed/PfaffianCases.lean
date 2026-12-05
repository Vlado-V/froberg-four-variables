module

public import FrobergFour.Mixed.PfaffianWeights
public import FrobergFour.Mixed.SignedWeights
public import FrobergFour.Mixed.PointRange

/-! Arithmetic case selection for Proposition 3.2, including the point
range (3.1) and the six columns of Proposition B.4. -/

@[expose] public section

namespace FrobergFourMixed

open Finset
open scoped BigOperators

/-- The upper half of the test degree, rounded up. -/
def pfaffianHalf (t : ℕ) : ℕ := (t + 1) / 2

theorem pfaffianHalf_bounds (t : ℕ) :
    t ≤ 2 * pfaffianHalf t ∧ 2 * pfaffianHalf t ≤ t + 1 := by
  unfold pfaffianHalf
  omega

/-- Numerical data for Lemma B.2 with four strictly positive weights. -/
structure SignedPfaffianCase (r t : ℕ) (d : ℕ → ℕ) : Prop where
  first_three : 2 * (pfaffianHalf t + 1) < d 0 + d 1 + d 2
  weight : pfaffianHalf t + 1 ≤ ∑ i ∈ range r, (pfaffianHalf t + 1 - d i)
  fourth_positive : d 3 < pfaffianHalf t + 1

/-- The weighted presentation and first-six column budget of Proposition B.4. -/
structure PositivePfaffianCase (r t k : ℕ) (d : ℕ → ℕ) : Prop where
  split_nonzero : 1 ≤ k
  split_le : k ≤ r
  small : ∀ i < k, d i ≤ pfaffianHalf t
  large : ∀ i < r, k ≤ i → pfaffianHalf t < d i
  deficit :
    PfaffianWeights.lowDeficit (pfaffianHalf t : ℤ) (fun i => (d i : ℤ)) k + k ≤ pfaffianHalf t
  omitted_half :
    2 ≤ PfaffianWeights.layoutHalf (pfaffianHalf t : ℤ)
      (PfaffianWeights.lowDeficit (pfaffianHalf t : ℤ) (fun i => (d i : ℤ)) k + k) k
  six_columns :
    let p : ℤ := pfaffianHalf t
    let q : ℤ := ((t - pfaffianHalf t : ℕ) : ℤ)
    let d' : ℕ → ℤ := fun i => d i
    let A := q + 3 - PfaffianWeights.layoutHalf p (PfaffianWeights.lowDeficit p d' k + k) k -
      PfaffianWeights.layoutParity k
    (∀ i < 6, 0 < PfaffianWeights.columnWeight p d' k i ∧
      PfaffianWeights.columnWeight p d' k i ≤ A) ∧
      (∑ i ∈ range 6, PfaffianWeights.columnWeight p d' k i) ≤ 2 * A

private theorem exists_degree_split (r p : ℕ) (d : ℕ → ℕ)
    (hord : ∀ ⦃i j⦄, i ≤ j → j < r → d i ≤ d j) :
    ∃ k, k ≤ r ∧ (∀ i < k, d i ≤ p) ∧ (∀ i < r, k ≤ i → p < d i) := by
  classical
  let h : ∃ i, r ≤ i ∨ p < d i := ⟨r, Or.inl le_rfl⟩
  let k := Nat.find h
  have hk : k ≤ r := Nat.find_min' h (Or.inl le_rfl)
  refine ⟨k, hk, ?_, ?_⟩
  · intro i hi
    have hnot := Nat.find_min h hi
    omega
  · intro i hi hki
    have hspec := Nat.find_spec h
    change r ≤ k ∨ p < d k at hspec
    have hdk : p < d k := hspec.resolve_left (by omega)
    exact hdk.trans_le (hord hki hi)

private theorem cast_signedDeficit_eq_lowDeficit {r k p : ℕ} {d : ℕ → ℕ}
    (hk : k ≤ r) (hlo : ∀ i < k, d i ≤ p) (hhi : ∀ i < r, k ≤ i → p < d i) :
    ((∑ i ∈ range r, (p + 1 - d i) : ℕ) : ℤ) =
      PfaffianWeights.lowDeficit (p : ℤ) (fun i => (d i : ℤ)) k + k := by
  have hsum : (∑ i ∈ range k, (p + 1 - d i)) = ∑ i ∈ range r, (p + 1 - d i) := by
    apply Finset.sum_subset (range_mono hk)
    intro i hi hni
    have := hhi i (mem_range.mp hi) (Nat.le_of_not_gt (fun h => hni (mem_range.mpr h)))
    omega
  rw [← hsum, Nat.cast_sum]
  have hterm : ∀ i ∈ range k, ((p + 1 - d i : ℕ) : ℤ) = ((p : ℤ) - d i) + 1 := by
    intro i hi
    have hd := hlo i (mem_range.mp hi)
    rw [Nat.cast_sub (by omega)]
    push_cast
    omega
  rw [sum_congr rfl hterm]
  simp [PfaffianWeights.lowDeficit, sum_add_distrib]

/-- Proposition 3.2 selects the high-degree theorem, one of the two
Pfaffian constructions, or the point range (3.1). -/
theorem pfaffianCases {r t : ℕ} {d : ℕ → ℕ}
    (hr : 6 ≤ r) (hord : ∀ ⦃i j⦄, i ≤ j → j < r → d i ≤ d j)
    (hmin : ∀ i < r, 2 ≤ d i)
    (hS : (∑ i ∈ range 6, d i) ≤ 3 * t + 4) :
    d 0 + d 1 + d 2 ≤ t + 3 ∨
      SignedPfaffianCase r t d ∨ (∃ k, PositivePfaffianCase r t k d) ∨ PointRangeCase t d := by
  let p := pfaffianHalf t
  let q := t - p
  obtain ⟨ht, hp⟩ := pfaffianHalf_bounds t
  change t ≤ 2*p at ht
  change 2*p ≤ t+1 at hp
  have hpq : p + q = t := by dsimp [q]; omega
  have hq₁ : (p : ℤ) - 1 ≤ (q : ℤ) := by omega
  have hq₂ : q ≤ p := by omega
  by_cases hHigh : d 0 + d 1 + d 2 ≤ t+3
  · exact Or.inl hHigh
  right
  have hpθ : 2 * (p+1) < d 0 + d 1 + d 2 := by omega
  by_cases hK : p+1 ≤ ∑ i ∈ range r, (p+1 - d i)
  · rcases FrobergFour.Mixed.signed_weight_split (by omega : 4 ≤ r) (by omega : 0 < p+1)
      (fun i hi => (by have := hmin i hi; omega)) hord hpθ hK with h₄ | ⟨h₂, hab, hc⟩
    · exact Or.inl ⟨hpθ, hK, h₄⟩
    · right
      right
      have hd₀ := hmin 0 (by omega)
      have hd₁ := hmin 1 (by omega)
      constructor <;> unfold FrobergFour.Mixed.ciSectionSocle <;> omega
  right
  obtain ⟨k, hk, hlo, hhi⟩ := exists_degree_split r p d hord
  have hk1 : 1 ≤ k := by
    by_contra hk1
    have hzero : k = 0 := by omega
    have hsum : 6 * (p+1) ≤ ∑ i ∈ range 6, d i := by
      calc
        _ = ∑ _i ∈ range 6, (p+1) := by simp
        _ ≤ _ := sum_le_sum fun i hi => hhi i (by have := mem_range.mp hi; omega)
          (by omega)
    omega
  let d' : ℕ → ℤ := fun i => d i
  have hcast := cast_signedDeficit_eq_lowDeficit hk hlo hhi
  change ((∑ i ∈ range r, (p+1 - d i) : ℕ) : ℤ) =
    PfaffianWeights.lowDeficit (p : ℤ) d' k + k at hcast
  have hlow : PfaffianWeights.lowDeficit (p : ℤ) d' k + k ≤ p := by
    rw [← hcast]
    omega
  rcases PfaffianWeights.layout_half_or_exception (p : ℤ) d' k hk1
    (by change (2 : ℤ) ≤ (d 0 : ℤ); exact_mod_cast hmin 0 (by omega)) hlow with hℓ | ⟨hk2, hab⟩
  · left
    refine ⟨k, hk1, hk, hlo, hhi, hlow, hℓ, ?_⟩
    refine PfaffianWeights.six_column_bounds (p : ℤ) (q : ℤ) d' k hq₁
      (by exact_mod_cast hq₂) ?_ ?_ ?_
    · intro i hi
      change (d i : ℤ) ≤ (p : ℤ)
      exact_mod_cast hlo i hi
    · intro i hi hki
      change (p : ℤ) < (d i : ℤ)
      exact_mod_cast hhi i (by omega) hki
    · have h := (show (∑ i ∈ range 6, d i) ≤ 3 * (p+q)+4 by rwa [hpq])
      dsimp [d']
      exact_mod_cast h
  · right
    change (d 0 : ℤ) + (d 1 : ℤ) = (p : ℤ) + 2 at hab
    have hab' : d 0 + d 1 = p+2 := by exact_mod_cast hab
    have hc : p+1 ≤ d 2 := hhi 2 (by omega) hk2.le
    constructor <;> unfold FrobergFour.Mixed.ciSectionSocle <;> omega

/-- Read a finite degree tuple as a function on natural indices. -/
def degreeAt {r : ℕ} (D : Fin r → ℕ) (i : ℕ) : ℕ :=
  if hi : i < r then D ⟨i, hi⟩ else 0

@[simp]
theorem degreeAt_fin {r : ℕ} (D : Fin r → ℕ) (i : Fin r) :
    degreeAt D i.val = D i := by
  simp [degreeAt, i.isLt]

theorem degreeAt_ofNat {r : ℕ} [NeZero r] (D : Fin r → ℕ) (i : ℕ) (hi : i < r) :
    degreeAt D i = D (Fin.ofNat r i) := by
  have hv : (Fin.ofNat r i).val = i := Nat.mod_eq_of_lt hi
  simpa only [hv] using degreeAt_fin D (Fin.ofNat r i)

theorem degreeAt_mono {r : ℕ} {D : Fin r → ℕ} (hSort : Monotone D)
    {i j : ℕ} (hij : i ≤ j) (hj : j < r) : degreeAt D i ≤ degreeAt D j := by
  simp only [degreeAt, dite_eq_left (lt_of_le_of_lt hij hj), dite_eq_left hj]
  exact hSort hij

/-- The first-six sum used in the geometric degree test. -/
theorem firstSix_degreeAt_sum {s : ℕ} (D : Fin (4+(s+2)) → ℕ) :
    (∑ i ∈ range 6, degreeAt D i) =
      (∑ i : Fin 4, D (i.castAdd (s+2))) +
        D (Fin.natAdd 4 (0 : Fin (s+2))) + D (Fin.natAdd 4 (1 : Fin (s+2))) := by
  have h₄ : (∑ i ∈ range 4, degreeAt D i) = ∑ i : Fin 4, D (i.castAdd (s+2)) := by
    rw [← Fin.sum_univ_eq_sum_range]
    exact sum_congr rfl (fun i _ => degreeAt_fin D (i.castAdd (s+2)))
  have h₂ : (∑ i ∈ range 2, degreeAt D (4+i)) =
      D (Fin.natAdd 4 (0 : Fin (s+2))) + D (Fin.natAdd 4 (1 : Fin (s+2))) := by
    norm_num only [sum_range_succ, sum_range_zero, zero_add]
    exact congrArg₂ (· + ·) (degreeAt_fin D (Fin.natAdd 4 (0 : Fin (s+2))))
      (degreeAt_fin D (Fin.natAdd 4 (1 : Fin (s+2))))
  rw [show 6 = 4+2 by decide, sum_range_add, h₄, h₂, Nat.add_assoc]

/-- The version of Proposition 3.2 with the same finite tuple and first-six
sum as the geometric cutoff assembly. -/
theorem pfaffianCases_of_geometricRanges {s : ℕ} (D : Fin (4+(s+2)) → ℕ) {t : ℕ}
    (hSort : Monotone D) (hmin : ∀ i, 2 ≤ D i)
    (hsum : (∑ i : Fin 4, D (i.castAdd (s+2))) +
      D (Fin.natAdd 4 (0 : Fin (s+2))) + D (Fin.natAdd 4 (1 : Fin (s+2))) ≤ 3*t+4) :
    D 0 + D 1 + D 2 ≤ t + 3 ∨
      SignedPfaffianCase (4+(s+2)) t (degreeAt D) ∨
        (∃ k, PositivePfaffianCase (4+(s+2)) t k (degreeAt D)) ∨ PointRangeCase t (degreeAt D) := by
  have hS : (∑ i ∈ range 6, degreeAt D i) ≤ 3 * t + 4 := by rwa [firstSix_degreeAt_sum]
  rcases pfaffianCases (d := degreeAt D) (by omega : 6 ≤ 4+(s+2))
      (fun {_ _} hi hj => degreeAt_mono hSort hi hj)
      (fun i hi => by simpa only [degreeAt_fin D ⟨i,hi⟩] using hmin ⟨i,hi⟩) hS with h | h
  · left
    have h₀ : degreeAt D 0 = D 0 := degreeAt_fin D 0
    have h₁ : degreeAt D 1 = D 1 := degreeAt_fin D 1
    have h₂ : degreeAt D 2 = D 2 := degreeAt_ofNat D 2 (by omega)
    rwa [h₀, h₁, h₂] at h
  · exact Or.inr h

end FrobergFourMixed

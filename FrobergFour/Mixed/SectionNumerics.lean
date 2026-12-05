module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Rat.BigOperators
public import Mathlib.Data.Finset.Prod
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-! Hilbert-function estimates for the section of a complete intersection of two forms. -/

@[expose] public section

namespace FrobergFour.Mixed

open scoped BigOperators

/-- The Hilbert function on the common plane section, expressed in terms of its
first differences. -/
def planeSectionHilbert (e : ℕ → ℚ) (u : ℕ) : ℚ :=
  ∑ i ∈ Finset.range (u + 1), e i

/-- The Hilbert function before restriction to the plane. -/
def surfaceCIHilbert (e : ℕ → ℚ) (u : ℕ) : ℚ :=
  ∑ i ∈ Finset.range (u + 1), ((u : ℚ) + 1 - i) * e i

private theorem twice_centeredMoment (e : ℕ → ℚ) (u : ℕ) :
    2 * (∑ i ∈ Finset.range (u + 1), (2 * (i : ℚ) - u) * e i) =
      ∑ i ∈ Finset.range (u + 1), (2 * (i : ℚ) - u) * (e i - e (u - i)) := by
  let f : ℕ → ℚ := fun i => (2 * (i : ℚ) - u) * e i
  have hreflect :
      (∑ i ∈ Finset.range (u + 1), f (u - i)) = ∑ i ∈ Finset.range (u + 1), f i := by
    simpa using Finset.sum_range_reflect f (u + 1)
  calc
    _ = (∑ i ∈ Finset.range (u + 1), f i) +
        (∑ i ∈ Finset.range (u + 1), f (u - i)) := by rw [hreflect, two_mul]
    _ = _ := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i hi
      have hle : i ≤ u := by simpa using Finset.mem_range.mp hi
      dsimp [f]
      rw [Nat.cast_sub hle]
      ring

/-- The inequality of Lemma 5.2. The first differences increase toward the
center in the sense that `e i ≤ e j` whenever `i ≤ j ≤ ρ-i`. -/
theorem surface_ci_hilbert_bound {ρ u : ℕ} {e : ℕ → ℚ}
    (hu : u ≤ ρ) (hmono : ∀ i j, i ≤ j → i + j ≤ ρ → e i ≤ e j) :
    2 * surfaceCIHilbert e u ≤ ((u : ℚ) + 2) * planeSectionHilbert e u := by
  have hpaired :
      0 ≤ ∑ i ∈ Finset.range (u + 1), (2 * (i : ℚ) - u) * (e i - e (u - i)) := by
    apply Finset.sum_nonneg
    intro i hi
    have hiu := Finset.mem_range.mp hi
    by_cases hhalf : i ≤ u - i
    · have h₁ : 2 * (i : ℚ) - (u : ℚ) ≤ 0 := by
        have hnat : 2 * i ≤ u := by omega
        exact sub_nonpos.mpr (by exact_mod_cast hnat)
      have h₂ : e i - e (u - i) ≤ 0 :=
        sub_nonpos.mpr (hmono i (u - i) hhalf (by omega))
      exact mul_nonneg_of_nonpos_of_nonpos h₁ h₂
    · have h₁ : 0 ≤ 2 * (i : ℚ) - (u : ℚ) := by
        have hnat : u ≤ 2 * i := by omega
        exact sub_nonneg.mpr (by exact_mod_cast hnat)
      have h₂ : 0 ≤ e i - e (u - i) :=
        sub_nonneg.mpr (hmono (u - i) i (by omega) (by omega))
      exact mul_nonneg h₁ h₂
  have hmoment :
      0 ≤ ∑ i ∈ Finset.range (u + 1), (2 * (i : ℚ) - u) * e i := by
    rw [← twice_centeredMoment] at hpaired
    linarith only [hpaired]
  unfold surfaceCIHilbert planeSectionHilbert
  simp only [sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum] at hmoment ⊢
  linarith only [hmoment]

/-- The equality of Lemma 5.2, once the section has reached its length. -/
theorem surface_ci_hilbert_stable {ρ t : ℕ} {e : ℕ → ℚ} (ht : ρ ≤ t)
    (hsym : ∀ i ≤ ρ, e (ρ - i) = e i) (hsupp : ∀ i > ρ, e i = 0) :
    surfaceCIHilbert e t =
      (((t : ℚ) + 1) - (ρ : ℚ) / 2) * planeSectionHilbert e ρ := by
  have hmoment :
      2 * (∑ i ∈ Finset.range (ρ + 1), (2 * (i : ℚ) - ρ) * e i) = 0 := by
    rw [twice_centeredMoment]
    apply Finset.sum_eq_zero
    intro i hi
    rw [hsym i (by simpa using Finset.mem_range.mp hi), sub_self, mul_zero]
  have htruncate :
      (∑ i ∈ Finset.range (ρ + 1), ((t : ℚ) + 1 - i) * e i) =
        ∑ i ∈ Finset.range (t + 1), ((t : ℚ) + 1 - i) * e i := by
    apply Finset.sum_subset
    · intro i hi
      exact Finset.mem_range.mpr ((Finset.mem_range.mp hi).trans_le (by omega))
    · intro i _ hi
      rw [hsupp i (by simpa using hi), mul_zero]
  unfold surfaceCIHilbert planeSectionHilbert
  rw [← htruncate]
  simp only [sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum] at hmoment ⊢
  linarith only [hmoment]

/-- Socle degree of the Artinian reduction of the section. -/
def ciSectionSocle (a b : ℕ) : ℕ := a + b - 2

/-- First difference of the plane-section Hilbert function for degrees `a,b`. -/
def ciSectionDifference (a b i : ℕ) : ℕ :=
  min (min a b) (min (i + 1) (ciSectionSocle a b + 1 - i))

theorem ciSectionDifference_eq_card (a b i : ℕ) (ha : 0 < a) (hb : 0 < b) :
    ciSectionDifference a b i =
      ((Finset.range a ×ˢ Finset.range b).filter (fun uv => uv.1 + uv.2 = i)).card := by
  have hcount :
      ((Finset.range a ×ˢ Finset.range b).filter (fun uv => uv.1 + uv.2 = i)).card =
        (Finset.Ico (i + 1 - b) (min a (i + 1))).card := by
    apply Finset.card_bij (fun uv _ => uv.1)
    · intro uv huv
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at huv
      simp only [Finset.mem_Ico, lt_min_iff]
      omega
    · intro uv huv xy hxy hsame
      simp only [Finset.mem_filter] at huv hxy
      apply Prod.ext hsame
      omega
    · intro u hu
      simp only [Finset.mem_Ico, lt_min_iff] at hu
      refine ⟨(u, i - u), ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
      omega
  rw [hcount, Nat.card_Ico]
  unfold ciSectionDifference ciSectionSocle
  omega

theorem ciSectionDifference_symm {a b i : ℕ} (hi : i ≤ ciSectionSocle a b) :
    ciSectionDifference a b (ciSectionSocle a b - i) = ciSectionDifference a b i := by
  unfold ciSectionDifference
  rw [min_comm (i + 1)]
  congr 2 <;> omega

theorem ciSectionDifference_center_mono {a b i j : ℕ}
    (hij : i ≤ j) (hhalf : i + j ≤ ciSectionSocle a b) :
    ciSectionDifference a b i ≤ ciSectionDifference a b j := by
  unfold ciSectionDifference
  exact min_le_min le_rfl ((min_le_left _ _).trans (le_min (by omega) (by omega)))

theorem ciSectionDifference_vanishes {a b i : ℕ} (hi : ciSectionSocle a b < i) :
    ciSectionDifference a b i = 0 := by
  have ht : ciSectionSocle a b + 1 - i = 0 := by omega
  simp [ciSectionDifference, ht]

theorem ci_section_length {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    planeSectionHilbert (fun i => ciSectionDifference a b i) (ciSectionSocle a b) =
      (a : ℚ) * b := by
  let s := Finset.range a ×ˢ Finset.range b
  have hmaps : (s : Set (ℕ × ℕ)).MapsTo (fun uv => uv.1 + uv.2)
      (Finset.range (ciSectionSocle a b + 1) : Set ℕ) := by
    intro uv huv
    simp only [s, Finset.mem_coe, Finset.mem_product, Finset.mem_range] at huv ⊢
    unfold ciSectionSocle
    omega
  have h := Finset.card_eq_sum_card_fiberwise hmaps
  simp only [s, Finset.card_product, Finset.card_range, ← ciSectionDifference_eq_card _ _ _ ha hb] at h
  unfold planeSectionHilbert
  simpa only [Nat.cast_sum, Nat.cast_mul] using congrArg (fun n : ℕ => (n : ℚ)) h.symm

theorem ci_section_hilbert_stable {a b t : ℕ} (ha : 0 < a) (hb : 0 < b)
    (ht : ciSectionSocle a b ≤ t) :
    planeSectionHilbert (fun i => ciSectionDifference a b i) t = (a : ℚ) * b := by
  rw [← ci_section_length ha hb]
  unfold planeSectionHilbert
  symm
  apply Finset.sum_subset
  · intro i hi
    exact Finset.mem_range.mpr ((Finset.mem_range.mp hi).trans_le (by omega))
  · intro i _ hi
    change (ciSectionDifference a b i : ℚ) = 0
    rw [ciSectionDifference_vanishes (by simpa using hi), Nat.cast_zero]

/-- The Hilbert function of a two-equation section has no linear constraints
when both equations have degrees at least two. -/
theorem ci_section_hilbert_one {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) :
    planeSectionHilbert (fun i => ciSectionDifference a b i) 1 = 3 := by
  have h0 : ciSectionDifference a b 0 = 1 := by unfold ciSectionDifference ciSectionSocle; omega
  have h1 : ciSectionDifference a b 1 = 2 := by unfold ciSectionDifference ciSectionSocle; omega
  norm_num [planeSectionHilbert, Finset.sum_range_succ, h0, h1]

/-- The two estimates of Lemma 5.2 with the complete-intersection dimensions. -/
theorem ci_section_hilbert_moments {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    (∀ u ≤ ciSectionSocle a b,
      2 * surfaceCIHilbert (fun i => ciSectionDifference a b i) u ≤
        ((u : ℚ) + 2) * planeSectionHilbert (fun i => ciSectionDifference a b i) u) ∧
    (∀ t ≥ ciSectionSocle a b,
      surfaceCIHilbert (fun i => ciSectionDifference a b i) t =
        (a : ℚ) * b * ((t : ℚ) + 1 - (ciSectionSocle a b : ℚ) / 2)) := by
  constructor
  · intro u hu
    apply surface_ci_hilbert_bound hu
    intro i j hij hhalf
    exact_mod_cast ciSectionDifference_center_mono hij hhalf
  · intro t ht
    rw [surface_ci_hilbert_stable ht
      (fun i hi => by rw [ciSectionDifference_symm hi])
      (fun i hi => by rw [ciSectionDifference_vanishes hi, Nat.cast_zero])]
    rw [ci_section_length ha hb, mul_comm]

private theorem ciSectionDifference_normalized {a b i j : ℕ} (hij : i ≤ j) :
    ((i : ℚ) + 1) * ciSectionDifference a b j ≤
      ((j : ℚ) + 1) * ciSectionDifference a b i := by
  let E : ℚ := ciSectionDifference a b j
  let D (v : ℕ) : ℚ := (ciSectionSocle a b + 1 - v : ℕ)
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hi : 0 ≤ (i : ℚ) + 1 := by positivity
  have hj : 0 ≤ (j : ℚ) + 1 := by positivity
  have hiQ : (i : ℚ) + 1 ≤ (j : ℚ) + 1 := by exact_mod_cast Nat.succ_le_succ hij
  have hEmin : E ≤ (min a b : ℕ) := by
    dsimp [E, ciSectionDifference]
    exact_mod_cast min_le_left _ _
  have hEfirst : E ≤ (j : ℚ) + 1 := by
    have hnat : ciSectionDifference a b j ≤ j + 1 :=
      (min_le_right _ _).trans (min_le_left _ _)
    dsimp [E]
    exact_mod_cast hnat
  have hD : E ≤ D i := by
    have hnat : ciSectionDifference a b j ≤ ciSectionSocle a b + 1 - i :=
      ((min_le_right _ _).trans (min_le_right _ _)).trans (Nat.sub_le_sub_left hij _)
    dsimp [E, D]
    exact_mod_cast hnat
  change ((i : ℚ) + 1) * E ≤ _
  unfold ciSectionDifference
  simp only [Nat.cast_min, Nat.cast_add, Nat.cast_one]
  rw [mul_min_of_nonneg _ _ hj]
  apply le_min
  · rw [Nat.cast_min] at hEmin
    exact (mul_le_mul_of_nonneg_right hiQ hE).trans (mul_le_mul_of_nonneg_left hEmin hj)
  · rw [mul_min_of_nonneg _ _ hj]
    apply le_min
    · simpa only [mul_comm] using mul_le_mul_of_nonneg_left hEfirst hi
    · exact (mul_le_mul_of_nonneg_right hiQ hE).trans (mul_le_mul_of_nonneg_left hD hj)

/-- The adjacent-degree ratio bound from Lemma A.1 in the plane
complete-intersection case used in Section 5. -/
theorem ci_section_previous_ratio {a b v : ℕ} (hv : 1 ≤ v) :
    (v : ℚ) * planeSectionHilbert (fun i => ciSectionDifference a b i) v ≤
      ((v : ℚ) + 2) * planeSectionHilbert (fun i => ciSectionDifference a b i) (v - 1) := by
  let e (i : ℕ) : ℚ := ciSectionDifference a b i
  let S : ℚ := ∑ i ∈ Finset.range v, e i
  have hle :
      (∑ i ∈ Finset.range v, ((i : ℚ) + 1)) * e v ≤ ((v : ℚ) + 1) * S := by
    dsimp [S]
    rw [Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_le_sum (fun i hi => ciSectionDifference_normalized (Finset.mem_range.mp hi).le)
  have hgauss : 2 * (∑ i ∈ Finset.range v, ((i : ℚ) + 1)) = (v : ℚ) * ((v : ℚ) + 1) := by
    have hg := congrArg (fun n : ℕ => (n : ℚ)) (Finset.sum_range_id_mul_two v)
    simp only [Nat.cast_sum, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub hv, Nat.cast_one] at hg
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      mul_one]
    nlinarith only [hg]
  have hb : (v : ℚ) * e v ≤ 2 * S := by
    apply le_of_mul_le_mul_left _ (show 0 < (v : ℚ) + 1 by positivity)
    have hge := congrArg (fun x : ℚ => x * e v) hgauss
    nlinarith only [hle, hge]
  change (v : ℚ) * planeSectionHilbert e v ≤ _ * planeSectionHilbert e (v - 1)
  have hv' : v - 1 + 1 = v := by omega
  unfold planeSectionHilbert
  rw [Finset.sum_range_succ, hv']
  change (v : ℚ) * (S + e v) ≤ ((v : ℚ) + 2) * S
  linarith only [hb]

/-- The estimate for the preceding residual dimension in the two-equation case.
The second retained equation supplies the extra condition when `y = 1`. -/
theorem plane_section_previous_defect_bound {a b y : ℕ} {z z' : ℚ}
    (ha : 2 ≤ a) (hb : 2 ≤ b) (hy : 1 ≤ y)
    (hz : z ≤ planeSectionHilbert (fun j => ciSectionDifference a b j) y)
    (hprev : z' ≤ (a : ℚ) * b -
      planeSectionHilbert (fun j => ciSectionDifference a b j) (y - 1))
    (hprev₁ : y = 1 → z' ≤ (a : ℚ) * b - 2) :
    ((y : ℚ) + 2) * z' ≤ ((y : ℚ) + 2) * ((a : ℚ) * b) - 2 * z := by
  by_cases hy₁ : y = 1
  · have h₁ := hprev₁ hy₁
    subst y
    rw [ci_section_hilbert_one ha hb] at hz
    norm_num
    linarith only [h₁, hz]
  · let p := planeSectionHilbert (fun j => (ciSectionDifference a b j : ℚ))
    have hy₂ : (2 : ℚ) ≤ y := by exact_mod_cast (show 2 ≤ y by omega)
    have hp : 0 ≤ p y := by
      unfold p planeSectionHilbert
      exact Finset.sum_nonneg (fun _ _ => by positivity)
    have h₂ := mul_le_mul_of_nonneg_right hy₂ hp
    have h₃ := ci_section_previous_ratio (a := a) (b := b) hy
    have h₄ := mul_le_mul_of_nonneg_left hprev (show 0 ≤ (y : ℚ) + 2 by positivity)
    change (2 : ℚ) * p y ≤ (y : ℚ) * p y at h₂
    change (y : ℚ) * p y ≤ ((y : ℚ) + 2) * p (y - 1) at h₃
    change z ≤ p y at hz
    change ((y : ℚ) + 2) * z' ≤ ((y : ℚ) + 2) * ((a : ℚ) * b - p (y - 1)) at h₄
    nlinarith only [h₂, h₃, h₄, hz]

private theorem plane_section_excess_of_volume {a b t y n : ℕ} {ys : ℕ → ℕ} {z z' : ℚ}
    (hy : ∀ i < n, ys i ≤ y) (hρ : y ≤ ciSectionSocle a b)
    (hV : surfaceCIHilbert (fun i => ciSectionDifference a b i) t -
      (∑ i ∈ Finset.range n, surfaceCIHilbert (fun j => ciSectionDifference a b j) (ys i)) < z)
    (hvol : ((y : ℚ) + 2) * ((a : ℚ) * b + z') ≤
      2 * (surfaceCIHilbert (fun i => ciSectionDifference a b i) t - z)) :
    (a : ℚ) * b + z' <
      ∑ i ∈ Finset.range n, planeSectionHilbert (fun j => ciSectionDifference a b j) (ys i) := by
  let e (i : ℕ) : ℚ := ciSectionDifference a b i
  have hmono : ∀ i j, i ≤ j → i + j ≤ ciSectionSocle a b → e i ≤ e j := by
    intro i j hij hhalf
    dsimp [e]
    exact_mod_cast ciSectionDifference_center_mono hij hhalf
  have hnonneg (u : ℕ) : 0 ≤ planeSectionHilbert e u := by
    apply Finset.sum_nonneg
    intro i _
    dsimp [e]
    positivity
  have hsum :
      2 * (∑ i ∈ Finset.range n, surfaceCIHilbert e (ys i)) ≤
        ((y : ℚ) + 2) * (∑ i ∈ Finset.range n, planeSectionHilbert e (ys i)) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    have hiN := hy i (Finset.mem_range.mp hi)
    have hiQ : (ys i : ℚ) + 2 ≤ (y : ℚ) + 2 := by exact_mod_cast Nat.add_le_add_right hiN 2
    exact (surface_ci_hilbert_bound (hiN.trans hρ) hmono).trans
      (mul_le_mul_of_nonneg_right hiQ (hnonneg _))
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ (y : ℚ) + 2 by positivity)
  change ((y : ℚ) + 2) * ((a : ℚ) * b + z') <
    ((y : ℚ) + 2) * (∑ i ∈ Finset.range n, planeSectionHilbert e (ys i))
  change surfaceCIHilbert e t - (∑ i ∈ Finset.range n, surfaceCIHilbert e (ys i)) < z at hV
  change ((y : ℚ) + 2) * ((a : ℚ) * b + z') ≤ 2 * (surfaceCIHilbert e t - z) at hvol
  linarith only [hsum, hV, hvol]

/-- The numerical condition for plane deformation in the two-equation case of Lemma 5.1. -/
theorem plane_section_excess {a b t y n : ℕ} {ys : ℕ → ℕ} {z z' : ℚ}
    (ha : 0 < a) (hb : 0 < b) (ht : ciSectionSocle a b ≤ t)
    (hy : ∀ i < n, ys i ≤ y) (hρ : y ≤ ciSectionSocle a b)
    (hty : 2 * y + ciSectionSocle a b + 2 ≤ 2 * t)
    (hz' : ((y : ℚ) + 2) * z' ≤ ((y : ℚ) + 2) * ((a : ℚ) * b) - 2 * z)
    (hV : surfaceCIHilbert (fun i => ciSectionDifference a b i) t -
      (∑ i ∈ Finset.range n, surfaceCIHilbert (fun j => ciSectionDifference a b j) (ys i)) < z) :
    (a : ℚ) * b + z' <
      ∑ i ∈ Finset.range n, planeSectionHilbert (fun j => ciSectionDifference a b j) (ys i) := by
  apply plane_section_excess_of_volume hy hρ hV
  rw [(ci_section_hilbert_moments ha hb).2 t ht]
  have htyQ : 2 * (y : ℚ) + (ciSectionSocle a b : ℚ) + 2 ≤ 2 * (t : ℚ) := by exact_mod_cast hty
  have hscaled := mul_le_mul_of_nonneg_left htyQ (show 0 ≤ (a : ℚ) * b by positivity)
  nlinarith only [hscaled, hz']

/-- The plane-deformation numerical condition in the exceptional midpoint range. -/
theorem plane_section_exception_excess {a b t y n : ℕ} {ys : ℕ → ℕ}
    (ha : 0 < a) (hb : 0 < b) (ht : ciSectionSocle a b ≤ t)
    (hy : ∀ i < n, ys i ≤ y) (hρ : y ≤ ciSectionSocle a b)
    (hty : 2 * (y + 2) + ciSectionSocle a b ≤ 2 * t)
    (hV : surfaceCIHilbert (fun i => ciSectionDifference a b i) t -
      (∑ i ∈ Finset.range n, surfaceCIHilbert (fun j => ciSectionDifference a b j) (ys i)) <
        (a : ℚ) * b) :
    2 * ((a : ℚ) * b) <
      ∑ i ∈ Finset.range n, planeSectionHilbert (fun j => ciSectionDifference a b j) (ys i) := by
  rw [two_mul]
  apply plane_section_excess_of_volume hy hρ hV
  rw [(ci_section_hilbert_moments ha hb).2 t ht]
  have htyQ : 2 * ((y : ℚ) + 2) + (ciSectionSocle a b : ℚ) ≤ 2 * (t : ℚ) := by exact_mod_cast hty
  have hscaled := mul_le_mul_of_nonneg_left htyQ (show 0 ≤ (a : ℚ) * b by positivity)
  nlinarith only [hscaled]

end FrobergFour.Mixed

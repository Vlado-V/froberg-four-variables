module

public import FrobergFour.Mixed.PfaffianGeometryExact
public import FrobergFour.Mixed.PfaffianResidueRank
public import FrobergFour.Mixed.ResiduePairing
public import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Tactic.Ring

/-! # Residue symmetry of weighted Pfaffian point schemes -/

@[expose] public section

namespace FrobergFour.Mixed

open scoped BigOperators

/-- Six times the degreewise polynomial dimension in four variables,
extended by zero in negative degrees. -/
def sixQuaternaryHilbert (v : ℤ) : ℤ := max (v + 1) 0 * max (v + 2) 0 * max (v + 3) 0

private def cubicHilbert (v : ℤ) : ℤ := (v + 1) * (v + 2) * (v + 3)

private theorem sixQuaternaryHilbert_of_neg {v : ℤ} (hv : v < 0) : sixQuaternaryHilbert v = 0 := by
  simp [sixQuaternaryHilbert, max_eq_right (by omega : v + 1 ≤ 0)]

private theorem sixQuaternaryHilbert_reflect (v : ℤ) :
    sixQuaternaryHilbert v - sixQuaternaryHilbert (-4 - v) = cubicHilbert v := by
  by_cases hv : 0 ≤ v
  · rw [sixQuaternaryHilbert_of_neg (by omega : -4 - v < 0)]
    simp [sixQuaternaryHilbert, cubicHilbert, max_eq_left (by omega : 0 ≤ v + 1),
      max_eq_left (by omega : 0 ≤ v + 2), max_eq_left (by omega : 0 ≤ v + 3)]
  by_cases hw : v ≤ -4
  · rw [sixQuaternaryHilbert_of_neg (by omega : v < 0)]
    unfold sixQuaternaryHilbert cubicHilbert
    rw [max_eq_left (by omega : 0 ≤ -4 - v + 1), max_eq_left (by omega : 0 ≤ -4 - v + 2),
      max_eq_left (by omega : 0 ≤ -4 - v + 3)]
    ring
  rw [sixQuaternaryHilbert_of_neg (by omega : v < 0), sixQuaternaryHilbert_of_neg (by omega : -4 - v < 0)]
  have hv' : v = -1 ∨ v = -2 ∨ v = -3 := by omega
  rcases hv' with rfl | rfl | rfl <;> norm_num [cubicHilbert]

/-- Six times the signed Hilbert function of the self-dual Pfaffian resolution. -/
def sixPfaffianPointHilbert {ι : Type*} [Fintype ι] (θ : ℤ) (e : ι → ℤ) (v : ℤ) : ℤ :=
  sixQuaternaryHilbert v - sixQuaternaryHilbert (v - θ) -
    ∑ i, (sixQuaternaryHilbert (v - e i) - sixQuaternaryHilbert (v - (θ - e i)))

private theorem reflected_profile (θ v : ℤ) {ι : Type*} [Fintype ι] (e : ι → ℤ) :
    sixPfaffianPointHilbert θ e v + sixPfaffianPointHilbert θ e (θ - 4 - v) =
      cubicHilbert v - cubicHilbert (v - θ) -
        ∑ i, (cubicHilbert (v - e i) - cubicHilbert (v - (θ - e i))) := by
  have hreflect (a : ℤ) :
      sixQuaternaryHilbert (v - a) - sixQuaternaryHilbert (θ - 4 - v - (θ - a)) = cubicHilbert (v - a) :=
    (by
      have he : θ - 4 - v - (θ - a) = -4 - (v - a) := by omega
      rw [he, sixQuaternaryHilbert_reflect])
  have hsum :
      (∑ i, (sixQuaternaryHilbert (v - e i) - sixQuaternaryHilbert (v - (θ - e i)))) +
      (∑ i, (sixQuaternaryHilbert (θ - 4 - v - e i) - sixQuaternaryHilbert (θ - 4 - v - (θ - e i)))) =
        ∑ i, (cubicHilbert (v - e i) - cubicHilbert (v - (θ - e i))) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    have h1 := hreflect (e i)
    have h2 := hreflect (θ - e i)
    rw [show θ - (θ - e i) = e i by omega] at h2
    omega
  have h0 := hreflect 0
  have hθ := hreflect θ
  rw [sub_zero, sub_zero] at h0
  rw [sub_self, sub_zero] at hθ
  unfold sixPfaffianPointHilbert
  omega

private theorem cubic_difference_vary (θ a v : ℤ) :
    cubicHilbert (v - a) - cubicHilbert (v - (θ - a)) =
      cubicHilbert (-a) - cubicHilbert (-(θ - a)) +
        (θ - 2 * a) * (3 * v ^ 2 + (12 - 3 * θ) * v) := by
  unfold cubicHilbert
  ring

/-- The two complementary filtration dimensions have constant sum. The
single weight identity is the balance of shifts in the Pfaffian resolution. -/
theorem sixPfaffianPointHilbert_complement_constant {ι : Type*} [Fintype ι]
    (θ : ℤ) (e : ι → ℤ) (hbalance : (∑ i, (θ - 2 * e i)) = θ) (v : ℤ) :
    sixPfaffianPointHilbert θ e v + sixPfaffianPointHilbert θ e (θ - 4 - v) =
      sixPfaffianPointHilbert θ e (θ - 3) + sixPfaffianPointHilbert θ e (-1) := by
  have hconst (v : ℤ) : sixPfaffianPointHilbert θ e v + sixPfaffianPointHilbert θ e (θ - 4 - v) =
      cubicHilbert 0 - cubicHilbert (-θ) - ∑ i, (cubicHilbert (-e i) - cubicHilbert (-(θ - e i))) := by
    rw [reflected_profile]
    have h0 := cubic_difference_vary θ 0 v
    simp only [sub_zero, neg_zero, mul_zero] at h0
    rw [h0]
    have hsum : (∑ i, (cubicHilbert (v - e i) - cubicHilbert (v - (θ - e i)))) =
        ∑ i, (cubicHilbert (-e i) - cubicHilbert (-(θ - e i)) +
          (θ - 2 * e i) * (3 * v ^ 2 + (12 - 3 * θ) * v)) :=
      Finset.sum_congr rfl fun i _ => cubic_difference_vary θ (e i) v
    rw [hsum, Finset.sum_add_distrib, ← Finset.sum_mul, hbalance]
    ring
  have h := hconst (θ - 3)
  rw [show θ - 4 - (θ - 3) = -1 by omega] at h
  exact (hconst v).trans h.symm

theorem sixPfaffianPointHilbert_neg {ι : Type*} [Fintype ι] {θ v : ℤ} (e : ι → ℤ)
    (hv : v < 0) (he₁ : ∀ i, 0 ≤ e i) (he₂ : ∀ i, e i ≤ θ) (hθ : 0 ≤ θ) :
    sixPfaffianPointHilbert θ e v = 0 := by
  unfold sixPfaffianPointHilbert
  simp only [sixQuaternaryHilbert_of_neg hv,
    sixQuaternaryHilbert_of_neg (by omega : v - θ < 0), sub_self, zero_sub, neg_eq_zero]
  apply Finset.sum_eq_zero
  intro i _
  have ha := he₁ i
  have hb := he₂ i
  rw [sixQuaternaryHilbert_of_neg (by omega : v - e i < 0),
    sixQuaternaryHilbert_of_neg (by omega : v - (θ - e i) < 0), sub_self]

theorem sixPfaffianPointHilbert_zero {ι : Type*} [Fintype ι] {θ : ℤ} (e : ι → ℤ)
    (he₁ : ∀ i, 0 < e i) (he₂ : ∀ i, e i < θ) (hθ : 0 < θ) :
    sixPfaffianPointHilbert θ e 0 = 6 := by
  unfold sixPfaffianPointHilbert
  rw [sixQuaternaryHilbert_of_neg (by omega : (0 : ℤ) - θ < 0), sub_zero]
  have hz : (∑ i, (sixQuaternaryHilbert (0 - e i) - sixQuaternaryHilbert (0 - (θ - e i)))) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    have ha := he₁ i
    have hb := he₂ i
    rw [sixQuaternaryHilbert_of_neg (by omega : 0 - e i < 0),
      sixQuaternaryHilbert_of_neg (by omega : 0 - (θ - e i) < 0), sub_self]
  rw [hz, sub_zero]
  norm_num [sixQuaternaryHilbert]

theorem sixPfaffianPointHilbert_complement {ι : Type*} [Fintype ι]
    (θ : ℤ) (e : ι → ℤ) (hbalance : (∑ i, (θ - 2 * e i)) = θ)
    (he₁ : ∀ i, 0 ≤ e i) (he₂ : ∀ i, e i ≤ θ) (hθ : 0 ≤ θ) (v : ℤ) :
    sixPfaffianPointHilbert θ e v + sixPfaffianPointHilbert θ e (θ - 4 - v) =
      sixPfaffianPointHilbert θ e (θ - 3) := by
  simpa only [sixPfaffianPointHilbert_neg e (by omega : (-1 : ℤ) < 0) he₁ he₂ hθ,
    add_zero] using sixPfaffianPointHilbert_complement_constant θ e hbalance v

theorem sixPfaffianPointHilbert_stable {ι : Type*} [Fintype ι]
    (θ : ℤ) (e : ι → ℤ) (hbalance : (∑ i, (θ - 2 * e i)) = θ)
    (he₁ : ∀ i, 0 ≤ e i) (he₂ : ∀ i, e i ≤ θ) (hθ : 0 ≤ θ)
    (v : ℤ) (hv : θ - 3 ≤ v) :
    sixPfaffianPointHilbert θ e v = sixPfaffianPointHilbert θ e (θ - 3) := by
  have hc := sixPfaffianPointHilbert_complement θ e hbalance he₁ he₂ hθ v
  rw [sixPfaffianPointHilbert_neg e (by omega : θ - 4 - v < 0) he₁ he₂ hθ, add_zero] at hc
  exact hc

theorem sixPfaffianPointHilbert_last_increment {ι : Type*} [Fintype ι]
    (θ : ℤ) (e : ι → ℤ) (hbalance : (∑ i, (θ - 2 * e i)) = θ)
    (he₁ : ∀ i, 0 < e i) (he₂ : ∀ i, e i < θ) (hθ : 0 < θ) :
    sixPfaffianPointHilbert θ e (θ - 4) + 6 = sixPfaffianPointHilbert θ e (θ - 3) := by
  have hc := sixPfaffianPointHilbert_complement θ e hbalance
    (fun i => (he₁ i).le) (fun i => (he₂ i).le) hθ.le (θ - 4)
  rw [sub_self, sixPfaffianPointHilbert_zero e he₁ he₂ hθ] at hc
  exact hc

private theorem six_choose_three (q : ℕ) :
    (6 : ℤ) * ((q + 3).choose q : ℤ) = sixQuaternaryHilbert q := by
  rw [Nat.choose_symm_add]
  have hd : (q + 3).descFactorial 3 = (q + 3) * (q + 2) * (q + 1) := by
    simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, mul_one]
    rw [show q + 3 - 2 = q + 1 by omega, show q + 3 - 1 = q + 2 by omega]
    simp only [Nat.sub_zero]
    ring
  rw [Nat.descFactorial_eq_factorial_mul_choose, show Nat.factorial 3 = 6 by decide] at hd
  have hz : (6 : ℤ) * ((q + 3).choose 3 : ℤ) =
      ((q : ℤ) + 3) * ((q : ℤ) + 2) * ((q : ℤ) + 1) := by exact_mod_cast hd
  rw [hz]
  have hq : (0 : ℤ) ≤ q := Int.natCast_nonneg q
  simp only [sixQuaternaryHilbert, max_eq_left (by omega : 0 ≤ (q : ℤ) + 1),
    max_eq_left (by omega : 0 ≤ (q : ℤ) + 2), max_eq_left (by omega : 0 ≤ (q : ℤ) + 3)]
  ring

open FrobergFourMixed FrobergFour.Pfaffian FrobergFour.PfaffianResolution
open Matrix Module MvPolynomial RingTheory.Sequence

private theorem six_finrank_multipliers (K : Type*) [Field K] (a q : ℕ) :
    (6 : ℤ) * (finrank K (Multipliers K 4 a q) : ℤ) = sixQuaternaryHilbert ((q : ℤ) - a) := by
  rw [finrank_multipliers]
  by_cases h : a ≤ q
  · rw [ite_eq_left h, ← Int.ofNat_sub h, show 4 + (q - a) - 1 = (q - a) + 3 by omega]
    exact six_choose_three (q - a)
  · rw [ite_eq_right h, Nat.cast_zero, mul_zero, sixQuaternaryHilbert_of_neg (by omega)]

/-- The degreewise dimension of the weighted Pfaffian quotient is given by
the signed profile, including the zero contribution of negative shifts. -/
theorem weightedPfaffian_hilbert_six {K : Type*} [Field K] [CharZero K] {d : ℕ}
    (B : Matrix (OddIndex d) (OddIndex d) (Poly K 4))
    (hB : ∀ i j, B i j = -B j i) (e : OddIndex d → ℕ) (θ q : ℕ)
    (hθ : ∀ i, e i ≤ θ)
    (hp : ∀ i, (signedMaximalPfaffians (Poly K 4) d B i).IsHomogeneous (e i))
    (hM : MatrixHasShifts B e (fun i => θ - e i))
    {x y z : Poly K 4} (hreg : IsWeaklyRegular (Poly K 4) [x, y, z])
    (hx : x ∈ maximalPfaffianIdeal (Poly K 4) d B)
    (hy : y ∈ maximalPfaffianIdeal (Poly K 4) d B)
    (hz : z ∈ maximalPfaffianIdeal (Poly K 4) d B) :
    (6 : ℤ) * (hilbertFunction K 4 (maximalPfaffianIdeal (Poly K 4) d B) q : ℤ) =
      sixPfaffianPointHilbert θ (fun i => (e i : ℤ)) q := by
  have hnat := weightedPfaffian_hilbert B hB e θ q hθ hp hM hreg hx hy hz
  have hcast :
      (hilbertFunction K 4 (maximalPfaffianIdeal (Poly K 4) d B) q : ℤ) +
        finrank K (ShiftedForms K 4 e q) + finrank K (Multipliers K 4 θ q) =
        ((q + 3).choose q : ℤ) + finrank K (ShiftedForms K 4 (fun i => θ - e i) q) := by
    exact_mod_cast (by
      rwa [show q + 3 = 4 + q - 1 by omega] : hilbertFunction K 4
      (maximalPfaffianIdeal (Poly K 4) d B) q + finrank K (ShiftedForms K 4 e q) +
      finrank K (Multipliers K 4 θ q) = (q + 3).choose q +
      finrank K (ShiftedForms K 4 (fun i => θ - e i) q))
  have hshift (a : OddIndex d → ℕ) :
      (6 : ℤ) * (finrank K (ShiftedForms K 4 a q) : ℤ) =
        ∑ i, sixQuaternaryHilbert ((q : ℤ) - a i) := by
    rw [show finrank K (ShiftedForms K 4 a q) = ∑ i, finrank K (Multipliers K 4 (a i) q)
      from Module.finrank_pi_fintype K, Nat.cast_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => six_finrank_multipliers K (a i) q
  have hscaled := congrArg (fun z : ℤ => 6 * z) hcast
  simp only [mul_add, six_choose_three, hshift, six_finrank_multipliers, Int.ofNat_sub (hθ _)] at hscaled
  rw [sixPfaffianPointHilbert, Finset.sum_sub_distrib]
  omega

end FrobergFour.Mixed

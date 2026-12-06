module

public import FrobergFour.Mixed.RankThreeShifts
public import FrobergFour.Mixed.RankThreePrefixPositivity
public import FrobergFour.Mixed.RankThreePrefixCoefficient
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-! Lemma 4.2: choice of line-bundle twists at the two critical degrees. -/

@[expose] public section

noncomputable section

namespace FrobergFourMixed.RankThree

open Finset
open scoped BigOperators

/-- The proposed bundle has (h+c) columns and (h+c-3) rows. Under the
cutoff and positive quotient assumptions, the twists meet (4.1). -/
theorem shifts_at_cutoff {r h t : ℕ} (d : ℕ → ℕ) (hr : 4 ≤ r)
    (hcut : IsCutoffTest hr (fun i : Fin r => d i) t)
    (hd : ∀ i < r, 2 ≤ d i)
    (hord : ∀ ⦃i j⦄, i ≤ j → j < r → d i ≤ d j)
    (hbelow : ∀ i < r, d i < t)
    (hnz : 0 < genericHilbertFunction 4 (fun i : Fin r => d i) t)
    (hind : ∀ m (e : Fin m → ℕ), (∀ i, 0 < e i) →
      (∑ i, e i) < (∑ i : Fin r, d i) →
      ∀ v, genericHilbertFunction 4 e v = predictedHilbertFunction 4 e v)
    (hpos : 1 ≤ h) (hle : h ≤ r)
    (hlo : ∀ i < h, d i ≤ (t+1)/2)
    (hthree : t+3 < d 0 + d 1 + d 2)
    (hcase : lowWeight d h ((t+1)/2+1) < (t+1)/2+1 ∨ 4 ≤ h) :
    Shifts d h t := by
  have hd' (i) (hi : i < r) : 0 < d i := by have := hd i hi; omega
  have ht : 0 < t := by have := hbelow 0 (by omega); omega
  by_cases hK : lowWeight d h ((t+1)/2+1) < (t+1)/2+1
  · exact shifts_of_lowWeight hpos (fun i hi => hd i (lt_of_lt_of_le hi hle)) hlo hK
  have hfour : 4 ≤ h := hcase.resolve_left hK
  have hfive (hh : 5 ≤ h) : 2*t+5 ≤ ∑ i ∈ range 5, d i :=
    five_degree_bound d (by omega) hd' (hbelow 4 (by omega)).le hnz
  refine shifts_of_highWeight hfour hlo hthree (le_of_not_gt hK)
    (fun he => hfive (by omega)) ?_
  intro hsix
  let L : ℤ := (t : ℤ)+1
  let a (i : ℕ) : ℤ := L - 2 * (d i : ℤ)
  have hL : 0 < L := by dsimp [L]; omega
  have ha (i) (hi : i < h) : 0 ≤ a i := by
    have h := hlo i hi
    dsimp [a, L]
    omega
  have hmono ⦃i j : ℕ⦄ (hij : i ≤ j) (hj : j < h) : a j ≤ a i := by
    have h := hord hij (lt_of_lt_of_le hj hle)
    dsimp [a]
    omega
  have ha0 : a 0 < L := by have := hd 0 (by omega); dsimp [a]; omega
  have haSum (m : ℕ) :
      (∑ i ∈ range m, a i) = (m : ℤ)*L - 2*((∑ i ∈ range m, d i : ℕ) : ℤ) := by
    simp only [a, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, ← Finset.mul_sum,
      Nat.cast_sum]
  have ha5 : (∑ i ∈ range 5, a i) < L := by
    rw [haSum]
    have h := hfive (by omega)
    dsimp [L]
    omega
  have hpositive (m : ℕ) (hm6 : 6 ≤ m) (hmh : m ≤ h) :
      0 < signedPrefix L a m := by
    have h := prefixCoefficient_cubic (fun i : Fin m => d i) ht
      (by
        intro i
        have h := hlo i (lt_of_lt_of_le i.isLt hmh)
        omega)
      (by
        intro i j k hij hjk
        have hi : d 0 ≤ d i := hord (Nat.zero_le _) (lt_of_lt_of_le i.isLt (hmh.trans hle))
        have hj : d 1 ≤ d j := hord (by omega) (lt_of_lt_of_le j.isLt (hmh.trans hle))
        have hk : d 2 ≤ d k := hord (by omega) (lt_of_lt_of_le k.isLt (hmh.trans hle))
        omega) (by omega)
    have h' := prefix_prediction_pos d hr ht hcut hd' hnz hind m (hmh.trans hle)
    dsimp only at h
    change 48 * predictionCoefficient 4 (fun i : Fin m => d i) (t-1) =
      (5-(m:ℤ))*(L^3 - ∑ i : Fin m, a i ^ 3) -
        ((∑ i : Fin m, a i)-L)*(3*(L^2 - ∑ i : Fin m, a i ^ 2)+4*((m:ℤ)-2)) at h
    rw [Fin.sum_univ_eq_sum_range (fun i => a i ^ 3) m,
      Fin.sum_univ_eq_sum_range a m, Fin.sum_univ_eq_sum_range (fun i => a i ^ 2) m] at h
    change 48 * predictionCoefficient 4 (fun i : Fin m => d i) (t-1) =
      signedPrefix L a m at h
    omega
  have hsmall := lowDegreeSum_lt_of_signedPrefix a hL (by omega : 5 ≤ h) ha hmono ha0 ha5 hpositive
  rw [haSum] at hsmall
  have haux : (h:ℤ)*L = ((h-1 : ℕ) : ℤ)*L + L := by
    have he : (h:ℤ) = ((h-1 : ℕ) : ℤ) + 1 := by omega
    calc
      _ = (((h-1 : ℕ) : ℤ)+1)*L := congrArg (·*L) he
      _ = _ := by rw [add_mul, one_mul]
  have haux' : (((h-1)*(t+1) : ℕ) : ℤ) = ((h-1 : ℕ) : ℤ)*L := by
    simp [L, Nat.cast_mul, Nat.cast_add]
  omega

end FrobergFourMixed.RankThree

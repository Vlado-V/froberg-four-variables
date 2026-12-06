module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Nat.Basic
import Mathlib.Algebra.Ring.Nat
import Mathlib.Data.Nat.Cast.Basic
public import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Lean.Elab.Tactic.Omega

/-! The degree budget for the rank-three kernel bundle. -/

@[expose] public section

namespace FrobergFourMixed.RankThree

open Finset
open scoped BigOperators

/-- The extra coordinate forms all have degree equal to the upper half of the test degree. -/
def augmentedDegree (d : ℕ → ℕ) (h p i : ℕ) : ℕ :=
  if i < h then d i else p

/-- The sum of the positive deficits of the low degrees. -/
def lowWeight (d : ℕ → ℕ) (h n : ℕ) : ℕ :=
  ∑ i ∈ range h, (n - d i)

/-- The row conditions needed for the generic map of split bundles. -/
structure Shifts (d : ℕ → ℕ) (h t : ℕ) : Prop where
  enough_columns : 3 ≤ h + ((t+1)/2+1 - lowWeight d h ((t+1)/2+1))
  exists_shifts :
    let p := (t+1)/2
    let n := p+1
    let c := n - lowWeight d h n
    let b := h+c-3
    let e := augmentedDegree d h p
    ∃ s : ℕ → ℕ,
      (∀ j < b, e (j+3) ≤ s j ∧ s j ≤ n) ∧
      (∑ i ∈ range (h+c), e i) = (∑ j ∈ range b, s j) + 2*n ∧
      (∀ i < b, ∀ j < b, s i + t + 1 ≤ s j + 2*n) ∧
      (0 < c → ∀ j, s j = n) ∧
      (∀ i < b, ∀ j < b, s i ≤ s j+1)

private theorem degreeSum_add_weight (d : ℕ → ℕ) (h n : ℕ)
    (hlo : ∀ i < h, d i ≤ n) :
    (∑ i ∈ range h, d i) + lowWeight d h n = h*n := by
  rw [lowWeight, ← sum_add_distrib]
  calc
    _ = ∑ i ∈ range h, n :=
      sum_congr rfl fun i hi => Nat.add_sub_of_le (hlo i (mem_range.mp hi))
    _ = h*n := by simp [sum_const, card_range, nsmul_eq_mul, Nat.cast_id]

/-- Constant row shifts when the deficit is made up by degree-(p) coordinates. -/
theorem shifts_of_lowWeight {d : ℕ → ℕ} {h t : ℕ}
    (hpos : 1 ≤ h) (hmin : ∀ i < h, 2 ≤ d i)
    (hlo : ∀ i < h, d i ≤ (t+1)/2)
    (hK : lowWeight d h ((t+1)/2+1) < (t+1)/2+1) :
    Shifts d h t := by
  let p := (t+1)/2
  let n := p+1
  let c := n - lowWeight d h n
  have hc : 0 < c := by dsimp [c, n, p]; omega
  have hnK : lowWeight d h n + c = n := by dsimp [c, n, p]; omega
  have hcols : 3 ≤ h+c := by
    by_contra! hs
    have hh : h = 1 ∨ h = 2 := by omega
    rcases hh with rfl | rfl
    · have := hmin 0 (by decide)
      have hzero := hlo 0 (by decide)
      simp [lowWeight] at hnK
      change d 0 ≤ p at hzero
      dsimp [n] at hnK
      omega
    · omega
  refine ⟨hcols, ⟨fun _ => n, ?_, ?_, ?_, fun _ _ => rfl, fun _ _ _ _ => Nat.le_succ n⟩⟩
  · intro j _
    change augmentedDegree d h p (j+3) ≤ n ∧ n ≤ n
    refine ⟨?_, le_rfl⟩
    unfold augmentedDegree
    split_ifs with hj
    · exact (hlo _ hj).trans (Nat.le_succ _)
    · exact Nat.le_succ _
  · change (∑ i ∈ range (h+c), augmentedDegree d h p i) =
      (∑ _j ∈ range (h+c-3), n) + 2*n
    rw [sum_range_add]
    have hfirst :
        (∑ i ∈ range h, augmentedDegree d h p i) = ∑ i ∈ range h, d i := by
      exact sum_congr rfl fun i hi => ite_eq_left (mem_range.mp hi)
    have htail :
        (∑ i ∈ range c, augmentedDegree d h p (h+i)) = c*p := by
      simp [augmentedDegree, sum_const, card_range, nsmul_eq_mul, Nat.cast_id]
    rw [hfirst, htail]
    simp only [sum_const, card_range, nsmul_eq_mul, Nat.cast_id]
    have hbudget := degreeSum_add_weight d h n (fun i hi => (hlo i hi).trans (Nat.le_succ _))
    have he : (h+c-3)*n + 3*n = (h+c)*n := by
      rw [← Nat.add_mul, Nat.sub_add_cancel hcols]
    rw [Nat.add_mul h c n] at he
    have hc' : c*n = c*p+c := by simp [n, Nat.mul_add]
    omega
  · intro i _ j _
    change n+t+1 ≤ n+2*n
    dsimp [n, p]
    omega

/-- Distribute a small total decrease over positive row budgets. If one more than
the number of rows is needed, use a row with room for a second decrease. -/
private theorem exists_row_decreases {b delta : ℕ} (cap : ℕ → ℕ)
    (hcap : ∀ j < b, 1 ≤ cap j)
    (hbudget : delta < ∑ j ∈ range b, cap j) (hdelta : delta ≤ b+1) :
    ∃ u : ℕ → ℕ, (∀ j < b, u j ≤ cap j) ∧
      (∑ j ∈ range b, u j) = delta ∧ (∀ i j, u i ≤ u j+1) := by
  by_cases hd : delta ≤ b
  · refine ⟨fun j => if j < delta then 1 else 0, ?_, ?_, ?_⟩
    · intro j hj
      dsimp only
      split_ifs
      · exact hcap j hj
      · omega
    · change (∑ j ∈ range b, (if j < delta then 1 else 0)) = delta
      -- Separate the rows that receive one decrease from the remaining rows.
      have hb : delta + (b-delta) = b := by omega
      rw [← hb, sum_range_add]
      have h₁ : (∑ j ∈ range delta, (if j < delta then 1 else 0)) = delta := by
        calc
          _ = ∑ _j ∈ range delta, 1 :=
            sum_congr rfl fun j hj => ite_eq_left (mem_range.mp hj)
          _ = delta := by simp [nsmul_eq_mul, Nat.cast_id]
      have h₂ : (∑ j ∈ range (b-delta), (if delta+j < delta then 1 else 0)) = 0 := by
        simp
      omega
    · intro i j
      dsimp only
      split_ifs <;> omega
  · have he : delta = b+1 := by omega
    have hrow : ∃ j < b, 2 ≤ cap j := by
      by_contra! h
      have hsum : (∑ j ∈ range b, cap j) ≤ b := by
        simpa [nsmul_eq_mul, Nat.cast_id] using sum_le_sum (s := range b)
          (f := cap) (g := fun _ => 1) (fun j hj => by
            have := h j (mem_range.mp hj)
            omega)
      omega
    obtain ⟨i, hi, hci⟩ := hrow
    refine ⟨fun j => 1 + if j = i then 1 else 0, ?_, ?_, ?_⟩
    · intro j hj
      dsimp only
      split_ifs with hji
      · subst j
        exact hci
      · exact hcap _ hj
    · change (∑ j ∈ range b, (1 + if j = i then 1 else 0)) = delta
      rw [sum_add_distrib, sum_eq_single i (f := fun j => if j = i then (1 : ℕ) else 0)]
      · simp [he, nsmul_eq_mul, Nat.cast_id]
      · intro j _ hj
        simp [hj]
      · exact fun H => (H (mem_range.mpr hi)).elim
    · intro j k
      dsimp only
      split_ifs <;> omega

/-- Once the sum of the deficits is bounded, the available row shifts can be balanced. -/
theorem shifts_of_highWeight {d : ℕ → ℕ} {h t : ℕ}
    (hfour : 4 ≤ h)
    (hlo : ∀ i < h, d i ≤ (t+1)/2)
    (hthree : t+3 < d 0 + d 1 + d 2)
    (hK : (t+1)/2+1 ≤ lowWeight d h ((t+1)/2+1))
    (hfive : h = 5 → 2*t+5 ≤ ∑ i ∈ range 5, d i)
    (hdef : 6 ≤ h → (h-1)*(t+1) < 2*(∑ i ∈ range h, d i)) :
    Shifts d h t := by
  let p := (t+1)/2
  let n := p+1
  let K := lowWeight d h n
  let delta := K - n
  let b := h-3
  let cap (j : ℕ) := n - d (j+3)
  have hc : n-K = 0 := Nat.sub_eq_zero_of_le hK
  have hδ : K = n+delta := by have : n ≤ K := hK; dsimp [delta]; omega
  have htotal := degreeSum_add_weight d h n (fun i hi => (hlo i hi).trans (Nat.le_succ _))
  change _ + K = h*n at htotal
  have hsplit : (∑ i ∈ range h, (n - d i)) =
      (∑ i ∈ range 3, (n - d i)) + ∑ j ∈ range b, cap j := by
    conv_lhs => rw [show h = 3+b by dsimp [b]; omega, sum_range_add]
    simp only [cap, add_comm 3]
  have hcap (j) (hj : j < b) : 1 ≤ cap j := by
    have h := hlo (j+3) (by dsimp [b] at hj; omega)
    change d (j+3) ≤ p at h
    dsimp [cap, n]
    omega
  have hbudget : delta < ∑ j ∈ range b, cap j := by
    change K = _ at hsplit
    have h0 := hlo 0 (by omega)
    have h1 := hlo 1 (by omega)
    have h2 := hlo 2 (by omega)
    simp only [sum_range_succ, sum_range_zero, zero_add] at hsplit
    dsimp [n, p] at *
    omega
  have hfinish (u : ℕ → ℕ) (hu : ∀ j < b, u j ≤ cap j)
      (hsum : (∑ j ∈ range b, u j) = delta)
      (hspread : ∀ i < b, ∀ j < b, u i ≤ u j+1) :
      Shifts d h t := by
    refine ⟨by change 3 ≤ h+(n-K); omega, ?_⟩
    dsimp only
    change ∃ s : ℕ → ℕ,
      (∀ j < h+(n-K)-3, augmentedDegree d h p (j+3) ≤ s j ∧ s j ≤ n) ∧
      (∑ i ∈ range (h+(n-K)), augmentedDegree d h p i) =
        (∑ j ∈ range (h+(n-K)-3), s j) + 2*n ∧
      (∀ i < h+(n-K)-3, ∀ j < h+(n-K)-3, s i+t+1 ≤ s j+2*n) ∧
      (0 < n-K → ∀ j, s j = n) ∧
      (∀ i < h+(n-K)-3, ∀ j < h+(n-K)-3, s i ≤ s j+1)
    rw [hc, add_zero]
    have hclose (i : ℕ) (hi : i < b) (j : ℕ) (hj : j < b) : n-u i ≤ n-u j+1 := by
      have := hspread j hj i hi
      omega
    refine ⟨fun j => n-u j, ?_, ?_, ?_, by omega, hclose⟩
    · intro j hj
      have hsub := hu j hj
      have hjh : j+3 < h := by omega
      simp only [augmentedDegree, ite_eq_left hjh]
      change d (j+3) ≤ n-u j ∧ n-u j ≤ n
      dsimp only [cap] at hsub
      have := hlo (j+3) hjh
      change d (j+3) ≤ p at this
      dsimp only [n]
      omega
    · change (∑ i ∈ range h, augmentedDegree d h p i) =
        (∑ j ∈ range b, (n-u j)) + 2*n
      rw [sum_congr rfl (fun i hi =>
        show augmentedDegree d h p i = d i from ite_eq_left (mem_range.mp hi))]
      have huSum : (∑ j ∈ range b, (n-u j)) + delta = b*n := by
        rw [← hsum, ← sum_add_distrib]
        calc
          _ = ∑ j ∈ range b, n := sum_congr rfl fun j hj => by
            have hj' := hu j (mem_range.mp hj)
            dsimp [cap] at hj'
            exact Nat.sub_add_cancel (by omega)
          _ = b*n := by simp [sum_const, card_range, nsmul_eq_mul, Nat.cast_id]
      have hbN : b*n + 3*n = h*n := by rw [← Nat.add_mul]; congr 1; dsimp [b]; omega
      set D := ∑ i ∈ range h, d i
      set R := ∑ j ∈ range b, (n-u j)
      set B := b*n
      change D + K = h*n at htotal
      change R + delta = B at huSum
      change B + 3*n = h*n at hbN
      change D = R + 2*n
      omega
    · intro i hi j hj
      have hx := hclose i hi j hj
      dsimp [n, p] at *
      omega
  by_cases heq : h = 4
  · have hb : b = 1 := by dsimp [b]; omega
    apply hfinish (fun _ => delta)
    · intro j hj
      have hj0 : j = 0 := by omega
      subst j
      simpa [hb] using hbudget.le
    · simp [hb]
    · intro i _ j _
      exact Nat.le_succ _
  have hdelta : delta ≤ b+1 := by
    by_cases hh : h = 5
    · have hsum := hfive hh
      have hprod : h*n = 5*n := by rw [hh]
      rw [hprod, hh] at htotal
      dsimp [b, n, p] at *
      omega
    · have hh' : 6 ≤ h := by omega
      have hhdef := hdef hh'
      have hid : h*n = (h-1)*n + n := by
        have ha : h - 1 + 1 = h := by omega
        calc
          h*n = (h-1+1)*n := congrArg (· * n) ha.symm
          _ = (h-1)*n + n := by rw [Nat.add_mul, Nat.one_mul]
      have hd' : (∑ i ∈ range h, d i) + delta = (h-1)*n := by omega
      have hm : 2*((h-1)*n) = (h-1)*(2*n) := by ac_rfl
      have hnrange : 2*n ≤ t+3 := by dsimp [n, p]; omega
      have hm' := Nat.mul_le_mul_left (h-1) hnrange
      rw [← hm, show t+3 = t+1+2 by omega, Nat.mul_add (h-1) (t+1) 2] at hm'
      -- Distribute before subtracting the strict inequality for the sum of degrees.
      have hs := congrArg (fun x : ℕ => 2*x) hd'
      rw [Nat.mul_add] at hs
      have hS : 2*((range h).sum d) = 2*(∑ i ∈ range h, d i) := rfl
      dsimp [b]
      omega
  obtain ⟨u, hu, hsum, hclose⟩ := exists_row_decreases cap hcap hbudget hdelta
  exact hfinish u hu hsum (fun i _ j _ => hclose i j)

/-- The polynomial which measures the signed coefficient from a prefix of low degrees. -/
def signedPrefix (L : ℤ) (a : ℕ → ℤ) (m : ℕ) : ℤ :=
  (5-(m : ℤ))*(L^3 - ∑ i ∈ range m, (a i)^3) -
    ((∑ i ∈ range m, a i)-L)*(3*(L^2 - ∑ i ∈ range m, (a i)^2)+4*((m : ℤ)-2))

/-- The least prefix crossing the half-degree budget would force a nonpositive
signed coefficient. The weights here are doubled to avoid division by two. -/
theorem lowDegreeSum_lt_of_signedPrefix {h : ℕ} {L : ℤ} (a : ℕ → ℤ)
    (hL : 0 < L) (hh : 5 ≤ h)
    (ha : ∀ i < h, 0 ≤ a i)
    (hord : ∀ ⦃i j⦄, i ≤ j → j < h → a j ≤ a i)
    (ha0 : a 0 < L)
    (hfive : (∑ i ∈ range 5, a i) < L)
    (hcoef : ∀ m, 6 ≤ m → m ≤ h → 0 < signedPrefix L a m) :
    (∑ i ∈ range h, a i) < L := by
  by_contra! hlarge
  let A (m : ℕ) := ∑ i ∈ range m, a i
  change A 5 < L at hfive
  let hex : ∃ m, L ≤ A m := ⟨h, hlarge⟩
  let m := Nat.find hex
  have hmh : m ≤ h := Nat.find_min' hex hlarge
  have hmA : L ≤ A m := Nat.find_spec hex
  have hm6 : 6 ≤ m := by
    by_contra! hm6
    have hm5 : m ≤ 5 := by omega
    have hsum : A m ≤ A 5 := by
      exact sum_le_sum_of_subset_of_nonneg (range_mono hm5) (fun i hi _ =>
        ha i (lt_of_lt_of_le (mem_range.mp hi) hh))
    omega
  let al := a (m-1)
  have hal : 0 ≤ al := ha _ (by omega)
  have ha0nonneg : 0 ≤ a 0 := ha 0 (by omega)
  have hA : A m < L + al := by
    have hb := Nat.find_min hex (show m-1 < m by omega)
    have hc : A m = A (m-1) + al := by
      conv_lhs => rw [show m = (m-1)+1 by omega]
      exact sum_range_succ _ _
    omega
  have hpair : a 0 + al < L := by
    have hlast : al ≤ a 1 := hord (by omega) (by omega)
    have hsum : a 0 + a 1 ≤ A 5 := by
      change _ ≤ ∑ i ∈ range 5, a i
      simp only [sum_range_succ, sum_range_zero, zero_add]
      have h2 := ha 2 (by omega)
      have h3 := ha 3 (by omega)
      have h4 := ha 4 (by omega)
      omega
    omega
  have hsqBound : (∑ i ∈ range m, (a i)^2) ≤ a 0 * A m := by
    simp only [A, Finset.mul_sum]
    exact sum_le_sum fun i hi => by
      have hilt := (mem_range.mp hi).trans_le hmh
      rw [pow_two, mul_comm (a 0) (a i)]
      exact mul_le_mul_of_nonneg_left (hord (Nat.zero_le i) hilt) (ha i hilt)
  have hsq : (∑ i ∈ range m, (a i)^2) < L^2 := by
    have h₁ := mul_le_mul_of_nonneg_left hA.le ha0nonneg
    have h₂ := mul_lt_mul_of_pos_right (lt_sub_iff_add_lt.mpr hpair)
      (show 0 < L+al by omega)
    have h₃ : (L-al)*(L+al) ≤ L^2 := by nlinarith [sq_nonneg al]
    exact hsqBound.trans_lt (h₁.trans_lt (h₂.trans_le h₃))
  have hcuBound : (∑ i ∈ range m, (a i)^3) ≤ L * (∑ i ∈ range m, (a i)^2) := by
    rw [Finset.mul_sum]
    exact sum_le_sum fun i hi => by
      have hilt := (mem_range.mp hi).trans_le hmh
      rw [pow_succ, mul_comm L ((a i)^2)]
      exact mul_le_mul_of_nonneg_left ((hord (Nat.zero_le i) hilt).trans ha0.le) (sq_nonneg _)
  have hcu : (∑ i ∈ range m, (a i)^3) < L^3 := by
    rw [show L^3 = L*(L^2) by ring]
    exact hcuBound.trans_lt (mul_lt_mul_of_pos_left hsq hL)
  have hleft : (5-(m : ℤ))*(L^3 - ∑ i ∈ range m, (a i)^3) < 0 :=
    mul_neg_of_neg_of_pos (by omega) (by omega)
  have hright :
      0 ≤ ((∑ i ∈ range m, a i)-L)*(3*(L^2 - ∑ i ∈ range m, (a i)^2)+4*((m : ℤ)-2)) :=
    mul_nonneg (sub_nonneg.mpr hmA) (by omega)
  have hsign := hcoef m hm6 hmh
  unfold signedPrefix at hsign
  exact (not_lt_of_ge (sub_nonpos.mpr (hleft.le.trans hright))) hsign

end FrobergFourMixed.RankThree

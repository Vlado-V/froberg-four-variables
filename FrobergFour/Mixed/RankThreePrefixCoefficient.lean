module

public import FrobergFour.Mixed.KoszulPairBridge
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-! The cubic expansion of the signed coefficient for a prefix of the low degrees
in the rank-three bundle construction. -/

@[expose] public section

namespace FrobergFourMixed.RankThree

open Finset
open scoped BigOperators

private def cubic (x : ℤ) : ℤ := x ^ 3 - 4 * x

private theorem six_choose_three (n : ℕ) :
    6 * (n.choose 3 : ℤ) = (n : ℤ) * ((n : ℤ) - 1) * ((n : ℤ) - 2) := by
  by_cases hn : 2 ≤ n
  · have h₂ := Nat.choose_succ_right_eq n 1
    have h₃ := Nat.choose_succ_right_eq n 2
    have h₂' : (n.choose 2 : ℤ) * 2 = (n : ℤ) * ((n : ℤ) - 1) := by
      change n.choose 2 * 2 = n.choose 1 * (n-1) at h₂
      rw [Nat.choose_one_right] at h₂
      have hc : ((n-1 : ℕ) : ℤ) = (n : ℤ) - 1 := Int.ofNat_sub (by omega)
      rw [← hc]
      exact_mod_cast h₂
    have h₃' : (n.choose 3 : ℤ) * 3 = (n.choose 2 : ℤ) * ((n : ℤ) - 2) := by
      change n.choose 3 * 3 = n.choose 2 * (n-2) at h₃
      have hc : ((n-2 : ℕ) : ℤ) = (n : ℤ) - 2 := Int.ofNat_sub hn
      rw [← hc]
      exact_mod_cast h₃
    calc
      6 * (n.choose 3 : ℤ) = 2 * ((n.choose 3 : ℤ) * 3) := by ring
      _ = ((n.choose 2 : ℤ) * 2) * ((n : ℤ) - 2) := by rw [h₃']; ring
      _ = _ := by rw [h₂']
  · have : n = 0 ∨ n = 1 := by omega
    rcases this with h | h <;> subst n <;> decide

private theorem cubic_eq_gradedDimension (x : ℤ) (hx : -1 ≤ x) :
    48 * (gradedDimension 4 x : ℤ) = cubic (2 * (x + 2)) := by
  by_cases h : 0 ≤ x
  · simp only [gradedDimension, ite_eq_left h]
    have he : ((4-1+x.toNat : ℕ) : ℤ) = x+3 := by simp [Int.toNat_of_nonneg h, add_comm]
    calc
      _ = 8 * (6 * ((4-1+x.toNat).choose 3 : ℤ)) := by ring
      _ = _ := by rw [six_choose_three, he]; unfold cubic; ring
  · have hx' : x = -1 := by omega
    subst x
    decide

private theorem degree_sum_gt_of_three {m t : ℕ} (d : Fin m → ℕ)
    (htriples : ∀ a b c : Fin m, a < b → b < c → t+3 < d a + d b + d c)
    {s : Finset (Fin m)} (hs : 2 < s.card) : t+3 < ∑ i ∈ s, d i := by
  obtain ⟨a,b,c,ha,hb,hc,hab,hac,hbc⟩ := Finset.two_lt_card_iff.mp hs
  have hsum : t+3 < d a + d b + d c := by
    rcases lt_or_gt_of_ne hab with hab' | hab'
    · rcases lt_or_gt_of_ne hbc with hbc' | hbc'
      · exact htriples a b c hab' hbc'
      · rcases lt_or_gt_of_ne hac with hac' | hac'
        · have h := htriples a c b hac' hbc'; omega
        · have h := htriples c a b hac' hab'; omega
    · rcases lt_or_gt_of_ne hac with hac' | hac'
      · have h := htriples b a c hab' hac'; omega
      · rcases lt_or_gt_of_ne hbc with hbc' | hbc'
        · have h := htriples b c a hbc' hac'; omega
        · have h := htriples c b a hbc' hab'; omega
  exact hsum.trans_le (calc
    d a + d b + d c = ∑ i ∈ ({a,b,c} : Finset (Fin m)), d i := by
      simp [hab,hac,hbc]; omega
    _ ≤ ∑ i ∈ s, d i := sum_le_sum_of_subset_of_nonneg
      (by simp [insert_subset_iff, ha, hb, hc]) (fun _ _ _ => Nat.zero_le _))

private theorem low_prefix_expansion {m t : ℕ} (d : Fin m → ℕ) (ht : 1 ≤ t)
    (htriples : ∀ a b c : Fin m, a < b → b < c → t+3 < d a + d b + d c)
    (hm : 2 ≤ m) :
    predictionCoefficient 4 d (t-1) =
      (gradedDimension 4 ((t : ℤ)-1) : ℤ) -
      (∑ i, (gradedDimension 4 ((t : ℤ)-1-(d i : ℤ)) : ℤ)) +
      ∑ p : KoszulPair m, (gradedDimension 4
        ((t : ℤ)-1-((d p.val.1 + d p.val.2 : ℕ) : ℤ)) : ℤ) := by
  rw [predictionCoefficient_eq_alternating_koszul _ (by decide)]
  rw [← sum_subset (range_mono (show 3 ≤ m+1 by omega))]
  · simp only [sum_range_succ, sum_range_zero, zero_add, pow_zero, pow_one,
      neg_one_mul, neg_sq, one_pow, one_mul, sub_eq_add_neg]
    rw [Int.ofNat_sub ht]
    unfold koszulStrandDimension
    simp only [Finset.powersetCard_zero, Finset.sum_singleton, Finset.sum_empty,
      sub_zero, Finset.powersetCard_one, Finset.sum_map, Nat.cast_sum]
    congr 1
    rw [← Finset.sum_attach]
    change (∑ i : KoszulIndex m 2, (gradedDimension 4 _ : ℤ)) = _
    rw [← (koszulPairEquiv m).sum_comp]
    refine sum_congr rfl fun p _ => ?_
    rw [koszulPairEquiv_apply_val, Finset.sum_pair (ne_of_lt p.property)]
    congr 2
  · intro j hj hj'
    rw [mem_range] at hj'
    have h : 2 < j := by omega
    unfold koszulStrandDimension
    rw [sum_eq_zero]
    · simp
    · intro s hs
      have hsCard := (Finset.mem_powersetCard.mp hs).2
      have hsum := degree_sum_gt_of_three d htriples (show 2 < s.card by omega)
      unfold gradedDimension
      split_ifs <;> omega

private theorem pair_cubic_sum {m : ℕ} (a : Fin m → ℤ) :
    2 * (∑ p : KoszulPair m, cubic (a p.val.1 + a p.val.2)) =
      2 * ((m : ℤ)-4) * (∑ i, a i ^ 3) +
      6 * (∑ i, a i) * (∑ i, a i ^ 2) -
      8 * ((m : ℤ)-1) * (∑ i, a i) := by
  classical
  let g (i j : Fin m) := cubic (a i + a j)
  have hsplit (i j : Fin m) :
      (if i < j then g i j else 0) + (if j < i then g j i else 0) +
        (if i = j then g i i else 0) = g i j := by
    rcases lt_trichotomy i j with h | rfl | h
    · simp [h, not_lt_of_ge h.le, ne_of_lt h]
    · simp
    · simp [h, not_lt_of_ge h.le, ne_of_gt h, g, add_comm]
  let T : ℤ := ∑ i, ∑ j, if i < j then g i j else 0
  have hT : (∑ p : KoszulPair m, cubic (a p.val.1 + a p.val.2)) = T := by
    unfold T
    let f : Fin m × Fin m → ℤ := fun x => g x.1 x.2
    change (∑ x : {x : Fin m × Fin m // x.1 < x.2}, f x.val) = _
    rw [← Fintype.sum_prod_type (f := fun x : Fin m × Fin m => if x.1 < x.2 then f x else 0)]
    rw [← sum_filter]
    exact (Finset.sum_subtype _ (fun x => by simp) _).symm
  have hswap : (∑ i, ∑ j, if j < i then g j i else 0) = T := by
    rw [sum_comm]
  have hdiag : (∑ i, ∑ j, if i = j then g i i else 0) = ∑ i, g i i := by simp
  have htotal : 2 * T + (∑ i, g i i) = ∑ i, ∑ j, g i j := by
    have h := sum_congr (s₁ := (univ : Finset (Fin m))) rfl
      (fun i _ => sum_congr (s₁ := (univ : Finset (Fin m))) rfl (fun j _ => hsplit i j))
    simp only [sum_add_distrib] at h
    rw [hswap, hdiag] at h
    simpa only [T, two_mul] using h
  have hexpand (i j : Fin m) :
      g i j = cubic (a i) + cubic (a j) +
        (3 * a i^2 * a j + 3 * a j^2 * a i) := by
    unfold g cubic
    ring
  have hunroll (i : Fin m) :
      (∑ j, g i j) =
        (m : ℤ)*cubic (a i) + (∑ j, cubic (a j)) +
          (3*a i^2*(∑ j, a j) + 3*(∑ j, a j^2)*a i) := by
    simp_rw [hexpand, sum_add_distrib, ← mul_sum, ← sum_mul]
    rw [← mul_sum]
    simp [mul_comm]
  have hunroll₂ : (∑ i, ∑ j, g i j) =
      2 * (m : ℤ) * (∑ i, cubic (a i)) + 6 * (∑ i, a i) * (∑ i, a i^2) := by
    simp_rw [hunroll, sum_add_distrib]
    have h₁ : (∑ i : Fin m, 3*a i^2*(∑ j, a j)) =
        3*(∑ i, a i^2)*(∑ j, a j) := by rw [← sum_mul, ← mul_sum]
    have h₂ : (∑ i : Fin m, 3*(∑ j, a j^2)*a i) =
        3*(∑ j, a j^2)*(∑ i, a i) := by rw [← mul_sum]
    rw [h₁, h₂, ← mul_sum]
    simp
    ring
  have h₁ : (∑ i, g i i) = 8*(∑ i, a i^3) - 8*(∑ i, a i) := by
    rw [mul_sum, mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun i _ => by unfold g cubic; ring
  have h₂ : (∑ i, cubic (a i)) = (∑ i, a i^3) - 4*(∑ i, a i) := by
    simp [cubic, sum_sub_distrib, mul_sum]
  rw [hT]
  rw [hunroll₂, h₁, h₂] at htotal
  linarith only [htotal]

/-- The normalized cubic expression for the signed coefficient of a low-degree prefix. -/
theorem prefixCoefficient_cubic {m t : ℕ} (d : Fin m → ℕ) (ht : 1 ≤ t)
    (hlo : ∀ i, 2 * d i ≤ t + 1)
    (htriples : ∀ a b c : Fin m, a < b → b < c → t + 3 < d a + d b + d c)
    (hm : 2 ≤ m) :
    let L : ℤ := (t : ℤ)+1
    let a : Fin m → ℤ := fun i => L - 2 * (d i : ℤ)
    48 * predictionCoefficient 4 d (t-1) =
      (5-(m:ℤ))*(L^3 - ∑ i, a i^3) -
        ((∑ i, a i)-L)*(3*(L^2 - ∑ i, a i^2)+4*((m:ℤ)-2)) := by
  let L : ℤ := (t : ℤ)+1
  let a : Fin m → ℤ := fun i => L - 2 * (d i : ℤ)
  change _ = (5-(m:ℤ))*(L^3 - ∑ i, a i^3) -
        ((∑ i, a i)-L)*(3*(L^2 - ∑ i, a i^2)+4*((m:ℤ)-2))
  have hbase : 48 * (gradedDimension 4 ((t : ℤ)-1) : ℤ) = cubic (2 * L) := by
    rw [cubic_eq_gradedDimension _ (by omega)]
    unfold L
    congr 1
    omega
  have hsingle (i : Fin m) : 48 * (gradedDimension 4 ((t : ℤ)-1-(d i : ℤ)) : ℤ) =
      cubic (L + a i) := by
    have hi := hlo i
    rw [cubic_eq_gradedDimension _ (by omega)]
    unfold L a
    congr 1
    omega
  have hpair (p : KoszulPair m) :
      48 * (gradedDimension 4 ((t : ℤ)-1-((d p.val.1+d p.val.2 : ℕ) : ℤ)) : ℤ) =
        cubic (a p.val.1 + a p.val.2) := by
    have hi := hlo p.val.1
    have hj := hlo p.val.2
    have he : -2 ≤ (t : ℤ)-1-((d p.val.1+d p.val.2 : ℕ) : ℤ) := by omega
    by_cases hp : -1 ≤ (t : ℤ)-1-((d p.val.1+d p.val.2 : ℕ) : ℤ)
    · rw [cubic_eq_gradedDimension _ hp]
      dsimp [L, a]
      congr 1
      omega
    · have hz : (t : ℤ)-1-((d p.val.1+d p.val.2 : ℕ) : ℤ) = -2 := by omega
      have ha : a p.val.1 + a p.val.2 = 0 := by dsimp [a,L]; omega
      rw [hz, ha]
      decide
  rw [low_prefix_expansion d ht htriples hm, mul_add, mul_sub, mul_sum, mul_sum]
  simp_rw [hbase, hsingle, hpair]
  have h := pair_cubic_sum a
  have hsingleSum : (∑ i, cubic (L+a i)) =
      (m : ℤ)*cubic L + (∑ i, a i^3) +
          3 * L^2 * (∑ i, a i) + 3*L*(∑ i, a i^2) - 4*(∑ i, a i) := by
    rw [show (∑ i, cubic (L + a i)) =
      ∑ i, (cubic L + a i^3 + 3 * L^2 * a i + 3*L*(a i^2) - 4*a i) by
      exact sum_congr rfl fun i _ => by unfold cubic; ring]
    simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul]
  rw [hsingleSum]
  unfold cubic at h ⊢
  linarith only [h]

end FrobergFourMixed.RankThree

module

public import FrobergFour.Mixed.RankThreeGeneration

/-! Choice of the columns used to eliminate the auxiliary coordinates of
the rank-three section. -/

@[expose] public section

noncomputable section

namespace FrobergFourMixed.RankThree

open scoped BigOperators

/-- The linear relations have weight one, and the extra equations have weight
given by their degree less the auxiliary degree. -/
def auxiliaryColumnDegree (r h c p : ℕ) (d : ℕ → ℕ) :
    Fin (h + c - 3) ⊕ Fin (r - h) → ℕ :=
  Sum.elim (fun _ => 1) (fun j => d (h + j.val) - p)

/-- Under the small six-degree sum hypothesis, the auxiliary relations and
extra equations supply `c + 3` independent column positions whose degrees
satisfy the rectangular generation bound. -/
theorem exists_auxiliary_columns (r h c p q : ℕ) (d : ℕ → ℕ)
    (hr : 6 ≤ r) (hh : h ≤ r) (hrows : 3 ≤ h + c)
    (hqp : q ≤ p) (hpq : p ≤ q + 1)
    (hlow : ∀ i < h, d i ≤ p)
    (hhigh : ∀ i, h ≤ i → i < r → p < d i)
    (hc : (∑ i ∈ Finset.range h, (p + 1 - d i)) + c = p + 1)
    (hsix : (∑ i ∈ Finset.range 6, d i) ≤ 3 * (p + q) + 4) :
    ∃ select : Fin (c + 3) ↪ Fin (h + c - 3) ⊕ Fin (r - h),
      let b := auxiliaryColumnDegree r h c p d ∘ select
      (∀ j, 1 ≤ b j) ∧ (∑ j, b j) ≤ q + 3 := by
  classical
  have hpos (j : Fin (h + c - 3) ⊕ Fin (r - h)) :
      1 ≤ auxiliaryColumnDegree r h c p d j := by
    cases j with
    | inl j => exact le_rfl
    | inr j =>
      have hj := hhigh (h + j.val) (by omega) (by have := j.isLt; omega)
      change 1 ≤ d (h + j.val) - p
      omega
  by_cases hlarge : 6 ≤ h
  · have hle : c + 3 ≤ h + c - 3 := by omega
    let inc : Fin (c + 3) ↪ Fin (h + c - 3) :=
      ⟨Fin.castLE hle, Fin.castLE_injective hle⟩
    let select : Fin (c + 3) ↪ Fin (h + c - 3) ⊕ Fin (r - h) := inc.trans Function.Embedding.inl
    have hdef : auxiliaryColumnDegree r h c p d ∘ select = fun _ => 1 := rfl
    refine ⟨select, fun j => hpos _, ?_⟩
    rw [hdef]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
    have hsum : h ≤ ∑ i ∈ Finset.range h, (p + 1 - d i) := by
      simpa using Finset.sum_le_sum (s := Finset.range h)
        (f := fun _ => 1) (g := fun i => p + 1 - d i)
        (fun i hi => by have := hlow i (Finset.mem_range.mp hi); omega)
    omega
  · let J := Fin (h + c - 3) ⊕ Fin (6 - h)
    let jEquiv : Fin (c + 3) ≃ J := finCongr (by omega : c + 3 = (h + c - 3) + (6 - h))
      |>.trans finSumFinEquiv.symm
    let inc : Fin (6 - h) ↪ Fin (r - h) :=
      ⟨Fin.castLE (by omega), Fin.castLE_injective _⟩
    let toAll : J ↪ Fin (h + c - 3) ⊕ Fin (r - h) :=
      (Function.Embedding.refl _).sumMap inc
    let select := jEquiv.toEmbedding.trans toAll
    refine ⟨select, fun j => hpos _, ?_⟩
    have hsplit : (∑ j, (auxiliaryColumnDegree r h c p d ∘ select) j) =
        (h + c - 3) + ∑ i ∈ Finset.range (6 - h), (d (h + i) - p) := by
      change (∑ j, (auxiliaryColumnDegree r h c p d ∘ toAll) (jEquiv j)) = _
      rw [Equiv.sum_comp, Fintype.sum_sum_type]
      change ((∑ _i : Fin (h + c - 3), 1) + ∑ i : Fin (6 - h), (d (h + i.val) - p)) = _
      rw [Fin.sum_univ_eq_sum_range (fun i => d (h + i) - p)]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
    rw [hsplit]
    have hlowSum : (∑ i ∈ Finset.range h, (p + 1 - d i)) +
        (∑ i ∈ Finset.range h, d i) = h * (p + 1) := by
      rw [← Finset.sum_add_distrib]
      calc
        (∑ i ∈ Finset.range h, (p + 1 - d i + d i)) = ∑ _i ∈ Finset.range h, (p + 1) := by
          apply Finset.sum_congr rfl
          intro i hi
          have := hlow i (Finset.mem_range.mp hi)
          omega
        _ = _ := by simp
    have hhighSum : (∑ i ∈ Finset.range (6 - h), (d (h + i) - p)) +
        (6 - h) * p = ∑ i ∈ Finset.range (6 - h), d (h + i) := by
      rw [← show (∑ _i ∈ Finset.range (6 - h), p) = (6 - h) * p from by simp,
        ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i hi
      have hi' := Finset.mem_range.mp hi
      have := hhigh (h + i) (by omega) (by omega)
      omega
    have hsumD := Finset.sum_range_add d h (6 - h)
    rw [show h + (6 - h) = 6 by omega] at hsumD
    have hmul : (6 - h) * p + h * p = 6 * p := by
      rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
    rw [Nat.mul_add, mul_one] at hlowSum
    omega

end FrobergFourMixed.RankThree

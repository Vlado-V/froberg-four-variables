module

public import FrobergFour.Mixed.MonomialCIHilbert
public import FrobergFour.Mixed.CoordinateAtOne

/-! The Hilbert value of an `n`-equation projective complete intersection
in `n + 1` variables stabilizes at the product of the degrees. At and
after the Artinian socle degree, every standard monomial in the last
`n` variables has one homogeneous lift of the prescribed degree. -/

@[expose] public section

noncomputable section

namespace FrobergFourMixed

open MonomialCI

variable {n : ℕ}

/-- The socle degree of the Artinian reduction of the generic point scheme. -/
def pointSocleDegree (d : Fin n → ℕ) : ℕ :=
  ∑ i, (d i - 1)

/-- Each admissible exponent vector on the last coordinates has a unique
homogeneous lift once the target is at least the socle degree. -/
def pointBoundedExponentsEquiv (d : Fin n → ℕ) (t : ℕ) (ht : pointSocleDegree d ≤ t) :
    BoundedExponents (Fin.succEmb n) d Finset.univ t ≃ ((i : Fin n) → Fin (d i)) := by
  let e : BoundedExponents (Fin.succEmb n) d Finset.univ t → (i : Fin n) → Fin (d i) :=
    fun a i => ⟨a.1.1 i.succ, a.2 i (Finset.mem_univ i)⟩
  refine Equiv.ofBijective e ⟨?_, ?_⟩
  · intro a b hab
    apply Subtype.ext
    apply Subtype.ext
    have htail : a.1.1.tail = b.1.1.tail := by
      ext i
      exact congrArg Fin.val (congrFun hab i)
    have ha := (degree_eq_coordinate_add_tail n a.1.1).symm.trans a.1.2
    have hb := (degree_eq_coordinate_add_tail n b.1.1).symm.trans b.1.2
    have hhead : a.1.1 0 = b.1.1 0 := by rw [htail] at ha; omega
    rw [← Finsupp.cons_tail a.1.1, ← Finsupp.cons_tail b.1.1, hhead, htail]
  · intro a
    let tail : Fin n →₀ ℕ := Finsupp.equivFunOnFinite.symm fun i => (a i).val
    have htail_apply (i : Fin n) : tail i = (a i).val := rfl
    have htail : tail.degree ≤ t := by
      apply le_trans _ ht
      rw [Finsupp.degree_eq_sum, pointSocleDegree]
      exact Finset.sum_le_sum fun i _ => by
        rw [htail_apply]
        have h := (a i).isLt
        omega
    let x := tail.cons (t - tail.degree)
    have hdeg : x.degree = t := by
      rw [degree_eq_coordinate_add_tail, Finsupp.cons_zero, Finsupp.tail_cons]
      exact Nat.sub_add_cancel htail
    have hbounds (i : Fin n) : x (Fin.succEmb n i) < d i := by
      change tail i < d i
      exact (a i).isLt
    refine ⟨⟨⟨x, hdeg⟩, fun i _ => hbounds i⟩, ?_⟩
    funext i
    exact Fin.ext (htail_apply i)

theorem pointBoundedCount_eq_product (d : Fin n → ℕ) (t : ℕ)
    (ht : pointSocleDegree d ≤ t) :
    boundedCount (Fin.succEmb n) d Finset.univ t = ∏ i, d i := by
  rw [boundedCount, Fintype.card_congr (pointBoundedExponentsEquiv d t ht), Fintype.card_pi]
  simp

/-- The signed coefficients are constant at the scheme length after the
Artinian reduction reaches its socle degree. -/
theorem predictionCoefficient_pointChart_eq_product (d : Fin n → ℕ) (t : ℕ)
    (ht : pointSocleDegree d ≤ t) :
    predictionCoefficient (n + 1) d t = ((∏ i, d i) : ℕ) := by
  have h := coeff_partialPrediction (Nat.succ_pos n) (Fin.succEmb n) d Finset.univ t
  simpa [partialPrediction, predictionCoefficient, predictionSeries,
    pointBoundedCount_eq_product d t ht] using h

end FrobergFourMixed

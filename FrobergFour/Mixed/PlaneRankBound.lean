module

public import FrobergFour.Mixed.PlaneInductionTuple
public import FrobergFour.Mixed.GenericSectionDeformation

/-! The remaining plane rank condition in Proposition 4.1, on the actual
universal tuple and its graded coordinate restriction. -/

@[expose] public section

noncomputable section

namespace FrobergFourMixed.PlaneInductionTuple

open FrobergFourMixed FrobergFour.Mixed Module LinearMap MvPolynomial
open scoped BigOperators

variable {p m k : ℕ} (d : Fin p → ℕ) (a : Fin m → ℕ) (e : Fin k → ℕ)

abbrev raisedDegrees := Fin.append d (Fin.append a (fun j => 1+e j))

private theorem coefficient_assoc (d : Fin p → ℕ) (a : Fin m → ℕ) (e : Fin k → ℕ) (n w : ℕ) :
    predictionCoefficient n (degrees d a e) w = predictionCoefficient n (Fin.append d (Fin.append a e)) w := by
  let σ := finCongr (Nat.add_assoc p m k)
  have he : degrees d a e = Fin.append d (Fin.append a e) ∘ σ := Fin.append_assoc d a e
  rw [he, predictionCoefficient, predictionSeries_reindex, predictionCoefficient]

/-- The coefficient of the full lowered list, expanded in the two moving blocks. -/
theorem lowered_coefficient_of_no_pairs (w : ℕ)
    (hpairs : ∀ i j : Fin (m+k), i < j → w < Fin.append a e i + Fin.append a e j) :
    predictionCoefficient 4 (degrees d a e) w =
      predictionCoefficient 4 d w - (∑ i, shiftedSequence (predictionCoefficient 4 d) (a i) w) -
        ∑ j, shiftedSequence (predictionCoefficient 4 d) (e j) w := by
  rw [coefficient_assoc]
  rw [predictionCoefficient_append_eq_sub_of_no_pairs 4 d _ hpairs, Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right, sub_add_eq_sub_sub]

theorem lowered_coefficient_eq_raised_sub_plane (w : ℕ)
    (hpairs : ∀ i j : Fin k, i < j → w < e i+e j) :
    predictionCoefficient 4 (degrees d a e) w =
      predictionCoefficient 4 (raisedDegrees d a e) (1+w) -
        predictionCoefficient 3 (Fin.append d a) (1+w) := by
  have h := predictionCoefficient_lowered_tail 3 (Fin.append d a) e w hpairs
  have he : (fun j => e j+1) = (fun j => 1+e j) := funext fun _ => Nat.add_comm _ _
  rw [he, Nat.add_comm w 1] at h
  unfold raisedDegrees
  rw [← coefficient_assoc d a (fun j => 1+e j)]
  exact h

/-- On the universal tuple, only the first derivative acting on the
restricted lower relations must have maximal rank. -/
def PlaneRank {w : ℕ} {c : Fin m → ℕ} {b : Fin k → ℕ}
    (hf : ∀ i, a i+c i=w) (hg : ∀ j, e j+b j=w) : Prop :=
  let G := grade d a e
  let h := H d a e
  let P := sectionGrade d a e
  let A := splitGradedMultiplication G (f d a e) (g d a e) hf hg
  let hf' : ∀ i, a i+(1+c i)=1+w := fun i => by rw [← hf i]; omega
  let hg' : ∀ j, (1+e j)+b j=1+w := fun j => by rw [← hg j]; omega
  let retainedMap := retainedPlaneMultiplication G h (f d a e) hf'
  let X := (lowerRelationRestriction A (restrictLowerCofactors G h c b)).range
  let Z := P (1+w) ⧸ retainedMap.range
  letI := quotientGradedAlgebra G (sectionIdeal d a e) (span_singleton_isHomogeneous G h)
  ∃ u : ∀ j, P (1+e j), min (finrank (F d a e) X) (finrank (F d a e) Z) ≤
    finrank (F d a e) ((retainedMap.range.mkQ.comp (gradedFamilyMultiplication P u hg')).domRestrict X).range

/-- The ambient multiplication dimensions, the plane quotient dimension, and
the lower-relation dimension are all calculated in the same field. -/
theorem generic_upper_of_planeRank (hp : p < 3) (hd : ∀ i, 0 < d i) (ha : ∀ i, 0 < a i)
    (v : ℕ) {c : Fin m → ℕ} {b : Fin k → ℕ} (hf : ∀ i, a i+c i=1+v)
    (hg : ∀ j, e j+b j=1+v)
    (hpairs : ∀ i j : Fin (m+k), i < j → 1+v < Fin.append a e i + Fin.append a e j)
    (hz : 0 < predictionCoefficient 3 (Fin.append d a) (1+(1+v)))
    (hzprior : ∀ w < 1+(1+v), 0 < predictionCoefficient 3 (Fin.append d a) w)
    (hV : predictionCoefficient 4 (raisedDegrees d a e) (1+(1+v)) <
      predictionCoefficient 3 (Fin.append d a) (1+(1+v)))
    (hprev : predictionCoefficient 4 (raisedDegrees d a e) (1+(1+v)) ≤
      predictionCoefficient 4 (degrees d a e) v)
    (hlower : ∀ w ≤ 1+v, genericHilbertFunction 4 (degrees d a e) w =
      predictedHilbertFunction 4 (degrees d a e) w)
    (hret : Function.Injective (retainedPlaneMultiplication (grade d a e) (H d a e) (f d a e) hf))
    (hrank : PlaneRank d a e hf hg) :
    genericHilbertFunction 4 (raisedDegrees d a e) (1+(1+v)) ≤
      (predictionCoefficient 4 (raisedDegrees d a e) (1+(1+v))).toNat := by
  let G := grade d a e
  let h := H d a e
  let f₀ := f d a e
  let g₀ := g d a e
  let P := sectionGrade d a e
  let w := 1+v
  let V := predictionCoefficient 4 (raisedDegrees d a e) (1+w)
  let r₁ := predictionCoefficient 4 (degrees d a e) w
  let r₂ := predictionCoefficient 4 (degrees d a e) v
  have hmove (i j : Fin k) (hij : i < j) : w < e i+e j := by
    have hj := hpairs (i.natAdd m) (j.natAdd m) (Nat.add_lt_add_left hij m)
    simpa only [Fin.append_right] using hj
  have hpred (u : ℕ) (hu : u ≤ w) : predictedHilbertFunction 4 (degrees d a e) u =
      (predictionCoefficient 4 (degrees d a e) u).toNat := by
    let σ := finCongr (Nat.add_assoc p m k)
    have he : degrees d a e = Fin.append d (Fin.append a e) ∘ σ := Fin.append_assoc d a e
    rw [coefficient_assoc, he, predictedHilbertFunction_reindex]
    exact predictedHilbertFunction_append_partialCI_eq_toNat_of_no_pairs (by omega : p < 4) d
      (Fin.append a e) hd (fun i j hij => hu.trans_lt (hpairs i j hij))
  have hC (u : ℕ) (hu : u ≤ w) :
      finrank (F d a e) (quotientGrade G (gradedFamilyIdeal G f₀ ⊔ gradedFamilyIdeal G g₀) u) =
        (predictionCoefficient 4 (degrees d a e) u).toNat :=
    (loweredQuotient_finrank d a e u).trans ((hlower u hu).trans (hpred u hu))
  have hgrade := fixedGrade_finrank d a e (show p ≤ 4 by omega)
  have hs₁ := signed_splitCofactors_eq G hf hg (predictionCoefficient 4 d) hgrade
  rw [← lowered_coefficient_of_no_pairs d a e w hpairs] at hs₁
  have hs₂ := signed_splitActiveCofactors_eq G a e v (predictionCoefficient 4 d) hgrade
  rw [← lowered_coefficient_of_no_pairs d a e v (fun i j hij => (by omega : v ≤ 1+v).trans_lt
    (hpairs i j hij))] at hs₂
  have hx := finrank_sectionRelationRestriction G h f₀ g₀ hf hg
    (coordinate_injective d a e hp.le) hret hs₁ hs₂ (hC w le_rfl) (hC v (by dsimp [w]; omega))
  have hcoker : finrank (F d a e) (G w ⧸ (splitGradedMultiplication G f₀ g₀ hf hg).range) = r₁.toNat := by
    rw [finrank_coker_splitGradedMultiplication_eq]
    exact hC w le_rfl
  let hf' : ∀ i, a i + (1+c i) = 1+w := fun i => by dsimp [w]; have := hf i; omega
  let Z := P (1+w) ⧸ (retainedPlaneMultiplication G h f₀ hf').range
  have hpos (i : Fin (p+m)) : 0 < Fin.append d a i := by
    induction i using Fin.addCases with
    | left i => simpa only [Fin.append_left] using hd i
    | right i => simpa only [Fin.append_right] using ha i
  have hZ : (finrank (F d a e) Z : ℤ) = predictionCoefficient 3 (Fin.append d a) (1+w) := by
    rw [show finrank (F d a e) Z = genericHilbertFunction 3 (Fin.append d a) (1+w) from
      retainedCoker_finrank d a e hf', FrobergFour.Mixed.Ternary.genericHilbertFunction_ternary _ hpos,
      prediction_eq_toNat_of_priorPositive hzprior, Int.toNat_of_nonneg hz.le]
  have hr₁ : r₁ = V - (finrank (F d a e) Z : ℤ) := by
    rw [hZ]
    exact lowered_coefficient_eq_raised_sub_plane d a e w hmove
  have hv : V < (finrank (F d a e) Z : ℤ) := by rwa [hZ]
  let _ : CharZero (F d a e) := charZero_of_injective_algebraMap (algebraMap ℚ _).injective
  exact genericHilbertFunction_le_of_sectionDeformation (fixed d a e) h f₀ g₀ hf hg
    hr₁ hprev hv hcoker hx hrank

end FrobergFourMixed.PlaneInductionTuple

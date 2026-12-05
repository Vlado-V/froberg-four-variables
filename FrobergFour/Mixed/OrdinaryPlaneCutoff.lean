module

public import FrobergFour.Mixed.PlanePairRegularUpper
public import FrobergFour.Mixed.CutoffBranches

/-! The ordinary two-equation plane range of the degree induction. -/

@[expose] public section

noncomputable section

namespace FrobergFourMixed

open FrobergFour.Mixed
open scoped BigOperators

/-- The two smallest degrees in the tail are written with their actual indices, so the
split of any sorted tuple can be used without changing the generic coefficient field. -/
private theorem planePair_ordinary_upper_indexed {r m t : ℕ}
    (d : Fin 2 → ℕ) (e : Fin r → ℕ) (hr : 2 ≤ r) (hm : m < r)
    (hd : ∀ i, 2 ≤ d i) (hdorder : d 0 ≤ d 1) (hde : d 1 ≤ e ⟨0,by omega⟩)
    (he : Monotone e) (ht : ciSectionSocle (d 0) (d 1) ≤ t)
    (hact : ∀ i, e i < t) (hmiddle : 2*t+4 ≤ d 0+d 1+e ⟨0,by omega⟩+e ⟨1,by omega⟩)
    (hprior : ∀ w < t, 0 < predictionCoefficient 4 (Fin.append d e) w)
    (hind : SmallerDegreeFormula (Fin.append d e)) (hdefect : NegativePlaneDefect d e hm t) :
    genericHilbertFunction 4 (Fin.append d e) t ≤ predictedHilbertFunction 4 (Fin.append d e) t := by
  rcases r with _ | (_ | r)
  · omega
  · omega
  · exact planePair_ordinary_upper_via_regular_quotient d e hm hd hdorder hde he ht hact hmiddle
      hprior hind hdefect

theorem NonlinearDegreeTest.ordinaryPlaneDefectBound {s t : ℕ} {D : Fin (4+(s+2)) → ℕ}
    (h : NonlinearDegreeTest D t)
    (hmid : 2*t ≤ ∑ i : Fin 4, (D (i.castAdd (s+2))-1))
    (hstable : degreeAt D 0 + degreeAt D 1 - 2 ≤ t) :
    PlaneDefectBound D (by omega : 2 ≤ 4+(s+2)) t := by
  intro m hm hdef
  have hp : 2 ≤ 4+(s+2) := by omega
  let d := planeRetainedDegrees D hp
  let e := planeTailDegrees D hp
  let σ := finCongr (Nat.add_sub_of_le hp)
  have hsplit : Fin.append d e = D ∘ σ := append_planeRetained_tail D hp
  have hsum : (∑ i, Fin.append d e i) = ∑ i, D i := by rw [hsplit]; exact Equiv.sum_comp σ D
  have hin : SmallerDegreeFormula (Fin.append d e) := fun r g hg hl => h.induction r g hg (hl.trans_eq hsum)
  have hprior (w : ℕ) (hw : w < t) : 0 < predictionCoefficient 4 (Fin.append d e) w := by
    rw [hsplit, predictionCoefficient, predictionSeries_reindex]
    apply predictionCoefficient_pos_of_lt_firstNonpositive (by omega : 4 ≤ 4+(s+2)) D
    rcases h.cutoff with hc | hc <;> omega
  have hr : 2 ≤ 4+(s+2)-2 := by omega
  have hd (i) : 2 ≤ d i := h.minimum (i.castLE hp)
  have hf (i : Fin 2) : d i = degreeAt D i.val := (degreeAt_fin D (i.castLE hp)).symm
  have heq (i : Fin (4+(s+2)-2)) : e i = degreeAt D (2+i.val) := tailDegree_eq_degreeAt D hp i
  have h₀ : e ⟨0, by omega⟩ = degreeAt D 2 := heq ⟨0,by omega⟩
  have h₁ : e ⟨1, by omega⟩ = degreeAt D 3 := heq ⟨1,by omega⟩
  have hd₀ : d 0 = degreeAt D 0 := hf 0
  have hd₁ : d 1 = degreeAt D 1 := hf 1
  have horder : d 0 ≤ d 1 := by rw [hd₀,hd₁]; exact degreeAt_mono h.sorted (by omega) (by omega)
  have hde : d 1 ≤ e ⟨0,by omega⟩ := by rw [hd₁,h₀]; exact degreeAt_mono h.sorted (by omega) (by omega)
  have hstable' : ciSectionSocle (d 0) (d 1) ≤ t := by rwa [ciSectionSocle,hd₀,hd₁]
  have hmid' : 2*t+4 ≤ d 0+d 1+e ⟨0,by omega⟩+e ⟨1,by omega⟩ := by
    rw [hd₀,hd₁,h₀,h₁, ← firstFour_sum_at D h.minimum]
    omega
  have he : Monotone e := fun i j hij => h.sorted (show planeTailIndex hp i ≤ planeTailIndex hp j from
    Nat.add_le_add_left hij 2)
  have hact (i) : e i < t := h.active (planeTailIndex hp i)
  have hh := planePair_ordinary_upper_indexed d e hr hm hd horder hde he hstable'
    hact hmid' hprior hin hdef
  rwa [hsplit,genericHilbertFunction_reindex,predictedHilbertFunction_reindex] at hh

end FrobergFourMixed

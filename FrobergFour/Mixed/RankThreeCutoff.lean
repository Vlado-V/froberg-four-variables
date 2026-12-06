module

public import FrobergFour.Mixed.CutoffBranches

/-! The revised middle-degree case split and its place in the four-variable proof. -/

@[expose] public section

noncomputable section

open scoped BigOperators

namespace FrobergFourMixed

open Finset

universe u

/-- The degree data for the rank-three bundle construction of Proposition 4.1.
Here `h` counts the initial degrees at most the upper half of `t`, and the
sum over that prefix is the weight `K` of the manuscript. -/
structure RankThreeMiddleCase (r t : ℕ) (d : ℕ → ℕ) : Prop where
  first_three : t + 3 < d 0 + d 1 + d 2
  first_six : (∑ i ∈ range 6, d i) ≤ 3 * t + 4
  split : ∃ h, 1 ≤ h ∧ h ≤ r ∧
    (∀ i < h, d i ≤ pfaffianHalf t) ∧ (∀ i < r, h ≤ i → pfaffianHalf t < d i) ∧
    ((∑ i ∈ range h, (pfaffianHalf t + 1 - d i)) < pfaffianHalf t + 1 ∨ 4 ≤ h)

private theorem exists_initial_segment (r p : ℕ) (d : ℕ → ℕ)
    (hord : ∀ ⦃i j⦄, i ≤ j → j < r → d i ≤ d j) :
    ∃ h, h ≤ r ∧ (∀ i < h, d i ≤ p) ∧ (∀ i < r, h ≤ i → p < d i) := by
  let existsEnd : ∃ i, r ≤ i ∨ p < d i := ⟨r, Or.inl le_rfl⟩
  let h := Nat.find existsEnd
  have hle : h ≤ r := Nat.find_min' existsEnd (Or.inl le_rfl)
  refine ⟨h, hle, ?_, ?_⟩
  · intro i hi
    have hnot := Nat.find_min existsEnd hi
    omega
  · intro i hi hhi
    have hend : r ≤ h ∨ p < d h := Nat.find_spec existsEnd
    exact (hend.resolve_left (by omega)).trans_le (hord hhi hi)

/-- The first-six bound selects high-degree interpolation, the exceptional
plane-section range (3.1), or the rank-three kernel bundle construction. -/
theorem rankThreeCases {r t : ℕ} {d : ℕ → ℕ}
    (hr : 6 ≤ r) (hord : ∀ ⦃i j⦄, i ≤ j → j < r → d i ≤ d j)
    (hmin : ∀ i < r, 2 ≤ d i)
    (hS : (∑ i ∈ range 6, d i) ≤ 3 * t + 4) :
    d 0 + d 1 + d 2 ≤ t + 3 ∨ PointRangeCase t d ∨ RankThreeMiddleCase r t d := by
  let p := pfaffianHalf t
  let n := p + 1
  have ⟨ht, hp⟩ : t ≤ 2 * p ∧ 2 * p ≤ t + 1 := pfaffianHalf_bounds t
  by_cases hhigh : d 0 + d 1 + d 2 ≤ t + 3
  · exact Or.inl hhigh
  right
  have hS3 : 2 * n < d 0 + d 1 + d 2 := by dsimp [n]; omega
  obtain ⟨h, hle, hlo, hhi⟩ := exists_initial_segment r p d hord
  have hh : 1 ≤ h := by
    by_contra hh
    have hsum : 6 * n ≤ ∑ i ∈ range 6, d i := by
      calc
        6 * n = ∑ _i ∈ range 6, n := by simp
        _ ≤ _ := Finset.sum_le_sum fun i hi => hhi i (by have := mem_range.mp hi; omega)
          (by omega)
    dsimp [n] at hsum
    omega
  let K := ∑ i ∈ range h, (n - d i)
  by_cases hbundle : K < n ∨ 4 ≤ h
  · exact Or.inr ⟨lt_of_not_ge hhigh, hS, h, hh, hle, hlo, hhi, hbundle⟩
  left
  have hK : n ≤ K := by omega
  have hsmall : h < 4 := by omega
  have hd0 := hmin 0 (by omega)
  have hd1 := hmin 1 (by omega)
  have hh2 : h = 2 := by
    by_contra hne
    rcases (show h = 1 ∨ h = 3 by omega) with rfl | rfl
    · change n ≤ ∑ i ∈ range 1, (n - d i) at hK
      simp at hK
      dsimp [n] at hK
      omega
    · have h0 := hlo 0 (by decide)
      have h1 := hlo 1 (by decide)
      have h2 := hlo 2 (by decide)
      change n ≤ ∑ i ∈ range 3, (n - d i) at hK
      norm_num only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at hK
      dsimp [n] at hK hS3
      omega
  subst h
  have h0 := hlo 0 (by decide)
  have h1 := hlo 1 (by decide)
  change n ≤ ∑ i ∈ range 2, (n - d i) at hK
  norm_num only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at hK
  dsimp [n] at hK hS3
  constructor <;> unfold FrobergFour.Mixed.ciSectionSocle <;> omega

/-- Proposition 3.2 for the finite tuple used by the main induction. -/
theorem rankThreeCases_of_geometricRanges {s : ℕ} (D : Fin (4+(s+2)) → ℕ) {t : ℕ}
    (hSort : Monotone D) (hmin : ∀ i, 2 ≤ D i)
    (hsum : (∑ i : Fin 4, D (i.castAdd (s+2))) +
      D (Fin.natAdd 4 (0 : Fin (s+2))) + D (Fin.natAdd 4 (1 : Fin (s+2))) ≤ 3*t+4) :
    D 0 + D 1 + D 2 ≤ t + 3 ∨
      PointRangeCase t (degreeAt D) ∨ RankThreeMiddleCase (4+(s+2)) t (degreeAt D) := by
  have hS : (∑ i ∈ range 6, degreeAt D i) ≤ 3 * t + 4 := by rwa [firstSix_degreeAt_sum]
  rcases rankThreeCases (d := degreeAt D) (by omega : 6 ≤ 4+(s+2))
      (fun {_ _} hi hj => degreeAt_mono hSort hi hj)
      (fun i hi => by simpa only [degreeAt_fin D ⟨i,hi⟩] using hmin ⟨i,hi⟩) hS with h | h
  · left
    have h₀ : degreeAt D 0 = D 0 := degreeAt_fin D 0
    have h₁ : degreeAt D 1 = D 1 := degreeAt_fin D 1
    have h₂ : degreeAt D 2 = D 2 := degreeAt_ofNat D 2 (by omega)
    rwa [h₀, h₁, h₂] at h
  · exact Or.inr h

private theorem NonlinearDegreeTest.resolve_plane_defect {s p t : ℕ} {D : Fin (4+(s+2)) → ℕ}
    (h : NonlinearDegreeTest D t) (hp : p ≤ 4+(s+2)) (hp3 : p < 3)
    (hpairs : ∀ i j : Fin ((4+(s+2))-p), i < j →
      t+2 ≤ planeTailDegrees D hp i + planeTailDegrees D hp j)
    (hbound : PlaneDefectBound D hp t) :
    genericHilbertFunction 4 D t ≤ predictedHilbertFunction 4 D t := by
  have hpos : 0 < t := Nat.zero_lt_of_lt (h.active 0)
  rcases cutoff_plane_bound_or_defect D (by omega) hp hp3 h.cutoff h.minimum hpos
    h.induction hpairs with upper | ⟨m, hm, defect⟩
  · exact upper
  · exact hbound m hm defect

/-- Assemble the full theorem from the rank-three specialization and the
three plane incidence bounds in Sections 6 and 7. -/
theorem mainStatement_of_rankThree_and_plane_bounds
    (bundle : ∀ {s t : ℕ} (D : Fin (4+(s+2)) → ℕ), NonlinearDegreeTest D t →
      RankThreeMiddleCase (4+(s+2)) t (degreeAt D) →
      genericHilbertFunction 4 D t ≠ 0 → genericFirstKoszulHomology 4 D t = 0)
    (fullPlane : ∀ {s t : ℕ} (D : Fin (4+(s+2)) → ℕ), NonlinearDegreeTest D t →
      FullPlaneInterpolationCase (4+(s+2)) t (degreeAt D) →
      PlaneDefectBound D (by omega : 2 ≤ 4+(s+2)) t)
    (ordinary : ∀ {s t : ℕ} (D : Fin (4+(s+2)) → ℕ), NonlinearDegreeTest D t →
      2*t ≤ (∑ i : Fin 4, (D (i.castAdd (s+2))-1)) →
      degreeAt D 0 + degreeAt D 1 - 2 ≤ t → PlaneDefectBound D (by omega : 2 ≤ 4+(s+2)) t)
    (curve : ∀ {s t : ℕ} (D : Fin (4+(s+2)) → ℕ), NonlinearDegreeTest D t →
      t < degreeAt D 0 + degreeAt D 1 - 2 → PlaneDefectBound D (by omega : 1 ≤ 4+(s+2)) t) :
    MainStatement.{u} := by
  apply mainStatement_of_plane_and_pfaffian_bounds FrobergFour.Mixed.Ternary.genericHilbertFunction_ternary
  intro s D hsort hind t hcut hmin hact hearly hcases
  let ctx : NonlinearDegreeTest D t := ⟨hsort, hind, hcut, hmin, hact, hearly⟩
  rcases hcases with hsum | hmid
  · rcases rankThreeCases_of_geometricRanges D hsort hmin hsum with high | hpoint | hbundle
    · exact genericHilbertFunction_high_at_cutoff D hcut (fun i => by have := hmin i; omega)
        (fun i => (hact i).le) high
    · have hfull := hpoint.fullPlaneInterpolation (by omega : 2 < 4+(s+2))
        (fun {_ _} hij hj => degreeAt_mono hsort hij hj)
        (fun i hi => by simpa only [degreeAt, dite_eq_left hi] using hmin ⟨i, hi⟩)
        (fun i hi => by simpa only [degreeAt, dite_eq_left hi] using hact ⟨i, hi⟩)
      exact ctx.of_full_plane_interpolation hfull (fullPlane D ctx hfull)
    · by_cases hzero : genericHilbertFunction 4 D t = 0
      · exact ctx.upper_of_pfaffian_vanishing (Or.inl hzero)
      · exact ctx.upper_of_pfaffian_vanishing (Or.inr (bundle D ctx hbundle hzero))
  · by_cases stable : degreeAt D 0 + degreeAt D 1 - 2 ≤ t
    · exact ctx.resolve_plane_defect (by omega : 2 ≤ 4+(s+2)) (by decide)
        (cutoff_midpoint_tail_pairs hsort hmin hmid) (ordinary D ctx hmid stable)
    · exact ctx.resolve_plane_defect (by omega : 1 ≤ 4+(s+2)) (by decide)
        (cutoff_curve_tail_pairs hsort (lt_of_not_ge stable)) (curve D ctx (lt_of_not_ge stable))

end FrobergFourMixed

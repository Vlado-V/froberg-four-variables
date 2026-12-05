module

public import FrobergFour.Mixed.OrdinaryPlaneBound
public import FrobergFour.Mixed.PlanePairRegularTransport
public import FrobergFour.Mixed.PlanePairCoefficients
public import FrobergFour.Mixed.PlanePairRegularAnnihilator
public import FrobergFour.Mixed.PlaneRankFromContraction
import Lean.Elab.Tactic.Omega

/-! Maximal rank in the ordinary plane case via the quotient by the first
regular homogeneous annihilator. -/

@[expose] public section

noncomputable section

namespace FrobergFourMixed

open FrobergFour.Mixed PlaneInductionTuple Module HomogeneousLocalization

attribute [local instance] homogeneousAwayAlgebra

abbrev regularRetainedOnPlane {m k : ℕ} (d : Fin 2 → ℕ) (a : Fin m → ℕ) (l : Fin k → ℕ)
    (i : Fin m) : sectionGrade d a l (a i) :=
  quotientGradeMap (grade d a l) (sectionIdeal d a l) (a i) (f d a l i)

private theorem gradedMultiplyAt_val {K A : Type*} [Field K] [CommRing A] [Algebra K A]
    (G : ℕ → Submodule K A) [GradedAlgebra G] {i j t : ℕ}
    (w : G i) (hw : i+j=t) (x : G j) : (gradedMultiplyAt G w hw x).val = w.val*x.val := by
  subst t
  rfl

private theorem complementary_cast {K A : Type*} [Field K] [CommRing A] [Algebra K A]
    (G : ℕ → Submodule K A) {i c t : ℕ} (h : i+c=t) (x : G (t-i)) :
    ∃ y : G c, y.val = x.val := by
  refine ⟨⟨x.val, ?_⟩, rfl⟩
  simpa only [show t-i=c by omega] using x.property

set_option maxHeartbeats 3500000 in
set_option maxRecDepth 2048 in
/-- The revised ordinary plane argument, in the fixed pair's product
coordinates and with the algebraically independent retained pair. -/
theorem planePair_ordinary_rank_of_regular_quotient {s m t : ℕ}
    (d : Fin 2 → ℕ) (e : Fin (s+2) → ℕ) (hm : m < s+2) (htwo : 2 ≤ t)
    (hretain : 2 ≤ m) (hd : ∀ i, 2 ≤ d i) (hdorder : d 0 ≤ d 1) (hde : d 1 ≤ e 0)
    (he : Monotone e) (ht : ciSectionSocle (d 0) (d 1) ≤ t)
    (hact : ∀ i, e i < t) (hmiddle : 2*t+4 ≤ d 0+d 1+e 0+e 1) :
    let a := planeRetainedDegrees e hm.le
    let l := loweredMoving e hm.le
    let pick (i : Fin 2) : Fin m := i.castLE hretain
    ∀ (C : GradedMultiplicationCoordinates (sectionGrade d a l) (PlanePairBase d a l)),
      AlgebraicIndependent (PlanePairBase d a l)
        (retainedGradedCoefficients C (a ∘ pick) (fun i => regularRetainedOnPlane d a l (pick i))) →
    PlaneRankAt d e hm.le htwo hact := by
  classical
  intro a l pick C hind
  let c (i : Fin m) := t-1-a i
  let b (j : Fin (s+2-m)) := t-1-l j
  let w := 1+(t-2)
  have hw : 1+w = t := by dsimp [w]; omega
  have hf : ∀ i, a i+c i=w := retainedCofactorDegree e hm.le htwo hact
  have hg : ∀ j, l j+b j=w := loweredCofactorDegree e hm.le htwo hact
  let q := t-e ⟨m, hm⟩
  obtain ⟨_, _, hq₀, hq₀', hq₁, hq₁', htail⟩ :=
    planePair_ordinary_contraction_range d e hm hretain hdorder hde he ht hact hmiddle
  have hdpos (i : Fin 2) : 0 < d i := (by decide : 0 < 2).trans_le (hd i)
  let K := F d a l
  let _ : Infinite K := Infinite.of_injective (algebraMap ℚ K) (algebraMap ℚ K).injective
  let G := sectionGrade d a l
  let hdchart := planeChartCoordinate_mem d a l
  let ev := dehomogenize G hdchart
  obtain ⟨_, hreg, hz⟩ := planePairChart_data d a l hdpos
  have hts : d 0+d 1 ≤ t+2 := by
    unfold ciSectionSocle at ht
    omega
  have hae (i : Fin 2) : a (pick i) = e (i.castLE (show 2 ≤ s+2 by omega)) := rfl
  have hv₀ : a (pick 0) = e 0 := rfl
  have hv₁ : a (pick 1) = e 1 := by
    rw [hae]
    apply congrArg e
    apply Fin.ext
    exact (Nat.mod_eq_of_lt (by omega)).symm
  have had (i : Fin 2) : a (pick i) ≤ t := (hact _).le
  have hqd : ∀ i : Fin 2, q ≤ a (pick i) := by
    rw [Fin.forall_fin_two, hv₀, hv₁]
    have h₀ := hact 0
    have h₁ := hact 1
    dsimp only [q]
    omega
  have hqc : ∀ i : Fin 2, q ≤ t-a (pick i) := by
    rw [Fin.forall_fin_two, hv₀, hv₁]
    exact ⟨hq₀, hq₁⟩
  have hqb : q + d 1 ≤ t := by
    have h₀ := hact 0
    dsimp only [q]
    omega
  have hs : Function.Surjective (ev (1+w)) := by
    apply dehomogenize_surjective_of_reduction_zero G hdchart hz
    rwa [hw]
  change PlaneRank d a l hf hg
  apply planeRank_of_chart_contractions d a l hf hg hdchart hreg hs
  intro φ hφ hret j x hx hxann
  have hφ' : φ.comp (ev (1+w)) ≠ 0 := by
    intro h
    apply hφ
    exact (LinearMap.dualMap_injective_of_surjective hs) (by simpa only [LinearMap.dualMap_apply', map_zero] using h)
  let toTarget : G t →ₗ[K] G (1+w) := (LinearEquiv.ofEq _ _ (congrArg G hw.symm)).toLinearMap
  let psi : Dual K (G t) := (φ.comp (ev (1+w))).comp toTarget
  have hpsi : psi ≠ 0 := by
    intro h
    apply hφ'
    exact (LinearMap.dualMap_injective_of_surjective (LinearEquiv.ofEq _ _ (congrArg G hw.symm)).surjective)
      (by simpa only [LinearMap.dualMap_apply', map_zero] using h)
  have hpsival (z : G t) : (toTarget z).val = z.val := by
    change ((LinearEquiv.ofEq _ _ (congrArg G hw.symm)) z).val = _
    rw [LinearEquiv.coe_ofEq_apply]
  have hann (i : Fin 2) : (regularRetainedOnPlane d a l (pick i)).val ∈
      apolarIdeal (extendGradedFunctional G psi) := by
    let hfc : ∀ i, a i + (1+c i) = 1+w := fun i => by have := hf i; omega
    let A := retainedPlaneMultiplication (grade d a l) (H d a l) (f d a l) hfc
    let g := regularRetainedOnPlane d a l
    apply (mem_gradedApolarIdeal_iff G psi (g (pick i)).property (had i)).mpr
    intro z
    obtain ⟨p, hp⟩ := complementary_cast G ((hfc (pick i)).trans hw) z
    let u : (j : Fin m) → G (1+c j) := Pi.single (pick i) p
    have hval : (A u).val = (g (pick i)).val * z.val := by
      change (gradedFamilyMultiplication G g hfc u).val = _
      rw [gradedFamilyMultiplication_val, Finset.sum_eq_single (pick i)]
      · simp [u, hp]
      · intro j _ hj
        simp [u, Pi.single_eq_of_ne hj]
      · simp
    let prod := gradedBilinearProduct G (Nat.add_sub_of_le (had i)) (g (pick i)) z
    change (extendGradedFunctional G psi) prod.val = 0
    rw [extendGradedFunctional_apply_coe]
    have hprod : toTarget prod = A u := by
      apply Subtype.ext
      rw [hpsival, hval]
      rfl
    change φ (ev (1+w) (toTarget prod)) = 0
    rw [hprod]
    exact hret (A u) (LinearMap.mem_range_self A u)
  obtain ⟨z, rfl⟩ := hx
  have hb : b j = t-planeTailDegrees e hm.le j := by
    have := hact (planeTailIndex hm.le j)
    have hpos : 0 < planeTailDegrees e hm.le j := (hdpos 1).trans_le
      (hde.trans (he (Fin.zero_le (planeTailIndex hm.le j))))
    change t-1-(planeTailDegrees e hm.le j-1) = _
    omega
  have hbq : b j ≤ q := hb.symm ▸ htail j
  have hbt : b j ≤ t := by have := hg j; omega
  have hzann : z.val ∈ apolarIdeal (extendGradedFunctional G psi) := by
    apply (mem_gradedApolarIdeal_iff G psi z.property hbt).mpr
    intro r
    let hu : b j + (1+l j) = t := by have := hg j; omega
    obtain ⟨u, huval⟩ := complementary_cast G hu r
    let prod := gradedBilinearProduct G (Nat.add_sub_of_le hbt) z r
    change (extendGradedFunctional G psi) prod.val = 0
    rw [extendGradedFunctional_apply_coe]
    let hm : (1+l j) + b j = 1+w := by have := hg j; omega
    have hprod : toTarget prod = gradedMultiplyAt G u hm z := by
      apply Subtype.ext
      rw [hpsival, gradedMultiplyAt_val]
      change z.val * r.val = _
      rw [huval, mul_comm]
    change φ (ev (1+w) (toTarget prod)) = 0
    rw [hprod, dehomogenize_gradedMultiplyAt]
    exact hxann (ev (1+l j) u) (LinearMap.mem_range_self _ _)
  have hfull := graded_contractions_full_of_regular_quotient G C
    (planePairDegreeZero_isUnit d a l) (fun _ _ Y hY => planePairHomogeneous_mem_nonZeroDivisors d a l hdpos Y hY)
    (fun ψ hψ _ _ h₁ h₂ h₃ => planePairContractionRank_le_of_complement d a l ψ hψ h₁ h₂ h₃)
    (fun j hj hq Y hY => planePairRegularQuotient_finrank_le_preceding d a l hdpos hdorder hts hj
      (by omega) Y hY)
    (a ∘ pick) had hqd hqc (fun i => regularRetainedOnPlane d a l (pick i)) hind psi hpsi hann
  rw [hfull (b j) hbq z hzann, map_zero]

end FrobergFourMixed

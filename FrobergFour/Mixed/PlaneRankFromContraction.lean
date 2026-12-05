module

public import FrobergFour.Mixed.PlaneSplitRank
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-! Directional pairings give maximal rank on the actual lower-relation space. -/

@[expose] public section

noncomputable section

open scoped BigOperators

namespace FrobergFour.Mixed

open Module LinearMap

section LinearFamily

variable {K U X Z : Type*} [Field K] [Infinite K]
  [AddCommGroup U] [Module K U] [AddCommGroup X] [Module K X]
  [AddCommGroup Z] [Module K Z] [FiniteDimensional K Z]

/-- At a parameter of maximal rank the cokernel annihilates every first-order
direction on the kernel. -/
theorem direction_pairing_eq_zero_of_maximalRank (B : U →ₗ[K] X →ₗ[K] Z) (u v : U)
    (hmax : ∀ w, finrank K (B w).range ≤ finrank K (B u).range) (x : X)
    (hx : x ∈ (B u).ker) (φ : Module.Dual K Z) (hφ : ∀ y ∈ (B u).range, φ y = 0) :
    φ (B v x) = 0 := by
  by_contra hne
  let D := firstOrderMap (B u) (B v)
  have hD : D ⟨x, hx⟩ ≠ 0 := by
    intro h
    apply hne
    apply hφ
    exact (Submodule.Quotient.mk_eq_zero _).mp h
  have hpos : 0 < finrank K D.range := by
    apply Module.finrank_pos_iff.mpr
    exact ⟨⟨0, ⟨D ⟨x, hx⟩, LinearMap.mem_range_self _ _⟩,
      fun h => hD (congrArg Subtype.val h).symm⟩⟩
  obtain ⟨s, hs⟩ := (eventually_rank_pencil_ge (B u) (B v)).exists
  change finrank K (B u).range + finrank K D.range ≤ finrank K (B u + s • B v).range at hs
  rw [← B.map_smul, ← B.map_add] at hs
  have hle := hs.trans (hmax (u + s • v))
  omega

/-- Independent directions detecting every nonzero source vector against every
nonzero target functional force an injective or surjective member. -/
theorem exists_injective_or_surjective_of_contractions (B : U →ₗ[K] X →ₗ[K] Z)
    (hcontract : ∀ φ : Module.Dual K Z, φ ≠ 0 → ∀ x : X, x ≠ 0 →
      ∃ v : U, φ (B v x) ≠ 0) :
    ∃ u : U, Function.Injective (B u) ∨ Function.Surjective (B u) := by
  classical
  let attainable (r : ℕ) := ∃ u : U, finrank K (B u).range = r
  let r := Nat.findGreatest attainable (finrank K Z)
  have h₀ : attainable (finrank K (B 0).range) := ⟨0, rfl⟩
  obtain ⟨u, hu⟩ := Nat.findGreatest_spec (Submodule.finrank_le (B 0).range) h₀
  change finrank K (B u).range = r at hu
  have hmax (v : U) : finrank K (B v).range ≤ finrank K (B u).range := by
    rw [hu]
    exact Nat.le_findGreatest (Submodule.finrank_le (B v).range) ⟨v, rfl⟩
  refine ⟨u, ?_⟩
  by_cases hinj : Function.Injective (B u)
  · exact Or.inl hinj
  by_cases hsurj : Function.Surjective (B u)
  · exact Or.inr hsurj
  exfalso
  obtain ⟨x, hx, hx₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (mt LinearMap.ker_eq_bot.mp hinj)
  have hproper : (B u).range < ⊤ := lt_top_iff_ne_top.mpr (mt LinearMap.range_eq_top.mp hsurj)
  obtain ⟨φ, hφ, hvanish⟩ := (B u).range.exists_dual_map_eq_bot_of_lt_top hproper inferInstance
  have hzero (y : Z) (hy : y ∈ (B u).range) : φ y = 0 := by
    have hh : φ y ∈ (B u).range.map φ := ⟨y, hy, rfl⟩
    rwa [hvanish, Submodule.mem_bot] at hh
  obtain ⟨v, hv⟩ := hcontract φ hφ x hx₀
  exact hv (direction_pairing_eq_zero_of_maximalRank B u v hmax x hx φ hzero)

end LinearFamily

section GradedFamily

variable {K A E I : Type*} [Field K] [Infinite K] [CommRing A] [Algebra K A]
  [CommRing E] [Algebra K E] [Fintype I]
  (G : ℕ → Submodule K A) [GradedAlgebra G]

private def planeVariationFamily {d y : I → ℕ} {t : ℕ} (hdy : ∀ i, d i + y i = t)
    (X : Submodule K (∀ i, G (y i))) (R : Submodule K (G t)) :
    (∀ i, G (d i)) →ₗ[K] X →ₗ[K] (G t ⧸ R) where
  toFun u := (R.mkQ.comp (gradedFamilyMultiplication G u hdy)).domRestrict X
  map_add' u v := by
    apply LinearMap.ext
    intro x
    change R.mkQ (gradedFamilyMultiplication G (u + v) hdy x.val) =
      R.mkQ (gradedFamilyMultiplication G u hdy x.val) +
        R.mkQ (gradedFamilyMultiplication G v hdy x.val)
    rw [← R.mkQ.map_add]
    apply congrArg R.mkQ
    apply Subtype.ext
    simp [gradedFamilyMultiplication_val, add_mul, Finset.sum_add_distrib]
  map_smul' c u := by
    apply LinearMap.ext
    intro x
    change R.mkQ (gradedFamilyMultiplication G (c • u) hdy x.val) =
      c • R.mkQ (gradedFamilyMultiplication G u hdy x.val)
    rw [← R.mkQ.map_smul]
    apply congrArg R.mkQ
    apply Subtype.ext
    simp [gradedFamilyMultiplication_val, Finset.smul_sum]

/-- Full contraction ranks on the evaluated degree pieces imply maximal
rank of the actual graded variation into the retained quotient. -/
theorem exists_gradedPlaneVariation_rank_of_evaluated_contractions
    {d y : I → ℕ} {t : ℕ} (hdy : ∀ i, d i + y i = t)
    [FiniteDimensional K (G t)] [∀ i, FiniteDimensional K (G (y i))]
    (X : Submodule K (∀ i, G (y i))) (R : Submodule K (G t))
    (ev : ∀ v, G v →ₗ[K] E) (hev : ∀ v, Function.Injective (ev v))
    (ht : Function.Surjective (ev t))
    (hmul : ∀ i (u : G (d i)) (x : G (y i)),
      ev t (gradedMultiplyAt G u (hdy i) x) = ev (d i) u * ev (y i) x)
    (hcontract : ∀ φ : Module.Dual K E, φ ≠ 0 → (∀ p ∈ R, φ (ev t p) = 0) →
      ∀ i x, x ∈ (ev (y i)).range →
        (∀ u ∈ (ev (d i)).range, φ (u*x) = 0) → x = 0) :
    ∃ u : ∀ i, G (d i), min (finrank K X) (finrank K (G t ⧸ R)) ≤
      finrank K ((R.mkQ.comp (gradedFamilyMultiplication G u hdy)).domRestrict X).range := by
  classical
  let B := planeVariationFamily G hdy X R
  let e := LinearEquiv.ofBijective (ev t) ⟨hev t, ht⟩
  have hdet : ∀ φ : Module.Dual K (G t ⧸ R), φ ≠ 0 → ∀ x : X, x ≠ 0 →
      ∃ u : ∀ i, G (d i), φ (B u x) ≠ 0 := by
    intro ell hell x hx
    by_contra! hz
    let φ := ell.comp (R.mkQ.comp e.symm.toLinearMap)
    have hq : Function.Surjective (R.mkQ.comp e.symm.toLinearMap) :=
      R.mkQ_surjective.comp e.symm.surjective
    have hφ : φ ≠ 0 := by
      intro hzero
      apply hell
      apply LinearMap.ext
      intro q
      obtain ⟨v, rfl⟩ := hq q
      exact LinearMap.congr_fun hzero v
    have hret (p : G t) (hp : p ∈ R) : φ (ev t p) = 0 := by
      change ell (R.mkQ (e.symm (e p))) = 0
      rw [e.symm_apply_apply, show R.mkQ p = 0 from (Submodule.Quotient.mk_eq_zero _).mpr hp, map_zero]
    have hcomponent (i : I) : x.val i = 0 := by
      apply (ev (y i)).map_eq_zero_iff (hev (y i)) |>.mp
      apply hcontract φ hφ hret i _ (LinearMap.mem_range_self _ _)
      rintro _ ⟨u, rfl⟩
      have hv : ev t (gradedFamilyMultiplication G (Pi.single i u) hdy x.val) =
          ev (d i) u * ev (y i) (x.val i) := by
        unfold gradedFamilyMultiplication
        simp only [LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply, map_sum, hmul]
        rw [Finset.sum_eq_single i]
        · rw [Pi.single_eq_same]
        · intro j _ hj
          simp [Pi.single_eq_of_ne hj]
        · simp
      rw [← hv]
      change ell (R.mkQ (e.symm (e (gradedFamilyMultiplication G (Pi.single i u) hdy x.val)))) = 0
      rw [e.symm_apply_apply]
      exact hz (Pi.single i u)
    exact hx (Subtype.ext (funext hcomponent))
  obtain ⟨u, hu | hu⟩ := exists_injective_or_surjective_of_contractions
    (K := K) (U := ∀ i, G (d i)) (X := X) (Z := G t ⧸ R) B hdet
  · refine ⟨u, ?_⟩
    change min (finrank K X) (finrank K (G t ⧸ R)) ≤ finrank K (B u).range
    rw [LinearMap.finrank_range_of_inj hu]
    exact min_le_left _ _
  · refine ⟨u, ?_⟩
    change min (finrank K X) (finrank K (G t ⧸ R)) ≤ finrank K (B u).range
    rw [LinearMap.range_eq_top.mpr hu, finrank_top]
    exact min_le_right _ _

end GradedFamily

end FrobergFour.Mixed

namespace FrobergFourMixed.PlaneInductionTuple

open FrobergFour.Mixed Module LinearMap

variable {p m k : ℕ} (d : Fin p → ℕ) (a : Fin m → ℕ) (e : Fin k → ℕ)

attribute [local instance] homogeneousAwayAlgebra

/-- Evaluate the three coefficient blocks in the same plane algebra before
checking the directional rank on the actual universal relation space. -/
theorem planeRank_of_evaluated_contractions {E : Type*} [CommRing E] [Algebra (F d a e) E]
    {w : ℕ} {c : Fin m → ℕ} {b : Fin k → ℕ}
    (hf : ∀ i, a i+c i=w) (hg : ∀ j, e j+b j=w) :
    let G := grade d a e
    let P := sectionGrade d a e
    let h := H d a e
    letI := quotientGradedAlgebra G (sectionIdeal d a e) (span_singleton_isHomogeneous G h)
    let hf' : ∀ i, a i + (1 + c i) = 1 + w := fun i => by have := hf i; omega
    let hg' : ∀ j, (1 + e j) + b j = 1 + w := fun j => by have := hg j; omega
    let R := (retainedPlaneMultiplication G h (f d a e) hf').range
    ∀ (ev : ∀ v, P v →ₗ[F d a e] E), (∀ v, Function.Injective (ev v)) →
      Function.Surjective (ev (1+w)) →
      (∀ j (u : P (1+e j)) (x : P (b j)),
        ev (1+w) (gradedMultiplyAt P u (hg' j) x) = ev (1+e j) u * ev (b j) x) →
      (∀ φ : Module.Dual (F d a e) E, φ ≠ 0 → (∀ v ∈ R, φ (ev (1+w) v) = 0) →
        ∀ j x, x ∈ (ev (b j)).range →
          (∀ u ∈ (ev (1+e j)).range, φ (u*x) = 0) → x = 0) →
      PlaneRank d a e hf hg := by
  intro G P h hf' hg' R ev hev ht hmul hcontract
  let _ : GradedAlgebra P := quotientGradedAlgebra G (sectionIdeal d a e)
    (span_singleton_isHomogeneous G h)
  let _ : Infinite (F d a e) := Infinite.of_injective (algebraMap ℚ _) (algebraMap ℚ _).injective
  let _ : ∀ v, FiniteDimensional (F d a e) (P v) :=
    fun v => Module.Finite.of_surjective _ (quotientGradeMap_surjective G (sectionIdeal d a e) v)
  let A := splitGradedMultiplication G (f d a e) (g d a e) hf hg
  let X := (lowerRelationRestriction A (restrictLowerCofactors G h c b)).range
  exact exists_gradedPlaneVariation_rank_of_evaluated_contractions P hg' X R ev hev ht hmul hcontract

/-- Full residue contractions give the required plane rank. The multiplier
form of the hypothesis permits direct use over a tensor-product chart. -/
theorem planeRank_of_residue_contractions {E : Type*} [CommRing E] [Algebra (F d a e) E]
    {w : ℕ} {c : Fin m → ℕ} {b : Fin k → ℕ}
    (hf : ∀ i, a i+c i=w) (hg : ∀ j, e j+b j=w)
    (η : Module.Dual (F d a e) E) (hη : Function.Surjective (residuePairing η)) :
    let G := grade d a e
    let P := sectionGrade d a e
    let h := H d a e
    letI := quotientGradedAlgebra G (sectionIdeal d a e) (span_singleton_isHomogeneous G h)
    let hf' : ∀ i, a i + (1 + c i) = 1 + w := fun i => by have := hf i; omega
    let hg' : ∀ j, (1 + e j) + b j = 1 + w := fun j => by have := hg j; omega
    let R := (retainedPlaneMultiplication G h (f d a e) hf').range
    ∀ (ev : ∀ v, P v →ₗ[F d a e] E), (∀ v, Function.Injective (ev v)) →
      Function.Surjective (ev (1+w)) →
      (∀ j (u : P (1+e j)) (x : P (b j)),
        ev (1+w) (gradedMultiplyAt P u (hg' j) x) = ev (1+e j) u * ev (b j) x) →
      (∀ μ : E, μ ≠ 0 → (∀ v ∈ R, η (μ * ev (1+w) v) = 0) →
        ∀ j, Function.Injective (residueContraction η μ (ev (b j)).range (ev (1+e j)).range)) →
      PlaneRank d a e hf hg := by
  intro G P h hf' hg' R ev hev ht hmul hcontract
  apply planeRank_of_evaluated_contractions d a e hf hg ev hev ht hmul
  intro φ hφ hret j x hx hall
  obtain ⟨μ, hμ⟩ := hη φ
  have hne : μ ≠ 0 := by
    intro hzero
    apply hφ
    simpa [hzero] using hμ.symm
  have hret' (v : P (1+w)) (hv : v ∈ R) : η (μ * ev (1+w) v) = 0 :=
    (LinearMap.congr_fun hμ (ev (1+w) v)).trans (hret v hv)
  let C := residueContraction η μ (ev (b j)).range (ev (1+e j)).range
  have hinj : Function.Injective C := hcontract μ hne hret' j
  have hz : C ⟨x, hx⟩ = 0 := by
    apply LinearMap.ext
    intro u
    change η (μ*x*u.val) = 0
    have hp := LinearMap.congr_fun hμ (u.val*x)
    change η (μ*(u.val*x)) = φ (u.val*x) at hp
    rw [mul_assoc, mul_comm x u.val, hp]
    exact hall u.val u.property
  exact congrArg Subtype.val ((C.map_eq_zero_iff hinj).mp hz)

/-- The homogeneous chart supplies compatible evaluations for the ordinary
plane rank argument. Only the target degree needs to fill the chart. -/
theorem planeRank_of_chart_contractions {w : ℕ} {c : Fin m → ℕ} {b : Fin k → ℕ}
    (hf : ∀ i, a i+c i=w) (hg : ∀ j, e j+b j=w) :
    let G := grade d a e
    let P := sectionGrade d a e
    let h := H d a e
    letI := quotientGradedAlgebra G (sectionIdeal d a e) (span_singleton_isHomogeneous G h)
    let hf' : ∀ i, a i + (1 + c i) = 1 + w := fun i => by have := hf i; omega
    let R := (retainedPlaneMultiplication G h (f d a e) hf').range
    ∀ {L : sectionRing d a e} (hL : L ∈ P 1), L ∈ nonZeroDivisors (sectionRing d a e) →
      Function.Surjective (dehomogenize P hL (1+w)) →
      (∀ φ : Module.Dual (F d a e) (HomogeneousLocalization.Away P L), φ ≠ 0 →
        (∀ v ∈ R, φ (dehomogenize P hL (1+w) v) = 0) →
        ∀ j x, x ∈ (dehomogenize P hL (b j)).range →
          (∀ u ∈ (dehomogenize P hL (1+e j)).range, φ (u*x) = 0) → x = 0) →
      PlaneRank d a e hf hg := by
  intro G P h hf' R L hL hreg ht hcontract
  let _ : GradedAlgebra P := quotientGradedAlgebra G (sectionIdeal d a e)
    (span_singleton_isHomogeneous G h)
  apply planeRank_of_evaluated_contractions d a e hf hg (dehomogenize P hL)
    (dehomogenize_injective P hL hreg) ht _ hcontract
  intro j u x
  exact dehomogenize_gradedMultiplyAt P hL u _ x

end FrobergFourMixed.PlaneInductionTuple

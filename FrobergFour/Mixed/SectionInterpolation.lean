module

public import FrobergFour.Mixed.DeformationRank
public import FrobergFour.Mixed.BinaryCIResidue
public import FrobergFour.Mixed.PlaneMultiplication
public import FrobergFour.Mixed.ResidueLocalization
public import Mathlib.Data.Nat.Find

/-! In the full-interpolation branches of Section 5, the multiplier for each
lowered cofactor can vary over the entire finite chart field. This forces the
plane variation to have maximal rank. -/

@[expose] public section

namespace FrobergFour.Mixed

open Module LinearMap

variable {K E X Z ι : Type*} [Field K] [Field E] [Algebra K E] [Fintype ι]
  [AddCommGroup X] [Module K X] [AddCommGroup Z] [Module K Z]

/-- Multiply the evaluated cofactors by independent values in the point field,
and take the class in the retained quotient. -/
noncomputable def fieldInterpolationMap (eX : X →ₗ[K] (ι → E)) (q : E →ₗ[K] Z)
    (u : ι → E) : X →ₗ[K] Z :=
  ∑ i, q.comp ((LinearMap.mul K E (u i)).comp ((LinearMap.proj i).comp eX))

theorem fieldInterpolationMap_apply (eX : X →ₗ[K] (ι → E)) (q : E →ₗ[K] Z)
    (u : ι → E) (x : X) :
    fieldInterpolationMap eX q u x = q (∑ i, u i * eX x i) := by
  simp [fieldInterpolationMap, map_sum]

private theorem fieldInterpolationMap_add_smul (eX : X →ₗ[K] (ι → E)) (q : E →ₗ[K] Z)
    (u v : ι → E) (s : K) :
    fieldInterpolationMap eX q (u + s • v) =
      fieldInterpolationMap eX q u + s • fieldInterpolationMap eX q v := by
  apply LinearMap.ext
  intro x
  simp [fieldInterpolationMap_apply, add_mul, Finset.sum_add_distrib,
    Finset.smul_sum]

/-- Full interpolation gives a parameter choice with maximal rank. The proof
uses a first-order rank increase in a single coefficient direction at a
parameter of largest rank. -/
theorem exists_fullInterpolation_maximalRank [Infinite K] [FiniteDimensional K Z]
    (eX : X →ₗ[K] (ι → E)) (heX : Function.Injective eX) (q : E →ₗ[K] Z)
    (hq : Function.Surjective q) :
    ∃ u : ι → E, Function.Injective (fieldInterpolationMap eX q u) ∨
      Function.Surjective (fieldInterpolationMap eX q u) := by
  classical
  let F := fieldInterpolationMap eX q
  let attainable (r : ℕ) := ∃ u : ι → E, finrank K (F u).range = r
  let r := Nat.findGreatest attainable (finrank K Z)
  have hr0 : attainable (finrank K (F 0).range) := ⟨0, rfl⟩
  obtain ⟨u, hu⟩ := Nat.findGreatest_spec (Submodule.finrank_le (F 0).range) hr0
  change finrank K (F u).range = r at hu
  have hmax (v : ι → E) : finrank K (F v).range ≤ finrank K (F u).range := by
    rw [hu]
    exact Nat.le_findGreatest (Submodule.finrank_le (F v).range) ⟨v, rfl⟩
  refine ⟨u, ?_⟩
  by_cases hinj : Function.Injective (F u)
  · exact Or.inl hinj
  by_cases hsurj : Function.Surjective (F u)
  · exact Or.inr hsurj
  exfalso
  have hker := mt LinearMap.ker_eq_bot.mp hinj
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  have hxe : eX x ≠ 0 := by
    intro h
    apply hx0
    exact heX (h.trans eX.map_zero.symm)
  obtain ⟨i, hi⟩ : ∃ i : ι, eX x i ≠ 0 := by
    by_contra! h
    exact hxe (funext h)
  have hproper := mt LinearMap.range_eq_top.mp hsurj
  obtain ⟨z, hz⟩ := IsConcreteLE.exists_of_lt (lt_top_iff_ne_top.mpr hproper)
  obtain ⟨e, he⟩ := hq z
  let v : ι → E := Pi.single i (e / eX x i)
  have hvar : F v x = z := by
    change fieldInterpolationMap eX q v x = z
    rw [fieldInterpolationMap_apply, Finset.sum_eq_single i]
    · simpa [v, div_mul_cancel₀ _ hi] using he
    · intro j _ hj
      simp [v, Pi.single_eq_of_ne hj]
    · simp
  let D := firstOrderMap (F u) (F v)
  have hd : D ⟨x, hx⟩ ≠ 0 := by
    intro h
    apply hz.2
    change (F u).range.mkQ (F v x) = 0 at h
    rw [hvar] at h
    exact (Submodule.Quotient.mk_eq_zero _).mp h
  have hD : 0 < finrank K D.range := by
    apply Module.finrank_pos_iff.mpr
    exact ⟨⟨0, ⟨D ⟨x, hx⟩, LinearMap.mem_range_self _ _⟩,
      fun h => hd (congrArg Subtype.val h).symm⟩⟩
  obtain ⟨s, hs⟩ := (eventually_rank_pencil_ge (F u) (F v)).exists
  change finrank K (F u).range + finrank K D.range ≤ finrank K (F u + s • F v).range at hs
  rw [← fieldInterpolationMap_add_smul] at hs
  change finrank K (F u).range + finrank K D.range ≤ finrank K (F (u + s • v)).range at hs
  have hm := hs.trans (hmax (u + s • v))
  omega

/-- The finrank form of maximal rank used in the plane deformation theorem. -/
theorem exists_fullInterpolation_rank_ge [Infinite K] [FiniteDimensional K X]
    [FiniteDimensional K Z] (eX : X →ₗ[K] (ι → E)) (heX : Function.Injective eX)
    (q : E →ₗ[K] Z) (hq : Function.Surjective q) :
    ∃ u : ι → E, min (finrank K X) (finrank K Z) ≤ finrank K (fieldInterpolationMap eX q u).range := by
  obtain ⟨u, hu | hu⟩ := exists_fullInterpolation_maximalRank eX heX q hq
  · exact ⟨u, by rw [LinearMap.finrank_range_of_inj hu]; exact min_le_left _ _⟩
  · exact ⟨u, by rw [LinearMap.range_eq_top.mpr hu, finrank_top]; exact min_le_right _ _⟩

section Graded

open HomogeneousLocalization
open FrobergFourMixed (dehomogenize dehomogenize_injective dehomogenize_mul
  dehomogeneousPiece_mono dehomogeneousPiece_top dehomogeneousPiece_nat
  reductionMap gradeStep_surjective_of_reduction_zero homogeneousAwayAlgebra)

attribute [local instance] homogeneousAwayAlgebra

variable {P : Type*} [CommRing P] [Algebra K P]
  (G : ℕ → Submodule K P) [GradedAlgebra G] {L : P} (hL : L ∈ G 1)

/-- Every degree at least the last nonzero degree in the Artinian reduction
fills the homogeneous chart. -/
theorem dehomogenize_surjective_of_reduction_zero {s j : ℕ}
    (stable : ∀ i : ℕ, s < i → reductionMap G L i = 0) (hj : s ≤ j) :
    Function.Surjective (dehomogenize G hL j) := by
  have hs := dehomogeneousPiece_top G hL s fun i hi =>
    gradeStep_surjective_of_reduction_zero G hL i (stable (i + 1) (by omega))
  have hm := dehomogeneousPiece_mono G hL (show (s : ℤ) ≤ j by exact_mod_cast hj)
  rw [hs, dehomogeneousPiece_nat] at hm
  exact LinearMap.range_eq_top.mp (top_le_iff.mp hm)

/-- Identify a full-interpolation degree with the chart's coefficient space. -/
noncomputable def dehomogenizeEquiv_of_reduction_zero (hreg : L ∈ nonZeroDivisors P) {s j : ℕ}
    (stable : ∀ i : ℕ, s < i → reductionMap G L i = 0) (hj : s ≤ j) :
    G j ≃ₗ[K] Away G L :=
  LinearEquiv.ofBijective (dehomogenize G hL j)
    ⟨dehomogenize_injective G hL hreg j,
      dehomogenize_surjective_of_reduction_zero G hL stable hj⟩

theorem dehomogenize_gradedMultiplyAt {d c t : ℕ} (f : G d) (h : d + c = t) (u : G c) :
    dehomogenize G hL t (gradedMultiplyAt G f h u) =
      dehomogenize G hL d f * dehomogenize G hL c u := by
  subst t
  exact (dehomogenize_mul G hL d c f u).symm

include hL in
/-- Independent homogeneous coefficients in interpolating degrees give maximal
rank into any retained plane quotient, on the actual restricted relation space. -/
theorem exists_gradedPlaneVariation_maximalRank [Infinite K] [FiniteDimensional K Z]
    {d y : ι → ℕ} {s t : ℕ} [∀ i, FiniteDimensional K (G (y i))]
    (hreg : L ∈ nonZeroDivisors P) (hField : IsField (Away G L))
    (stable : ∀ i : ℕ, s < i → reductionMap G L i = 0)
    (ht : s ≤ t) (hd : ∀ i, s ≤ d i) (hdy : ∀ i, d i + y i = t)
    (X : Submodule K (∀ i, G (y i))) (p : G t →ₗ[K] Z) (hp : Function.Surjective p) :
    ∃ u : ∀ i, G (d i), min (finrank K X) (finrank K Z) ≤
      finrank K ((p.comp (gradedFamilyMultiplication G u hdy)).domRestrict X).range := by
  classical
  let _ : Field (Away G L) := hField.toField
  let e := dehomogenizeEquiv_of_reduction_zero G hL hreg stable ht
  let q := p.comp e.symm.toLinearMap
  have hq : Function.Surjective q := hp.comp e.symm.surjective
  let ev := (cofactorMap fun i => dehomogenize G hL (y i)).comp X.subtype
  have hev : Function.Injective ev :=
    (cofactorMap_injective _ (fun i => dehomogenize_injective G hL hreg (y i))).comp
      X.injective_subtype
  obtain ⟨v, hv⟩ := exists_fullInterpolation_rank_ge
    (K := K) (E := Away G L) (X := X) (Z := Z) (ι := ι) ev hev q hq
  have hsurj (i : ι) := dehomogenize_surjective_of_reduction_zero G hL stable (hd i)
  choose u hu using fun i => hsurj i (v i)
  refine ⟨u, ?_⟩
  have hEq : (p.comp (gradedFamilyMultiplication G u hdy)).domRestrict X =
      fieldInterpolationMap (E := Away G L) (X := X) (ι := ι) ev q v := by
    apply LinearMap.ext
    intro x
    have hEval : dehomogenize G hL t (gradedFamilyMultiplication G u hdy x.val) =
        ∑ i, v i * ev x i := by
      unfold gradedFamilyMultiplication
      simp only [LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply, map_sum,
        dehomogenize_gradedMultiplyAt, hu, ev, cofactorMap_apply, Submodule.subtype_apply]
    rw [fieldInterpolationMap_apply, ← hEval]
    change p (gradedFamilyMultiplication G u hdy x.val) =
      p (e.symm (e (gradedFamilyMultiplication G u hdy x.val)))
    rw [e.symm_apply_apply]
  rw [hEq]
  exact hv

end Graded

section PlaneCI

open FrobergFourMixed

/-- In the exceptional midpoint and two-positive signed-weight cases, all
multiplier degrees are at least the binary socle degree. The actual plane
complete intersection then supplies the full-interpolation variation. -/
theorem exists_planeCI_fullInterpolation_rank [Infinite K] [FiniteDimensional K Z]
    {a b t : ℕ} (f : Forms K 3 a) (g : Forms K 3 b)
    (ha : 0 < a) (hb : 0 < b) (hg : coordinateSection 2 g.val ≠ 0)
    (hrel : IsRelPrime (coordinateSection 2 f.val) (coordinateSection 2 g.val))
    (hField : IsField (PlaneCIChart f g)) {d y : ι → ℕ}
    (ht : a + b - 2 ≤ t) (hd : ∀ i, a + b - 2 ≤ d i) (hdy : ∀ i, d i + y i = t)
    (X : Submodule K (∀ i, planeCIGrade f g (y i)))
    (p : planeCIGrade f g t →ₗ[K] Z) (hp : Function.Surjective p) :
    ∃ u : ∀ i, planeCIGrade f g (d i), min (finrank K X) (finrank K Z) ≤
      finrank K ((p.comp (gradedFamilyMultiplication (planeCIGrade f g) u hdy)).domRestrict X).range := by
  obtain ⟨_, hstable, _⟩ := planeCIReduction_top f g ha hb hg hrel
  exact exists_gradedPlaneVariation_maximalRank (planeCIGrade f g) (planeCISection_mem f g)
    (coordinateSection_regular_on_pair 2 f.val g.val hg hrel) hField hstable ht hd hdy X p hp

end PlaneCI

end FrobergFour.Mixed

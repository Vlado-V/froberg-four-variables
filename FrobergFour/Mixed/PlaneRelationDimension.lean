module

public import FrobergFour.Mixed.SectionDeformation
public import FrobergFour.Mixed.PlaneDescent
public import FrobergFour.Mixed.NoPairRatio
import Lean.Elab.Tactic.Omega

/-! Relations of the modified tuple that vanish on the plane come from the
previous graded strand. A generator in the current target degree has an
actual degree-zero cofactor here and has no cofactor in the previous strand. -/

@[expose] public section

noncomputable section

namespace FrobergFour.Mixed

open Module LinearMap
open FrobergFourMixed (shiftedSequence)

variable {K A I J : Type*} [Field K] [CommRing A] [Algebra K A]
  (G : ℕ → Submodule K A) [GradedAlgebra G]

private theorem mulAt_val {d c t : ℕ} (f : G d) (h : d + c = t) (x : G c) :
    (gradedMultiplyAt G f h x).val = f.val * x.val := by
  subst t
  rfl

private theorem range_mulAt_eq_ker (H : G 1) {a c : ℕ} (h : 1 + a = c) :
    (gradedMultiplyAt G H h).range =
      (quotientGradeMap G (planeSectionIdeal G H) c).ker := by
  subst c
  exact range_gradedMultiply_eq_ker G H a

/-- Multiply the existing previous-degree cofactors by the section equation,
and set the new degree-zero cofactors to zero. -/
def liftActiveCofactors (H : G 1) {d c : I → ℕ} {v : ℕ}
    (h : ∀ i, d i + c i = 1 + v) :
    ((i : ActiveGenerators d v) → G (v - d i.val)) →ₗ[K] (∀ i, G (c i)) := by
  classical
  apply LinearMap.pi
  intro i
  exact if hi : d i ≤ v then
    (gradedMultiplyAt G H (show 1 + (v - d i) = c i by have := h i; omega)).comp
      (LinearMap.proj (⟨i, hi⟩ : ActiveGenerators d v))
    else 0

private theorem liftActiveCofactors_apply_le (H : G 1) {d c : I → ℕ} {v : ℕ}
    (h : ∀ i, d i + c i = 1 + v) (x : (i : ActiveGenerators d v) → G (v - d i.val))
    (i : I) (hi : d i ≤ v) :
    liftActiveCofactors G H h x i =
      gradedMultiplyAt G H (show 1 + (v - d i) = c i by have := h i; omega) (x ⟨i, hi⟩) := by
  classical
  simp [liftActiveCofactors, hi]

private theorem liftActiveCofactors_apply_gt (H : G 1) {d c : I → ℕ} {v : ℕ}
    (h : ∀ i, d i + c i = 1 + v) (x : (i : ActiveGenerators d v) → G (v - d i.val))
    (i : I) (hi : ¬ d i ≤ v) : liftActiveCofactors G H h x i = 0 := by
  classical
  simp [liftActiveCofactors, hi]

theorem liftActiveCofactors_injective (H : G 1) {d c : I → ℕ} {v : ℕ}
    (h : ∀ i, d i + c i = 1 + v) (hH : Function.Injective (H.val * ·)) :
    Function.Injective (liftActiveCofactors G H h) := by
  intro x y hxy
  funext i
  have hi := congrFun hxy i.val
  rw [liftActiveCofactors_apply_le G H h x i.val i.property,
    liftActiveCofactors_apply_le G H h y i.val i.property] at hi
  exact Subtype.ext (hH (by simpa only [mulAt_val] using congrArg Subtype.val hi))

theorem range_liftActiveCofactors (H : G 1) {d c : I → ℕ} {v : ℕ}
    (h : ∀ i, d i + c i = 1 + v) :
    (liftActiveCofactors G H h).range =
      (cofactorMap fun i => quotientGradeMap G (planeSectionIdeal G H) (c i)).ker := by
  classical
  ext x
  rw [LinearMap.mem_range, LinearMap.mem_ker]
  constructor
  · rintro ⟨y, rfl⟩
    funext i
    change quotientGradeMap G (planeSectionIdeal G H) (c i)
      (liftActiveCofactors G H h y i) = 0
    by_cases hi : d i ≤ v
    · rw [liftActiveCofactors_apply_le G H h y i hi, ← LinearMap.mem_ker,
        ← range_mulAt_eq_ker G H]
      exact LinearMap.mem_range_self _ _
    · rw [liftActiveCofactors_apply_gt G H h y i hi, map_zero]
  · intro hx
    have hzero (i : I) :
        quotientGradeMap G (planeSectionIdeal G H) (c i) (x i) = 0 := congrFun hx i
    have hs (i : ActiveGenerators d v) : 1 + (v - d i.val) = c i.val := by
      have := h i.val
      have := i.property
      omega
    have hex (i : ActiveGenerators d v) :
        ∃ y : G (v - d i.val), gradedMultiplyAt G H (hs i) y = x i.val := by
      change x i.val ∈ (gradedMultiplyAt G H (hs i)).range
      rw [range_mulAt_eq_ker G H]
      exact hzero i.val
    choose y hy using hex
    refine ⟨y, funext fun i => ?_⟩
    by_cases hi : d i ≤ v
    · rw [liftActiveCofactors_apply_le G H h y i hi]
      exact hy ⟨i, hi⟩
    · rw [liftActiveCofactors_apply_gt G H h y i hi]
      have hc : c i < 1 := by have := h i; omega
      symm
      apply quotientGradeMap_injective_of_lt G H hc
      rw [hzero, map_zero]

variable [Fintype I] [Fintype J]

/-- Split multiplication in a degree where either list can contain inactive
generators. -/
def splitActiveMultiplication {d : I → ℕ} {e : J → ℕ}
    (f : ∀ i, G (d i)) (g : ∀ j, G (e j)) (v : ℕ) :
    (((i : ActiveGenerators d v) → G (v - d i.val)) ×
      ((j : ActiveGenerators e v) → G (v - e j.val))) →ₗ[K] G v :=
  (activeMultiplication G f v).comp (LinearMap.fst K _ _) +
    (activeMultiplication G g v).comp (LinearMap.snd K _ _)

theorem finrank_coker_splitActiveMultiplication_eq {d : I → ℕ} {e : J → ℕ}
    (f : ∀ i, G (d i)) (g : ∀ j, G (e j)) (v : ℕ) :
    finrank K (G v ⧸ (splitActiveMultiplication G f g v).range) =
      finrank K (quotientGrade G (gradedFamilyIdeal G f ⊔ gradedFamilyIdeal G g) v) := by
  have hr : (splitActiveMultiplication G f g v).range =
      (activeMultiplication G f v).range ⊔ (activeMultiplication G g v).range := by
    ext p
    constructor
    · rintro ⟨x, rfl⟩
      exact Submodule.mem_sup.mpr ⟨_, mem_range_self _ _, _, mem_range_self _ _, rfl⟩
    · intro hp
      obtain ⟨_, ⟨x, rfl⟩, _, ⟨y, rfl⟩, h⟩ := Submodule.mem_sup.mp hp
      exact ⟨(x, y), h⟩
  rw [hr, activeMultiplication_range, activeMultiplication_range,
    ← ker_quotientGradeMap_sup G _ _ (gradedFamilyIdeal_isHomogeneous G f)
      (gradedFamilyIdeal_isHomogeneous G g)]
  let Q := gradedFamilyIdeal G f ⊔ gradedFamilyIdeal G g
  let q := quotientGradeMap G Q v
  change finrank K (G v ⧸ q.ker) = _
  rw [q.quotKerEquivRange.finrank_eq,
    LinearMap.range_eq_top.mpr (quotientGradeMap_surjective G Q v), finrank_top]

private theorem gradedFamilyMultiplication_liftActiveCofactors
    (H : G 1) {d c : I → ℕ} {v : ℕ} (f : ∀ i, G (d i)) (h : ∀ i, d i + c i = 1 + v) :
    (gradedFamilyMultiplication G f h).comp (liftActiveCofactors G H h) =
      (gradedMultiply G H v).comp (activeMultiplication G f v) := by
  classical
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  simp only [LinearMap.comp_apply, gradedFamilyMultiplication_val,
    gradedMultiply_val, activeMultiplication_val, Finset.mul_sum]
  let U := (Finset.univ : Finset I).filter (fun i => d i ≤ v)
  calc
    _ = ∑ i ∈ U, (f i).val * (liftActiveCofactors G H h x i).val := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro i _ hi
      rw [liftActiveCofactors_apply_gt G H h x i (by simpa [U] using hi)]
      exact mul_zero _
    _ = ∑ i : ActiveGenerators d v, (f i.val).val * (liftActiveCofactors G H h x i.val).val :=
      Finset.sum_subtype _ (fun i => Finset.mem_filter_univ i) _
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      rw [liftActiveCofactors_apply_le G H h x i.val i.property, mulAt_val, mul_left_comm]

private theorem splitMultiplication_liftActiveCofactors
    (H : G 1) {d c : I → ℕ} {e b : J → ℕ} {v : ℕ}
    (f : ∀ i, G (d i)) (g : ∀ j, G (e j))
    (hf : ∀ i, d i + c i = 1 + v) (hg : ∀ j, e j + b j = 1 + v) :
    (splitGradedMultiplication G f g hf hg).comp
      ((liftActiveCofactors G H hf).prodMap (liftActiveCofactors G H hg)) =
      (gradedMultiply G H v).comp (splitActiveMultiplication G f g v) := by
  apply LinearMap.ext
  intro x
  have hf' := LinearMap.congr_fun (gradedFamilyMultiplication_liftActiveCofactors G H f hf) x.1
  have hg' := LinearMap.congr_fun (gradedFamilyMultiplication_liftActiveCofactors G H g hg) x.2
  simp only [LinearMap.comp_apply, splitGradedMultiplication, splitActiveMultiplication,
    LinearMap.add_apply, LinearMap.prodMap_apply, LinearMap.fst_apply, LinearMap.snd_apply,
    map_add] at *
  rw [hf', hg']

/-- The dimension of the plane restrictions of lowered relation cofactors
is the difference of relation dimensions in adjacent strands. -/
theorem finrank_sectionRelationRestriction_add [∀ i, FiniteDimensional K (G i)]
    (H : G 1) {d c : I → ℕ} {e b : J → ℕ} {v : ℕ}
    (f : ∀ i, G (d i)) (g : ∀ j, G (e j))
    (hf : ∀ i, d i + c i = 1 + v) (hg : ∀ j, e j + b j = 1 + v)
    (hH : Function.Injective (H.val * ·))
    (hretained : Function.Injective (retainedPlaneMultiplication G H f hf)) :
    finrank K (lowerRelationRestriction (splitGradedMultiplication G f g hf hg)
      (restrictLowerCofactors G H c b)).range +
      finrank K (splitActiveMultiplication G f g v).ker =
      finrank K (splitGradedMultiplication G f g hf hg).ker := by
  let Q := planeSectionIdeal G H
  let P := planeSectionGrade G H
  let _ : GradedAlgebra P := quotientGradedAlgebra G Q (span_singleton_isHomogeneous G H)
  let ret := cofactorMap fun i => quotientGradeMap G Q (c i)
  let low := cofactorMap fun j => quotientGradeMap G Q (b j)
  let ret' := ret.comp (LinearMap.fst K _ (∀ j, G (b j)))
  let low' := restrictLowerCofactors G H c b
  let liftRet := liftActiveCofactors G H hf
  let liftLow := liftActiveCofactors G H hg
  let lift := liftRet.prodMap liftLow
  apply finrank_lowerRelationRestriction_add _ _ lift (gradedMultiply G H v)
    ret' low' (quotientGradeMap G Q (1 + v)) _ (retainedPlaneMultiplication G H g hg)
  · exact splitMultiplication_liftActiveCofactors G H f g hf hg
  · exact quotientGradeMap_comp_splitGradedMultiplication G Q
      (span_singleton_isHomogeneous G H) f g hf hg
  · ext x
    rw [Submodule.mem_inf, LinearMap.mem_range, LinearMap.mem_ker, LinearMap.mem_ker]
    change (∃ y : ((i : ActiveGenerators d v) → G (v - d i.val)) ×
      ((j : ActiveGenerators e v) → G (v - e j.val)),
      (liftRet y.1, liftLow y.2) = x) ↔ ret x.1 = 0 ∧ low x.2 = 0
    rw [← LinearMap.mem_ker, ← LinearMap.mem_ker, ← range_liftActiveCofactors G H hf,
      ← range_liftActiveCofactors G H hg, LinearMap.mem_range, LinearMap.mem_range]
    constructor
    · rintro ⟨y, rfl⟩
      exact ⟨⟨y.1, rfl⟩, ⟨y.2, rfl⟩⟩
    · rintro ⟨⟨y, hy⟩, ⟨z, hz⟩⟩
      exact ⟨(y, z), Prod.ext hy hz⟩
  · intro x y hxy
    exact Prod.ext (liftActiveCofactors_injective G H hf hH (congrArg Prod.fst hxy))
      (liftActiveCofactors_injective G H hg hH (congrArg Prod.snd hxy))
  · exact gradedMultiply_injective G H v hH
  · exact hretained

/-- Convert the two Hilbert values of the modified quotient to the dimension
of its lowered relation cofactors on the plane. -/
theorem finrank_sectionRelationRestriction [∀ i, FiniteDimensional K (G i)]
    (H : G 1) {d c : I → ℕ} {e b : J → ℕ} {v : ℕ}
    (f : ∀ i, G (d i)) (g : ∀ j, G (e j))
    (hf : ∀ i, d i + c i = 1 + v) (hg : ∀ j, e j + b j = 1 + v)
    (hH : Function.Injective (H.val * ·))
    (hretained : Function.Injective (retainedPlaneMultiplication G H f hf))
    {r₁ r₂ : ℤ}
    (hsigned₁ : (finrank K (G (1 + v)) : ℤ) -
      finrank K ((∀ i, G (c i)) × (∀ j, G (b j))) = r₁)
    (hsigned₂ : (finrank K (G v) : ℤ) -
      finrank K (((i : ActiveGenerators d v) → G (v - d i.val)) ×
        ((j : ActiveGenerators e v) → G (v - e j.val))) = r₂)
    (hcoker₁ : finrank K (quotientGrade G (gradedFamilyIdeal G f ⊔ gradedFamilyIdeal G g)
      (1 + v)) = r₁.toNat)
    (hcoker₂ : finrank K (quotientGrade G (gradedFamilyIdeal G f ⊔ gradedFamilyIdeal G g)
      v) = r₂.toNat) :
    finrank K (lowerRelationRestriction (splitGradedMultiplication G f g hf hg)
      (restrictLowerCofactors G H c b)).range = (-r₁).toNat - (-r₂).toNat := by
  have hr := finrank_sectionRelationRestriction_add G H f g hf hg hH hretained
  have h₁ := finrank_ker_of_signed_coker (splitGradedMultiplication G f g hf hg) r₁ hsigned₁
    (by rw [finrank_coker_splitGradedMultiplication_eq, hcoker₁])
  have h₂ := finrank_ker_of_signed_coker (splitActiveMultiplication G f g v) r₂ hsigned₂
    (by rw [finrank_coker_splitActiveMultiplication_eq, hcoker₂])
  omega

omit [GradedAlgebra G]

/-- The signed contribution of a family agrees with the sum of the shifted
Hilbert values, with no term before a generator's own degree. -/
theorem finrank_activeCofactors_eq_shifted [∀ i, FiniteDimensional K (G i)]
    (d : I → ℕ) (t : ℕ) (a : ℕ → ℤ) (ha : ∀ j, (finrank K (G j) : ℤ) = a j) :
    (finrank K ((i : ActiveGenerators d t) → G (t - d i.val)) : ℤ) =
      ∑ i, shiftedSequence a (d i) t := by
  classical
  have hs :
      (∑ i ∈ (Finset.univ : Finset I).filter (fun i => d i ≤ t), a (t - d i)) =
        ∑ i : ActiveGenerators d t, a (t - d i.val) :=
    Finset.sum_subtype _ (fun i => Finset.mem_filter_univ i) _
  rw [Module.finrank_pi_fintype]
  push_cast
  simp only [ha, ← hs, Finset.sum_filter, shiftedSequence]

private theorem finrank_familyCofactors_eq_shifted [∀ i, FiniteDimensional K (G i)]
    {d c : I → ℕ} {t : ℕ} (hd : ∀ i, d i + c i = t)
    (a : ℕ → ℤ) (ha : ∀ j, (finrank K (G j) : ℤ) = a j) :
    (finrank K (∀ i, G (c i)) : ℤ) = ∑ i, shiftedSequence a (d i) t := by
  rw [Module.finrank_pi_fintype]
  push_cast
  simp only [ha]
  apply Finset.sum_congr rfl
  intro i _
  have hi := hd i
  rw [shiftedSequence, ite_eq_left (by omega : d i ≤ t), show t - d i = c i by omega]

/-- Explicit signed coefficient for the split strand containing all the
generators. -/
theorem signed_splitCofactors_eq [∀ i, FiniteDimensional K (G i)]
    {d c : I → ℕ} {e b : J → ℕ} {t : ℕ}
    (hf : ∀ i, d i + c i = t) (hg : ∀ j, e j + b j = t)
    (a : ℕ → ℤ) (ha : ∀ j, (finrank K (G j) : ℤ) = a j) :
    (finrank K (G t) : ℤ) - finrank K ((∀ i, G (c i)) × (∀ j, G (b j))) =
      a t - (∑ i, shiftedSequence a (d i) t) - ∑ j, shiftedSequence a (e j) t := by
  rw [ha, Module.finrank_prod, Nat.cast_add, finrank_familyCofactors_eq_shifted G hf a ha,
    finrank_familyCofactors_eq_shifted G hg a ha, sub_add_eq_sub_sub]

/-- Explicit signed coefficient for a split strand that may precede some of
the generator degrees. -/
theorem signed_splitActiveCofactors_eq [∀ i, FiniteDimensional K (G i)]
    (d : I → ℕ) (e : J → ℕ) (v : ℕ)
    (a : ℕ → ℤ) (ha : ∀ j, (finrank K (G j) : ℤ) = a j) :
    (finrank K (G v) : ℤ) -
      finrank K (((i : ActiveGenerators d v) → G (v - d i.val)) ×
        ((j : ActiveGenerators e v) → G (v - e j.val))) =
      a v - (∑ i, shiftedSequence a (d i) v) - ∑ j, shiftedSequence a (e j) v := by
  rw [ha, Module.finrank_prod, Nat.cast_add, finrank_activeCofactors_eq_shifted G d v a ha,
    finrank_activeCofactors_eq_shifted G e v a ha, sub_add_eq_sub_sub]

end FrobergFour.Mixed

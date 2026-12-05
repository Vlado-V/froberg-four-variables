module

public import FrobergFour.Mixed.PlaneMultiplication
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Lean.Elab.Tactic.Omega

/-! Before a generator's degree, its multiplier space is zero. This lets
plane injectivity descend through every graded strand. -/

@[expose] public section

noncomputable section

open scoped BigOperators

namespace FrobergFour.Mixed

open Module LinearMap

variable {K A : Type*} [Field K] [CommRing A] [Algebra K A]
  (grade : ℕ → Submodule K A) [GradedAlgebra grade] {ι : Type*} [Fintype ι]

abbrev ActiveGenerators (d : ι → ℕ) (t : ℕ) := {i // d i ≤ t}

def activeMultiplication {d : ι → ℕ} (f : ∀ i, grade (d i)) (t : ℕ) :
    ((i : ActiveGenerators d t) → grade (t - d i.val)) →ₗ[K] grade t :=
  gradedFamilyMultiplication grade (fun i : ActiveGenerators d t => f i.val)
    (fun i => Nat.add_sub_of_le i.property)

theorem activeMultiplication_val {d : ι → ℕ} (f : ∀ i, grade (d i)) (t : ℕ)
    (x : (i : ActiveGenerators d t) → grade (t - d i.val)) :
    (activeMultiplication grade f t x).val = ∑ i : ActiveGenerators d t, (f i.val).val * (x i).val :=
  gradedFamilyMultiplication_val grade _ _ _

theorem activeMultiplication_range {d : ι → ℕ} (f : ∀ i, grade (d i)) (t : ℕ) :
    (activeMultiplication grade f t).range =
      (quotientGradeMap grade (gradedFamilyIdeal grade f) t).ker := by
  classical
  let I := gradedFamilyIdeal grade f
  ext p
  rw [LinearMap.mem_range, LinearMap.mem_ker, Subtype.ext_iff]
  change (∃ a, activeMultiplication grade f t a = p) ↔ Ideal.Quotient.mk I p.val = 0
  rw [Ideal.Quotient.eq_zero_iff_mem]
  constructor
  · rintro ⟨a, rfl⟩
    rw [activeMultiplication_val]
    apply Ideal.sum_mem
    intro i _
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨i.val, rfl⟩)
  · intro hp
    obtain ⟨a, ha⟩ := Ideal.mem_span_range_iff_exists_fun.mp hp
    refine ⟨fun i => DirectSum.decompose grade (a i.val) (t-d i.val), Subtype.ext ?_⟩
    rw [activeMultiplication_val]
    have hv (i : ι) (hi : d i ≤ t) :
        GradedRing.proj grade t (a i * (f i).val) =
          (f i).val * (DirectSum.decompose grade (a i) (t-d i)).val := by
      rw [GradedRing.proj_apply,
        DirectSum.coe_decompose_mul_of_right_mem_of_le grade (f i).property hi, mul_comm]
    have hz (i : ι) (hi : ¬ d i ≤ t) :
        GradedRing.proj grade t (a i * (f i).val) = 0 := by
      rw [GradedRing.proj_apply,
        DirectSum.coe_decompose_mul_of_right_mem_of_not_le grade (f i).property hi]
    calc
      _ = ∑ i : ActiveGenerators d t, GradedRing.proj grade t (a i.val * (f i.val).val) := by
        apply Finset.sum_congr rfl
        intro i _
        exact (hv i.val i.property).symm
      _ = ∑ i : ι, GradedRing.proj grade t (a i * (f i).val) := by
        have hfilter := Finset.sum_subtype (F := inferInstanceAs (Fintype (ActiveGenerators d t)))
          ((Finset.univ : Finset ι).filter (fun i => d i ≤ t))
          (fun i => Finset.mem_filter_univ i)
          (fun i => GradedRing.proj grade t (a i * (f i).val))
        rw [← hfilter]
        apply Finset.sum_subset (Finset.filter_subset _ _)
        intro i hi hnot
        exact hz i (fun hh => hnot (Finset.mem_filter.mpr ⟨hi, hh⟩))
      _ = p.val := by
        rw [← map_sum, ha, GradedRing.proj_apply, DirectSum.decompose_of_mem_same grade p.property]

theorem activeMultiplication_rank_add_quotient [∀ t, Module.Finite K (grade t)]
    {d : ι → ℕ} (f : ∀ i, grade (d i)) (t : ℕ) :
    finrank K (activeMultiplication grade f t).range +
      finrank K (quotientGrade grade (gradedFamilyIdeal grade f) t) = finrank K (grade t) := by
  let I := gradedFamilyIdeal grade f
  let q := quotientGradeMap grade I t
  have h := q.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (quotientGradeMap_surjective grade I t), finrank_top] at h
  rw [activeMultiplication_range]
  exact (add_comm _ _).trans h

theorem activeMultiplication_injective_of_dimensions [∀ t, Module.Finite K (grade t)]
    {d : ι → ℕ} (f : ∀ i, grade (d i)) (t : ℕ)
    (h : (∑ i : ActiveGenerators d t, finrank K (grade (t-d i.val))) +
      finrank K (quotientGrade grade (gradedFamilyIdeal grade f) t) = finrank K (grade t)) :
    Function.Injective (activeMultiplication grade f t) := by
  let m := activeMultiplication grade f t
  have hsum : finrank K ((i : ActiveGenerators d t) → grade (t-d i.val)) =
      ∑ i : ActiveGenerators d t, finrank K (grade (t-d i.val)) :=
    Module.finrank_pi_fintype K
  have hr := activeMultiplication_rank_add_quotient grade f t
  have hk := m.finrank_range_add_finrank_ker
  change finrank K m.range + _ = _ at hr
  have h0 : finrank K m.ker = 0 := by omega
  exact LinearMap.ker_eq_bot.mp (Submodule.finrank_eq_zero.mp h0)

private theorem exists_graded_cofactor_lift (H : grade 1) {a t : ℕ} (h : 1+a=t)
    (x : grade t) (hx : quotientGradeMap grade (Ideal.span {H.val}) t x = 0) :
    ∃ y : grade a, H.val * y.val = x.val := by
  subst t
  have hx' : x ∈ (quotientGradeMap grade (Ideal.span {H.val}) (1+a)).ker := hx
  rw [← range_gradedMultiply_eq_ker grade H a] at hx'
  obtain ⟨y, hy⟩ := hx'
  exact ⟨y, congrArg Subtype.val hy⟩

def planeMultiplication (H : grade 1) {d : ι → ℕ}
    (f : ∀ i, grade (d i)) (t : ℕ) :
    ((i : ActiveGenerators d t) → quotientGrade grade (Ideal.span {H.val}) (t-d i.val)) →ₗ[K]
      quotientGrade grade (Ideal.span {H.val}) t := by
  let Q := Ideal.span {H.val}
  letI := quotientGradedAlgebra grade Q (span_singleton_isHomogeneous grade H)
  exact activeMultiplication (quotientGrade grade Q) (fun i => quotientGradeMap grade Q (d i) (f i)) t

/-- A relation in the ring whose restriction is injective has all its
cofactors in the kernel of projection to the plane. -/
private theorem plane_cofactor_zero (H : grade 1) {d : ι → ℕ}
    (f : ∀ i, grade (d i)) (t : ℕ)
    (hplane : Function.Injective (planeMultiplication grade H f t))
    (x : (i : ActiveGenerators d t) → grade (t-d i.val))
    (hx : activeMultiplication grade f t x = 0) (i : ActiveGenerators d t) :
    quotientGradeMap grade (Ideal.span {H.val}) (t-d i.val) (x i) = 0 := by
  let Q := Ideal.span {H.val}
  let hQ := span_singleton_isHomogeneous grade H
  let bar := planeMultiplication grade H f t
  let y (j : ActiveGenerators d t) := quotientGradeMap grade Q (t-d j.val) (x j)
  have he := LinearMap.congr_fun
    (quotientGradeMap_comp_gradedFamilyMultiplication grade Q hQ
      (fun i : ActiveGenerators d t => f i.val) (fun i => Nat.add_sub_of_le i.property)) x
  change quotientGradeMap grade Q t (activeMultiplication grade f t x) = bar y at he
  rw [hx, map_zero] at he
  have hy : y = 0 := hplane (he.symm.trans bar.map_zero.symm)
  exact congrFun hy i

/-- A regular plane equation and injectivity on every plane strand up to the
target imply injectivity on the original homogeneous pieces. -/
theorem activeMultiplication_injective_of_plane
    (H : grade 1) (hregular : ∀ v, Function.Injective (gradedMultiply grade H v))
    {d : ι → ℕ} (f : ∀ i, grade (d i)) (t : ℕ)
    (hplane : ∀ v ≤ t, Function.Injective (planeMultiplication grade H f v)) :
    Function.Injective (activeMultiplication grade f t) := by
  classical
  induction t with
  | zero =>
    apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    funext i
    have h := plane_cofactor_zero grade H f 0 (hplane 0 le_rfl) x hx i
    have hlt : 0-d i.val < 1 := by omega
    exact quotientGradeMap_injective_of_lt grade H hlt (h.trans (map_zero _).symm)
  | succ v ih =>
    apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    have hp (i : ActiveGenerators d (v+1)) :=
      plane_cofactor_zero grade H f (v+1) (hplane (v+1) le_rfl) x hx i
    let e : ActiveGenerators d v ↪ ActiveGenerators d (v+1) :=
      ⟨fun i => ⟨i.val, i.property.trans (Nat.le_succ v)⟩,
        fun _ _ hh => Subtype.ext (congrArg (fun i : ActiveGenerators d (v+1) => i.val) hh)⟩
    have hlift (i : ActiveGenerators d v) : ∃ y : grade (v-d i.val),
        H.val * y.val = (x (e i)).val := by
      have hi := i.property
      exact exists_graded_cofactor_lift grade H (show 1+(v-d i.val) = v+1-d i.val by omega)
        (x (e i)) (hp (e i))
    choose y hy using hlift
    have hnot (i : ActiveGenerators d (v+1)) (hi : ¬ d i.val ≤ v) : x i = 0 := by
      have hip := i.property
      have hlt : v+1-d i.val < 1 := by omega
      exact quotientGradeMap_injective_of_lt grade H hlt
        ((hp i).trans (map_zero _).symm)
    have heq : (activeMultiplication grade f (v+1) x).val =
        (gradedMultiply grade H v (activeMultiplication grade f v y)).val := by
      rw [activeMultiplication_val, gradedMultiply_val, activeMultiplication_val, Finset.mul_sum]
      let U := (Finset.univ : Finset (ActiveGenerators d v)).map e
      have hu : (∑ i : ActiveGenerators d (v+1), (f i.val).val * (x i).val) =
          ∑ i ∈ U, (f i.val).val * (x i).val := by
        symm
        apply Finset.sum_subset (Finset.subset_univ U)
        intro i _ hnotmem
        have htoo : ¬ d i.val ≤ v := by
          intro hle
          exact hnotmem (Finset.mem_map.mpr ⟨⟨i.val, hle⟩, Finset.mem_univ _, Subtype.ext rfl⟩)
        rw [hnot i htoo]
        simp
      rw [hu]
      change (∑ i ∈ (Finset.univ : Finset (ActiveGenerators d v)).map e,
          (f i.val).val * (x i).val) = _
      rw [Finset.sum_map]
      apply Finset.sum_congr rfl
      intro i _
      change (f i.val).val * (x (e i)).val = H.val * ((f i.val).val * (y i).val)
      rw [← hy i, mul_left_comm]
    have hy0 : activeMultiplication grade f v y = 0 := by
      apply hregular v
      rw [map_zero]
      apply Subtype.ext
      rw [← heq, hx]
      rfl
    have hY : y = 0 :=
      (injective_iff_map_eq_zero _).mp (ih (fun u hu => hplane u (hu.trans (Nat.le_succ v)))) y hy0
    funext i
    by_cases hi : d i.val ≤ v
    · let j : ActiveGenerators d v := ⟨i.val, hi⟩
      have hji : e j = i := Subtype.ext rfl
      apply Subtype.ext
      rw [← hji, ← hy j]
      simp [hY]
    · exact hnot i hi

end FrobergFour.Mixed

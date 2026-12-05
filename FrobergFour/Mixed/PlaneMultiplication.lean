module

public import FrobergFour.Mixed.PlaneGrading

/-! The two degreewise multiplication maps of the plane specialization commute
with the map that multiplies only the retained cofactors by the plane equation. -/

@[expose] public section

namespace FrobergFour.Mixed

open Module LinearMap

variable {K A : Type*} [Field K] [CommRing A] [Algebra K A]
  (grade : ℕ → Submodule K A) [GradedAlgebra grade]
  {I J : Type*} [Fintype I] [Fintype J]

/-- Multiplication with a specified target degree. -/
def gradedMultiplyAt {d c t : ℕ} (f : grade d) (h : d + c = t) : grade c →ₗ[K] grade t :=
  h ▸ gradedMultiply grade f c

private theorem gradedMultiplyAt_val {d c t : ℕ} (f : grade d) (h : d + c = t) (u : grade c) :
    (gradedMultiplyAt grade f h u).val = f.val * u.val := by
  subst t
  rfl

noncomputable def gradedFamilyMultiplication {d c : I → ℕ} {t : ℕ}
    (f : ∀ i, grade (d i)) (h : ∀ i, d i + c i = t) : (∀ i, grade (c i)) →ₗ[K] grade t :=
  ∑ i, (gradedMultiplyAt grade (f i) (h i)).comp (LinearMap.proj i)

@[simp]
theorem gradedFamilyMultiplication_val {d c : I → ℕ} {t : ℕ}
    (f : ∀ i, grade (d i)) (h : ∀ i, d i + c i = t) (x : ∀ i, grade (c i)) :
    (gradedFamilyMultiplication grade f h x).val = ∑ i, (f i).val * (x i).val := by
  change (grade t).subtype ((∑ i, (gradedMultiplyAt grade (f i) (h i)).comp (LinearMap.proj i)) x) = _
  simp only [LinearMap.sum_apply, map_sum, LinearMap.comp_apply, LinearMap.proj_apply,
    Submodule.subtype_apply, gradedMultiplyAt_val]

noncomputable def splitGradedMultiplication {d c : I → ℕ} {e b : J → ℕ} {t : ℕ}
    (f : ∀ i, grade (d i)) (g : ∀ j, grade (e j))
    (hf : ∀ i, d i + c i = t) (hg : ∀ j, e j + b j = t) :
    ((∀ i, grade (c i)) × (∀ j, grade (b j))) →ₗ[K] grade t :=
  (gradedFamilyMultiplication grade f hf).comp (LinearMap.fst K _ _) +
    (gradedFamilyMultiplication grade g hg).comp (LinearMap.snd K _ _)

@[simp]
theorem splitGradedMultiplication_val {d c : I → ℕ} {e b : J → ℕ} {t : ℕ}
    (f : ∀ i, grade (d i)) (g : ∀ j, grade (e j))
    (hf : ∀ i, d i + c i = t) (hg : ∀ j, e j + b j = t)
    (x : (∀ i, grade (c i)) × (∀ j, grade (b j))) :
    (splitGradedMultiplication grade f g hf hg x).val =
      (∑ i, (f i).val * (x.1 i).val) + ∑ j, (g j).val * (x.2 j).val := by
  simp [splitGradedMultiplication]

/-- On the original source of the specialized tuple, retained cofactors are
one degree higher. Multiplying them by the plane equation realizes the lift. -/
def planeSourceLift (H : grade 1) (c : I → ℕ) (b : J → ℕ) :
    ((∀ i, grade (c i)) × (∀ j, grade (b j))) →ₗ[K]
      ((∀ i, grade (1 + c i)) × (∀ j, grade (b j))) :=
  ((cofactorMap fun i => gradedMultiply grade H (c i)).comp (LinearMap.fst K _ _)).prod
    (LinearMap.snd K _ _)

/-- The degreewise map for the specialized original tuple composed with the
source lift is the modified multiplication map followed by multiplication by H. -/
theorem splitGradedMultiplication_planeSourceLift {d c : I → ℕ} {e b : J → ℕ} {t : ℕ}
    (H : grade 1) (f : ∀ i, grade (d i)) (g : ∀ j, grade (e j))
    (hf : ∀ i, d i + c i = t) (hg : ∀ j, e j + b j = t) :
    (splitGradedMultiplication grade f (fun j => gradedMultiply grade H (e j) (g j))
        (c := fun i => 1 + c i) (fun i => by rw [← hf i]; omega)
        (fun j => by rw [← hg j]; omega)).comp (planeSourceLift grade H c b) =
      (gradedMultiply grade H t).comp (splitGradedMultiplication grade f g hf hg) := by
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  simp only [LinearMap.comp_apply, splitGradedMultiplication_val, gradedMultiply_val]
  simp [planeSourceLift, mul_add, Finset.mul_sum, mul_left_comm, mul_assoc]

/-- Multiplication of a family and restriction to a homogeneous quotient
commute on each degree. -/
theorem quotientGradeMap_comp_gradedFamilyMultiplication {d c : I → ℕ} {t : ℕ}
    (Q : Ideal A) (hQ : Q.IsHomogeneous grade) (f : ∀ i, grade (d i))
    (h : ∀ i, d i + c i = t) :
    letI := quotientGradedAlgebra grade Q hQ
    (quotientGradeMap grade Q t).comp (gradedFamilyMultiplication grade f h) =
      (gradedFamilyMultiplication (quotientGrade grade Q)
        (fun i => quotientGradeMap grade Q (d i) (f i)) h).comp
          (cofactorMap fun i => quotientGradeMap grade Q (c i)) := by
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  change Ideal.Quotient.mk Q (gradedFamilyMultiplication grade f h x).val = _
  rw [gradedFamilyMultiplication_val, map_sum]
  simp only [LinearMap.comp_apply, gradedFamilyMultiplication_val, cofactorMap_apply, map_mul]
  rfl

/-- The split multiplication map commutes with restriction in the retained
and lowered coordinates independently. -/
theorem quotientGradeMap_comp_splitGradedMultiplication
    {d c : I → ℕ} {e b : J → ℕ} {t : ℕ}
    (Q : Ideal A) (hQ : Q.IsHomogeneous grade) (f : ∀ i, grade (d i))
    (g : ∀ j, grade (e j)) (hf : ∀ i, d i + c i = t) (hg : ∀ j, e j + b j = t) :
    letI := quotientGradedAlgebra grade Q hQ
    (quotientGradeMap grade Q t).comp (splitGradedMultiplication grade f g hf hg) =
      (gradedFamilyMultiplication (quotientGrade grade Q)
          (fun i => quotientGradeMap grade Q (d i) (f i)) hf).comp
        ((cofactorMap fun i => quotientGradeMap grade Q (c i)).comp (LinearMap.fst K _ _)) +
      (gradedFamilyMultiplication (quotientGrade grade Q)
          (fun j => quotientGradeMap grade Q (e j) (g j)) hg).comp
        ((cofactorMap fun j => quotientGradeMap grade Q (b j)).comp (LinearMap.snd K _ _)) := by
  apply LinearMap.ext
  intro x
  have hf' := LinearMap.congr_fun
    (quotientGradeMap_comp_gradedFamilyMultiplication grade Q hQ f hf) x.1
  have hg' := LinearMap.congr_fun
    (quotientGradeMap_comp_gradedFamilyMultiplication grade Q hQ g hg) x.2
  simpa only [splitGradedMultiplication, LinearMap.comp_apply, LinearMap.add_apply,
    LinearMap.fst_apply, LinearMap.snd_apply, map_add] using congrArg₂ (· + ·) hf' hg'

/-- A family of zero equations has zero multiplication map. -/
theorem gradedFamilyMultiplication_zero {d c : I → ℕ} {t : ℕ} (h : ∀ i, d i + c i = t) :
    gradedFamilyMultiplication grade (fun i => (0 : grade (d i))) h = 0 := by
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  rw [gradedFamilyMultiplication_val]
  simp

/-- The ideal of a family of homogeneous forms. -/
def gradedFamilyIdeal {d : I → ℕ} (f : ∀ i, grade (d i)) : Ideal A :=
  Ideal.span (Set.range fun i => (f i).val)

omit [Fintype I] in
theorem gradedFamilyIdeal_isHomogeneous {d : I → ℕ} (f : ∀ i, grade (d i)) :
    (gradedFamilyIdeal grade f).IsHomogeneous grade := by
  apply (Ideal.IsHomogeneous.iff_exists grade _).2
  refine ⟨Set.range fun i => ⟨(f i).val, ⟨d i, (f i).property⟩⟩, ?_⟩
  unfold gradedFamilyIdeal
  congr 1
  ext p
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨_, ⟨i, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
    exact ⟨i, rfl⟩

/-- In a degree with the indicated nonnegative cofactors, the family
multiplication map presents the actual homogeneous quotient. -/
theorem range_gradedFamilyMultiplication_eq_ker_quotientGradeMap {d c : I → ℕ} {t : ℕ}
    (f : ∀ i, grade (d i)) (h : ∀ i, d i + c i = t) :
    (gradedFamilyMultiplication grade f h).range =
      (quotientGradeMap grade (gradedFamilyIdeal grade f) t).ker := by
  classical
  let Q := gradedFamilyIdeal grade f
  ext x
  rw [LinearMap.mem_range, LinearMap.mem_ker, Subtype.ext_iff]
  change (∃ y, gradedFamilyMultiplication grade f h y = x) ↔ Ideal.Quotient.mk Q x.val = 0
  rw [Ideal.Quotient.eq_zero_iff_mem]
  constructor
  · rintro ⟨y, rfl⟩
    rw [gradedFamilyMultiplication_val]
    apply Ideal.sum_mem
    intro i _
    rw [mul_comm]
    apply Ideal.mul_mem_left Q
    change (f i).val ∈ Ideal.span (Set.range fun j => (f j).val)
    exact Ideal.subset_span ⟨i, rfl⟩
  · intro hx
    obtain ⟨a, ha⟩ := Ideal.mem_span_range_iff_exists_fun.mp hx
    refine ⟨fun i => DirectSum.decompose grade (a i) (c i), Subtype.ext ?_⟩
    rw [gradedFamilyMultiplication_val]
    calc
      _ = ∑ i, GradedRing.proj grade t (a i * (f i).val) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [GradedRing.proj_apply, ← h i, add_comm (d i) (c i),
          DirectSum.coe_decompose_mul_add_of_right_mem grade (f i).property, mul_comm]
      _ = x.val := by
        rw [← map_sum, ha, GradedRing.proj_apply, DirectSum.decompose_of_mem_same grade x.property]

/-- The cokernel of homogeneous family multiplication has the quotient's
Hilbert function in that degree. -/
theorem finrank_coker_gradedFamilyMultiplication_eq {d c : I → ℕ} {t : ℕ}
    (f : ∀ i, grade (d i)) (h : ∀ i, d i + c i = t) :
    finrank K (grade t ⧸ (gradedFamilyMultiplication grade f h).range) =
      finrank K (quotientGrade grade (gradedFamilyIdeal grade f) t) := by
  rw [range_gradedFamilyMultiplication_eq_ker_quotientGradeMap]
  let q := quotientGradeMap grade (gradedFamilyIdeal grade f) t
  change finrank K (grade t ⧸ q.ker) = _
  rw [q.quotKerEquivRange.finrank_eq, LinearMap.range_eq_top.mpr
    (quotientGradeMap_surjective grade (gradedFamilyIdeal grade f) t), finrank_top]

/-- The kernel on a graded piece for the sum of homogeneous ideals is the sum
of their degreewise kernels. -/
theorem ker_quotientGradeMap_sup (Q R : Ideal A)
    (hQ : Q.IsHomogeneous grade) (hR : R.IsHomogeneous grade) (t : ℕ) :
    (quotientGradeMap grade (Q ⊔ R) t).ker =
      (quotientGradeMap grade Q t).ker ⊔ (quotientGradeMap grade R t).ker := by
  have hker (S : Ideal A) (p : grade t) :
      p ∈ (quotientGradeMap grade S t).ker ↔ p.val ∈ S := by
    rw [LinearMap.mem_ker, Subtype.ext_iff]
    exact Ideal.Quotient.eq_zero_iff_mem
  apply le_antisymm
  · intro p hp
    obtain ⟨x, hx, y, hy, hxy⟩ := Submodule.mem_sup.mp ((hker (Q ⊔ R) p).mp hp)
    let x' := DirectSum.decompose grade x t
    let y' := DirectSum.decompose grade y t
    apply Submodule.mem_sup.mpr
    refine ⟨x', (hker Q _).mpr (hQ t hx), y', (hker R _).mpr (hR t hy), Subtype.ext ?_⟩
    change GradedRing.proj grade t x + GradedRing.proj grade t y = p.val
    rw [← map_add, hxy, GradedRing.proj_apply, DirectSum.decompose_of_mem_same grade p.property]
  · intro p hp
    obtain ⟨x, hx, y, hy, hxy⟩ := Submodule.mem_sup.mp hp
    have hxy' : x.val + y.val = p.val := congrArg Subtype.val hxy
    exact (hker (Q ⊔ R) p).mpr (Submodule.mem_sup.mpr
      ⟨x.val, (hker Q x).mp hx, y.val, (hker R y).mp hy, hxy'⟩)

/-- Split family multiplication has the sum of the two images. -/
theorem range_splitGradedMultiplication_eq_sup
    {d c : I → ℕ} {e b : J → ℕ} {t : ℕ}
    (f : ∀ i, grade (d i)) (g : ∀ j, grade (e j))
    (hf : ∀ i, d i + c i = t) (hg : ∀ j, e j + b j = t) :
    (splitGradedMultiplication grade f g hf hg).range =
      (gradedFamilyMultiplication grade f hf).range ⊔ (gradedFamilyMultiplication grade g hg).range := by
  ext p
  constructor
  · rintro ⟨x, rfl⟩
    exact Submodule.mem_sup.mpr ⟨_, mem_range_self _ _, _, mem_range_self _ _, rfl⟩
  · intro hp
    obtain ⟨_, ⟨x, rfl⟩, _, ⟨y, rfl⟩, h⟩ := Submodule.mem_sup.mp hp
    exact ⟨(x, y), h⟩

/-- The quotient presented by split multiplication is the actual degree piece
of the quotient by the union of the two lists. -/
theorem finrank_coker_splitGradedMultiplication_eq
    {d c : I → ℕ} {e b : J → ℕ} {t : ℕ}
    (f : ∀ i, grade (d i)) (g : ∀ j, grade (e j))
    (hf : ∀ i, d i + c i = t) (hg : ∀ j, e j + b j = t) :
    finrank K (grade t ⧸ (splitGradedMultiplication grade f g hf hg).range) =
      finrank K (quotientGrade grade (gradedFamilyIdeal grade f ⊔ gradedFamilyIdeal grade g) t) := by
  let Q := gradedFamilyIdeal grade f ⊔ gradedFamilyIdeal grade g
  rw [range_splitGradedMultiplication_eq_sup,
    range_gradedFamilyMultiplication_eq_ker_quotientGradeMap,
    range_gradedFamilyMultiplication_eq_ker_quotientGradeMap,
    ← ker_quotientGradeMap_sup grade _ _ (gradedFamilyIdeal_isHomogeneous grade f)
      (gradedFamilyIdeal_isHomogeneous grade g)]
  let q := quotientGradeMap grade Q t
  change finrank K (grade t ⧸ q.ker) = _
  rw [q.quotKerEquivRange.finrank_eq,
    LinearMap.range_eq_top.mpr (quotientGradeMap_surjective grade Q t), finrank_top]

end FrobergFour.Mixed

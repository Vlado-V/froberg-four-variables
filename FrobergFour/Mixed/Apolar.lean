module

public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.RingTheory.GradedAlgebra.Homogeneous.Ideal

/-! Apolar ideals of graded functionals and their behavior under contraction
by a homogeneous factor. -/

@[expose] public section

namespace FrobergFour.Mixed

open DirectSum

variable {K A : Type*} [CommRing K] [CommRing A] [Algebra K A]

/-- An element of the apolar ideal annihilates the functional after every
possible multiplication. -/
def apolarIdeal (φ : Module.Dual K A) : Ideal A where
  carrier := {a | ∀ b, φ (a * b) = 0}
  zero_mem' := by intro b; simp
  add_mem' := by
    intro a b ha hb c
    rw [add_mul, map_add, ha c, hb c, zero_add]
  smul_mem' := by
    intro c a ha b
    change φ ((c * a) * b) = 0
    simpa only [mul_assoc, mul_left_comm c a b] using ha (c * b)

@[simp]
theorem mem_apolarIdeal_iff (φ : Module.Dual K A) (a : A) :
    a ∈ apolarIdeal φ ↔ ∀ b, φ (a * b) = 0 := Iff.rfl

/-- Multiply the argument by a fixed factor before applying the functional. -/
def contractFunctional (φ : Module.Dual K A) (g : A) : Module.Dual K A :=
  φ.comp (LinearMap.mul K A g)

@[simp]
theorem contractFunctional_apply (φ : Module.Dual K A) (g a : A) :
    contractFunctional φ g a = φ (g * a) := rfl

theorem mem_apolarIdeal_contractFunctional_iff (φ : Module.Dual K A) (g a : A) :
    a ∈ apolarIdeal (contractFunctional φ g) ↔ g * a ∈ apolarIdeal φ := by
  simp only [mem_apolarIdeal_iff, contractFunctional_apply, mul_assoc]

theorem contractFunctional_ne_zero_of_not_mem_apolarIdeal
    {φ : Module.Dual K A} {g : A} (hg : g ∉ apolarIdeal φ) :
    contractFunctional φ g ≠ 0 := by
  intro h
  apply hg
  intro a
  exact LinearMap.congr_fun h a

variable (grade : ℕ → Submodule K A) [GradedAlgebra grade]

/-- Extend a functional from a single homogeneous piece by zero in all
other degrees. -/
def extendGradedFunctional {t : ℕ} (φ : Module.Dual K (grade t)) : Module.Dual K A :=
  φ.comp ((component K ℕ (fun i => grade i) t).comp (decomposeLinearEquiv grade).toLinearMap)

@[simp]
theorem extendGradedFunctional_apply {t : ℕ} (φ : Module.Dual K (grade t)) (a : A) :
    extendGradedFunctional grade φ a = φ (decompose grade a t) := rfl

@[simp]
theorem extendGradedFunctional_apply_coe {t : ℕ} (φ : Module.Dual K (grade t)) (a : grade t) :
    extendGradedFunctional grade φ (a : A) = φ a := by
  rw [extendGradedFunctional_apply, decompose_coe, of_eq_same]

theorem extendGradedFunctional_apply_of_mem_ne {t d : ℕ} (φ : Module.Dual K (grade t))
    {a : A} (ha : a ∈ grade d) (hdt : d ≠ t) : extendGradedFunctional grade φ a = 0 := by
  rw [extendGradedFunctional_apply]
  have h : decompose grade a t = 0 :=
    Subtype.ext (decompose_of_mem_ne grade ha hdt)
  rw [h, map_zero]

theorem extendGradedFunctional_mul_left {t i : ℕ} (φ : Module.Dual K (grade t))
    {a b : A} (ha : a ∈ grade i) (hit : i ≤ t) :
    extendGradedFunctional grade φ (a * b) =
      extendGradedFunctional grade φ (a * (decompose grade b (t - i) : A)) := by
  have ht : i + (t - i) = t := by omega
  have hcomp := coe_decompose_mul_add_of_left_mem grade (b := b) (j := t - i) ha
  rw [ht] at hcomp
  have hab : a * (decompose grade b (t - i) : A) ∈ grade t := by
    have hm := SetLike.GradedMul.mul_mem ha (decompose grade b (t - i)).property
    rwa [ht] at hm
  simp only [extendGradedFunctional_apply]
  congr 1
  exact Subtype.ext (hcomp.trans (decompose_of_mem_same grade hab).symm)

/-- For a homogeneous element of degree (i ≤ t), only the complementary
degree (t-i) contributes to its pairing with the functional. -/
theorem mem_gradedApolarIdeal_iff {t i : ℕ}
    (φ : Module.Dual K (grade t)) {a : A} (ha : a ∈ grade i) (hit : i ≤ t) :
    a ∈ apolarIdeal (extendGradedFunctional grade φ) ↔
      ∀ b : grade (t - i), extendGradedFunctional grade φ (a * (b : A)) = 0 := by
  constructor
  · intro h b
    exact h b
  · intro h b
    rw [extendGradedFunctional_mul_left grade φ ha hit]
    exact h (decompose grade b (t - i))

theorem mem_gradedApolarIdeal_of_lt {t i : ℕ}
    (φ : Module.Dual K (grade t)) {a : A} (ha : a ∈ grade i) (hti : t < i) :
    a ∈ apolarIdeal (extendGradedFunctional grade φ) := by
  classical
  intro b
  rw [← sum_support_decompose grade b, Finset.mul_sum, map_sum]
  apply Finset.sum_eq_zero
  intro j _
  exact extendGradedFunctional_apply_of_mem_ne grade φ
    (SetLike.GradedMul.mul_mem ha (decompose grade b j).property) (by omega)

/-- The apolar ideal of a degree-specific functional is homogeneous. -/
theorem gradedApolarIdeal_isHomogeneous {t : ℕ} (φ : Module.Dual K (grade t)) :
    (apolarIdeal (extendGradedFunctional grade φ)).IsHomogeneous grade := by
  classical
  intro i a ha
  apply (mem_apolarIdeal_iff _ _).mpr
  intro b
  rw [← sum_support_decompose grade b, Finset.mul_sum, map_sum]
  apply Finset.sum_eq_zero
  intro j _
  by_cases h : i + j = t
  · subst t
    have hh := (mem_apolarIdeal_iff _ _).mp ha (decompose grade b j : A)
    have hs := coe_decompose_mul_add_of_right_mem grade (a := a) (i := i)
      (decompose grade b j).property
    have hm := SetLike.GradedMul.mul_mem (decompose grade a i).property
      (decompose grade b j).property
    rw [extendGradedFunctional_apply] at hh ⊢
    rw [show decompose grade (a * (decompose grade b j : A)) (i + j) =
        decompose grade ((decompose grade a i : A) * (decompose grade b j : A)) (i + j) from
      Subtype.ext (hs.trans (decompose_of_mem_same grade hm).symm)] at hh
    exact hh
  · exact extendGradedFunctional_apply_of_mem_ne grade φ
      (SetLike.GradedMul.mul_mem (decompose grade a i).property (decompose grade b j).property) h

/-- Contraction by a degree-`k` element restricts to a functional in degree
`t-k`. -/
def contractGradedFunctional {t k : ℕ} (φ : Module.Dual K (grade t)) (g : grade k) :
    Module.Dual K (grade (t - k)) :=
  (contractFunctional (extendGradedFunctional grade φ) (g : A)).comp (grade (t - k)).subtype

theorem extend_contractGradedFunctional {t k : ℕ}
    (φ : Module.Dual K (grade t)) (g : grade k) (hkt : k ≤ t) :
    extendGradedFunctional grade (contractGradedFunctional grade φ g) =
      contractFunctional (extendGradedFunctional grade φ) (g : A) := by
  ext a
  change extendGradedFunctional grade φ ((g : A) * (decompose grade a (t - k) : A)) =
    extendGradedFunctional grade φ ((g : A) * a)
  exact (extendGradedFunctional_mul_left grade φ g.property hkt).symm

theorem mem_apolarIdeal_contractGradedFunctional_iff {t k : ℕ}
    (φ : Module.Dual K (grade t)) (g : grade k) (hkt : k ≤ t) (a : A) :
    a ∈ apolarIdeal (extendGradedFunctional grade (contractGradedFunctional grade φ g)) ↔
      (g : A) * a ∈ apolarIdeal (extendGradedFunctional grade φ) := by
  rw [extend_contractGradedFunctional grade φ g hkt, mem_apolarIdeal_contractFunctional_iff]

/-- Any equation annihilating the original functional annihilates its
contraction as well. -/
theorem apolarIdeal_le_apolarIdeal_contractGradedFunctional {t k : ℕ}
    (φ : Module.Dual K (grade t)) (g : grade k) (hkt : k ≤ t) :
    apolarIdeal (extendGradedFunctional grade φ) ≤
      apolarIdeal (extendGradedFunctional grade (contractGradedFunctional grade φ g)) := by
  intro a ha
  apply (mem_apolarIdeal_contractGradedFunctional_iff grade φ g hkt a).mpr
  exact Ideal.mul_mem_left _ (g : A) ha

/-- If the original apolar ideal has no nonzero element before degree `j`,
contraction by a nonzero homogeneous factor of degree `k < j` is nonzero
and its apolar ideal has no nonzero element before degree `j-k`. -/
theorem apolar_contraction_minimum_lower_bound [IsDomain A]
    {t j k : ℕ} (φ : Module.Dual K (grade t)) (g : grade k)
    (hg : (g : A) ≠ 0) (hkj : k < j) (hjt : j ≤ t)
    (hmin : ∀ i < j, ∀ a : A, a ∈ grade i →
      a ∈ apolarIdeal (extendGradedFunctional grade φ) → a = 0) :
    contractGradedFunctional grade φ g ≠ 0 ∧
      ∀ i < j - k, ∀ a : A, a ∈ grade i →
        a ∈ apolarIdeal (extendGradedFunctional grade (contractGradedFunctional grade φ g)) →
        a = 0 := by
  have hk := (Nat.le_of_lt hkj).trans hjt
  constructor
  · have hnot : (g : A) ∉ apolarIdeal (extendGradedFunctional grade φ) :=
      fun h => hg (hmin k hkj _ g.property h)
    intro hzero
    apply contractFunctional_ne_zero_of_not_mem_apolarIdeal hnot
    rw [← extend_contractGradedFunctional grade φ g hk, hzero]
    ext a
    rfl
  · intro i hi a ha hann
    have hga :=
      (mem_apolarIdeal_contractGradedFunctional_iff grade φ g hk a).mp hann
    have hzero := hmin (k + i) (by omega) ((g : A) * a)
      (SetLike.GradedMul.mul_mem g.property ha) hga
    exact (mul_eq_zero.mp hzero).resolve_left hg

end FrobergFour.Mixed

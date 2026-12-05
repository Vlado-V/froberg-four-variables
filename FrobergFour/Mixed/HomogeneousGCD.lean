module

public import Mathlib.RingTheory.GradedAlgebra.Basic
public import Mathlib.RingTheory.Ideal.UFD
public import Mathlib.RingTheory.UniqueFactorizationDomain.GCDMonoid

/-! Homogeneous factorization in a graded domain. The lowest and highest
nonzero components of each factor survive in the product. -/

@[expose] public section

namespace FrobergFour.Mixed

open DirectSum SetLike
open scoped BigOperators

variable {A S : Type*} [CommRing A] [IsDomain A]
  [SetLike S A] [AddSubmonoidClass S A] (grade : ℕ → S) [GradedRing grade]

private theorem component_mul_of_unique {x y : A} {i j : ℕ} [∀ (d) (z : grade d),
    Decidable (z ≠ 0)]
    (hi : i ∈ (decompose grade x).support) (hj : j ∈ (decompose grade y).support)
    (hunique : ∀ a ∈ (decompose grade x).support,
      ∀ b ∈ (decompose grade y).support, a + b = i + j → a = i ∧ b = j) :
    (decompose grade (x * y) (i + j) : A) =
      (decompose grade x i : A) * (decompose grade y j : A) := by
  rw [decompose_mul, coe_mul_apply]
  apply Finset.sum_eq_single (i, j)
  · rintro ⟨a, b⟩ hp hne
    have hp' := Finset.mem_filter.mp hp
    have hm := Finset.mem_product.mp hp'.1
    obtain ⟨rfl, rfl⟩ := hunique a hm.1 b hm.2 hp'.2
    exact (hne rfl).elim
  · simp [hi, hj]

/-- The factors of a nonzero homogeneous product are homogeneous, with
degrees adding to the degree of the product. -/
theorem homogeneous_factors {x y : A} {d : ℕ} (hxy : x * y ∈ grade d)
    (h0 : x * y ≠ 0) : ∃ i j, i + j = d ∧ x ∈ grade i ∧ y ∈ grade j := by
  classical
  have hx : x ≠ 0 := fun h => h0 (by simp [h])
  have hy : y ≠ 0 := fun h => h0 (by simp [h])
  have support_nonempty {w : A} (hw : w ≠ 0) : (decompose grade w).support.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty, ne_eq, DFinsupp.support_eq_empty, ← decompose_zero grade]
    exact fun h => hw ((decompose grade).injective h)
  let xs := (decompose grade x).support
  let ys := (decompose grade y).support
  let i := xs.min' (support_nonempty hx)
  let j := ys.min' (support_nonempty hy)
  let p := xs.max' (support_nonempty hx)
  let q := ys.max' (support_nonempty hy)
  have hi : i ∈ xs := Finset.min'_mem _ _
  have hj : j ∈ ys := Finset.min'_mem _ _
  have hp : p ∈ xs := Finset.max'_mem _ _
  have hq : q ∈ ys := Finset.max'_mem _ _
  have min_degree : i + j = d := by
    have h := component_mul_of_unique grade hi hj (by
      intro a ha b hb hab
      have hia : i ≤ a := Finset.min'_le xs a ha
      have hjb : j ≤ b := Finset.min'_le ys b hb
      omega)
    by_contra hne
    rw [decompose_of_mem_ne grade hxy (Ne.symm hne)] at h
    exact mul_ne_zero ((GradedRing.mem_support_iff grade x i).mp hi)
      ((GradedRing.mem_support_iff grade y j).mp hj) h.symm
  have max_degree : p + q = d := by
    have h := component_mul_of_unique grade hp hq (by
      intro a ha b hb hab
      have hap : a ≤ p := Finset.le_max' xs a ha
      have hbq : b ≤ q := Finset.le_max' ys b hb
      omega)
    by_contra hne
    rw [decompose_of_mem_ne grade hxy (Ne.symm hne)] at h
    exact mul_ne_zero ((GradedRing.mem_support_iff grade x p).mp hp)
      ((GradedRing.mem_support_iff grade y q).mp hq) h.symm
  have hip : i ≤ p := Finset.min'_le xs p hp
  have hjq : j ≤ q := Finset.min'_le ys q hq
  have heq₁ : i = p := by omega
  have heq₂ : j = q := by omega
  refine ⟨i, j, min_degree, ?_, ?_⟩
  · have hsum : x = (decompose grade x i : A) := calc
      x = ∑ a ∈ xs, (decompose grade x a : A) := (sum_support_decompose grade x).symm
      _ = (decompose grade x i : A) := by
        apply Finset.sum_eq_single_of_mem i hi
        intro a ha hne
        have hia : i ≤ a := Finset.min'_le xs a ha
        have hap : a ≤ p := Finset.le_max' xs a ha
        exact (hne (by omega)).elim
    rw [hsum]
    exact (decompose grade x i).property
  · have hsum : y = (decompose grade y j : A) := calc
      y = ∑ b ∈ ys, (decompose grade y b : A) := (sum_support_decompose grade y).symm
      _ = (decompose grade y j : A) := by
        apply Finset.sum_eq_single_of_mem j hj
        intro b hb hne
        have hjb : j ≤ b := Finset.min'_le ys b hb
        have hbq : b ≤ q := Finset.le_max' ys b hb
        exact (hne (by omega)).elim
    rw [hsum]
    exact (decompose grade y j).property

/-- Two nonzero homogeneous elements of a graded UFD have a homogeneous
common factor with relatively prime homogeneous quotients. -/
theorem exists_homogeneous_gcd [UniqueFactorizationMonoid A]
    {x y : A} {d e : ℕ} (hx : x ∈ grade d) (hy : y ∈ grade e)
    (hx0 : x ≠ 0) (hy0 : y ≠ 0) :
    ∃ (g x' y' : A) (k : ℕ), g ≠ 0 ∧ k ≤ d ∧ k ≤ e ∧
      g ∈ grade k ∧ x' ∈ grade (d - k) ∧ y' ∈ grade (e - k) ∧
      x = g * x' ∧ y = g * y' ∧ IsRelPrime x' y' := by
  let _ : GCDMonoid A := UniqueFactorizationMonoid.toGCDMonoid A
  set g := gcd x y
  obtain ⟨x', y', ex, ey, hcoprime⟩ := extract_gcd x y
  change x = g * x' at ex
  change y = g * y' at ey
  have hg0 : g ≠ 0 := fun h => hx0 (by rw [ex, h, zero_mul])
  obtain ⟨k, i, hki, hg, hxi⟩ := homogeneous_factors grade (ex ▸ hx) (ex ▸ hx0)
  obtain ⟨l, j, hlj, hgl, hyj⟩ := homogeneous_factors grade (ey ▸ hy) (ey ▸ hy0)
  have hkl := degree_eq_of_mem_mem grade hg hgl hg0
  subst l
  refine ⟨g, x', y', k, hg0, by omega, by omega, hg, ?_, ?_, ex, ey,
    gcd_isUnit_iff_isRelPrime.mp hcoprime⟩
  · rw [show d - k = i by omega]
    exact hxi
  · rw [show e - k = j by omega]
    exact hyj

omit [IsDomain A] [AddSubmonoidClass S A] [GradedRing grade] in
/-- If the first element does not divide the second, a homogeneous common
factor has strictly smaller degree than the first. -/
theorem homogeneous_common_factor_degree_lt
    (h₀ : ∀ a : A, a ∈ grade 0 → a ≠ 0 → IsUnit a)
    {x y g x' y' : A} {d k : ℕ} (hx : x ≠ 0) (hnd : ¬ x ∣ y)
    (hx' : x' ∈ grade (d - k)) (ex : x = g * x') (ey : y = g * y') : k < d := by
  by_contra! h
  rw [Nat.sub_eq_zero_of_le h] at hx'
  have hx'₀ : x' ≠ 0 := fun h => hx (by rw [ex, h, mul_zero])
  apply hnd
  rw [ex, ey]
  exact mul_dvd_mul (dvd_refl g) (h₀ x' hx' hx'₀).dvd

/-- Relatively prime elements cannot both vanish at a height-one prime of
a Noetherian UFD. -/
theorem not_mem_height_one_of_isRelPrime [UniqueFactorizationMonoid A] [IsNoetherianRing A]
    {p : Ideal A} [p.IsPrime] (hp : p.height = 1) {x y : A}
    (hxy : IsRelPrime x y) (hx : x ∈ p) : y ∉ p := by
  intro hy
  obtain ⟨g, hg⟩ := UniqueFactorizationMonoid.isPrincipal_of_height_eq_one hp
  change p = Ideal.span {g} at hg
  rw [hg] at hx hy
  have hunit : IsUnit g := hxy
    (Ideal.mem_span_singleton.mp hx) (Ideal.mem_span_singleton.mp hy)
  exact (inferInstance : p.IsPrime).ne_top (hg.trans (Ideal.span_singleton_eq_top.mpr hunit))

end FrobergFour.Mixed

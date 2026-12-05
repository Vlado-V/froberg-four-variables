module

public import FrobergFour.Mixed.Multiplication

/-! The Hilbert-function change after adjoining one homogeneous equation. -/

@[expose] public section

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace FrobergFourMixed

open Module MvPolynomial

private theorem finrank_eq_ker_add_map {K V T : Type*}
    [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [AddCommGroup T] [Module K T] (f : V →ₗ[K] T) (L : Submodule K V)
    (hker : f.ker ≤ L) :
    finrank K L = finrank K f.ker + finrank K (L.map f) := by
  have h := (f.domRestrict L).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict,
    (Submodule.comapSubtypeEquivOfLe hker).finrank_eq] at h
  omega

variable {K : Type*} [Field K] {n r : ℕ} {d : Fin r → ℕ}

/-- The degree projection of a member of a homogeneous generated ideal stays
in that ideal. -/
theorem homogeneousComponent_mem_degreeIdeal
    (f : (i : Fin r) → Forms K n (d i)) (t : ℕ) {p : Poly K n}
    (hp : p ∈ degreeIdeal K n d f) :
    homogeneousComponent t p ∈ degreeIdeal K n d f := by
  obtain ⟨c, hc⟩ := Ideal.mem_span_range_iff_exists_fun.mp hp
  rw [← hc, map_sum]
  apply Ideal.sum_mem
  intro i _
  rw [mul_comm (c i), homogeneousComponent_mul_project]
  exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨i, rfl⟩)

/-- If an ideal is enlarged by a homogeneous form, the new kernel comprises
the old kernel and the range of multiplication by the new form. -/
theorem ker_adjoin_eq_sup
    (f : (i : Fin r) → Forms K n (d i)) {k : ℕ} (g : Forms K n k) (t : ℕ) :
    (formToRingQuotient K n (Ideal.span {g.val} ⊔ degreeIdeal K n d f) t).ker =
      (multiplyForm (t := t) g).range ⊔
      (formToRingQuotient K n (degreeIdeal K n d f) t).ker := by
  ext p
  rw [Submodule.mem_sup, LinearMap.mem_ker]
  change Ideal.Quotient.mk (Ideal.span {g.val} ⊔ degreeIdeal K n d f) p.val = 0 ↔ _
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton_sup]
  constructor
  · rintro ⟨a, b, hb, hab⟩
    let a' := projectMultiplier k t a
    refine ⟨multiplyForm g a', ⟨a', rfl⟩,
      ⟨homogeneousComponent t b, homogeneousComponent_mem t b⟩, ?_, ?_⟩
    · rw [LinearMap.mem_ker]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (homogeneousComponent_mem_degreeIdeal f t hb)
    · apply Subtype.ext
      have heq := congrArg (homogeneousComponent t) hab
      rw [map_add, homogeneousComponent_eq_self p.property, mul_comm a,
        homogeneousComponent_mul_project] at heq
      exact heq
  · rintro ⟨_, ⟨a, rfl⟩, b, hb, heq⟩
    rw [LinearMap.mem_ker] at hb
    refine ⟨a.val, b.val, Ideal.Quotient.eq_zero_iff_mem.mp hb, ?_⟩
    have h := congrArg Subtype.val heq
    change g.val * a.val + b.val = p.val at h
    simpa only [mul_comm a.val] using h

/-- Adding the form drops the old quotient dimension by precisely the rank
of its degreewise multiplication into the old quotient. -/
theorem hilbertFunction_adjoin_add_rank
    (f : (i : Fin r) → Forms K n (d i)) {k : ℕ} (g : Forms K n k) (t : ℕ) :
    hilbertFunction K n (Ideal.span {g.val} ⊔ degreeIdeal K n d f) t +
      finrank K ((formToRingQuotient K n (degreeIdeal K n d f) t).comp
        (multiplyForm g)).range =
      hilbertFunction K n (degreeIdeal K n d f) t := by
  let F := formToRingQuotient K n (degreeIdeal K n d f) t
  let G := multiplyForm (t := t) g
  let H := formToRingQuotient K n (Ideal.span {g.val} ⊔ degreeIdeal K n d f) t
  have hker : H.ker = G.range ⊔ F.ker := ker_adjoin_eq_sup f g t
  have hkerle : F.ker ≤ H.ker := by rw [hker]; exact le_sup_right
  have hmapker : F.ker.map F = ⊥ := by
    apply eq_bot_iff.mpr
    rintro z ⟨a, ha, rfl⟩
    exact ha
  have hmap : H.ker.map F = (F.comp G).range := by
    rw [hker, Submodule.map_sup, hmapker, sup_bot_eq, LinearMap.range_comp]
  have hd := finrank_eq_ker_add_map (K := K) (V := Forms K n t)
    (T := Poly K n ⧸ degreeIdeal K n d f) F H.ker hkerle
  rw [hmap] at hd
  have hF := F.finrank_range_add_finrank_ker
  have hH := H.finrank_range_add_finrank_ker
  change finrank K H.range + finrank K (F.comp G).range = finrank K F.range
  omega

/-- Multiplication by the new form factors through the old source quotient.
Consequently the Hilbert value drops by at most that source dimension. -/
theorem hilbertFunction_adjoin_ge_sub
    (f : (i : Fin r) → Forms K n (d i)) {k : ℕ} (g : Forms K n k) (t : ℕ) :
    hilbertFunction K n (degreeIdeal K n d f) t -
        (if k ≤ t then hilbertFunction K n (degreeIdeal K n d f) (t-k) else 0) ≤
      hilbertFunction K n (Ideal.span {g.val} ⊔ degreeIdeal K n d f) t := by
  let I := degreeIdeal K n d f
  let F := (formToRingQuotient K n I t).comp (multiplyForm (t := t) g)
  have hdrop : hilbertFunction K n (Ideal.span {g.val} ⊔ I) t + finrank K F.range =
      hilbertFunction K n I t := hilbertFunction_adjoin_add_rank f g t
  by_cases hkt : k ≤ t
  · rw [ite_eq_left hkt]
    have heq : Multipliers K n k t = Forms K n (t-k) := ite_eq_left hkt
    let e := LinearEquiv.ofEq _ _ heq
    let P := (formToRingQuotient K n I (t-k)).comp e.toLinearMap
    have hP : finrank K P.range = hilbertFunction K n I (t-k) := by
      change finrank K ((formToRingQuotient K n I (t-k)).comp e.toLinearMap).range = _
      rw [LinearMap.range_comp_of_range_eq_top _ (LinearEquiv.range e)]
      rfl
    have hker : P.ker ≤ F.ker := by
      intro a ha
      rw [LinearMap.mem_ker] at ha ⊢
      change Ideal.Quotient.mk I a.val = 0 at ha
      change Ideal.Quotient.mk I (g.val * a.val) = 0
      exact Ideal.Quotient.eq_zero_iff_mem.mpr
        (Ideal.mul_mem_left I g.val (Ideal.Quotient.eq_zero_iff_mem.mp ha))
    have hFk := F.finrank_range_add_finrank_ker
    have hPk := P.finrank_range_add_finrank_ker
    have hle := Submodule.finrank_mono hker
    change hilbertFunction K n I t - hilbertFunction K n I (t-k) ≤
      hilbertFunction K n (Ideal.span {g.val} ⊔ I) t
    rw [hP] at hPk
    omega
  · rw [ite_eq_right hkt]
    have hzero : F = 0 := by
      apply LinearMap.ext
      intro a
      have ha : a.val = 0 := by simpa [Multipliers, hkt] using a.property
      change Ideal.Quotient.mk I (g.val * a.val) = 0
      simp [ha]
    rw [hzero, LinearMap.range_zero, finrank_bot, add_zero] at hdrop
    exact hdrop.ge

end FrobergFourMixed

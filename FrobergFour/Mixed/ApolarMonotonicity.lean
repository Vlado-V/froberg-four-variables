module

public import FrobergFour.Mixed.Multiplication
public import FrobergFour.Mixed.ApolarDuality
public import FrobergFour.Mixed.ApolarUnimodality
public import FrobergFour.Mixed.GradedPrincipalQuotient
public import FrobergFour.Mixed.GenericCurveGrading
public import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
public import Mathlib.Data.Nat.Find
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.RingTheory.MvPolynomial.Ideal

/-! First-half monotonicity from a contraction and a binary quotient, following
the unimodality argument in Zanello's proof of Stanley's theorem. -/

@[expose] public section

noncomputable section

open Module MvPolynomial

namespace FrobergFour.Mixed

open FrobergFourMixed

def FirstHalfMonotone (e : ℕ) (h : ℕ → ℕ) : Prop :=
  ∀ i, 0 < i → 2 * i ≤ e → h (i - 1) ≤ h i

/-- A strict fall in the first half would make the deficient binary
quotient grow at a later, reflected degree. -/
theorem firstHalfMonotone_of_contraction {e : ℕ} (h a b : ℕ → ℕ)
    (hsymm : ∀ i ≤ e, h (e - i) = h i)
    (asymm : ∀ i < e, a (e - 1 - i) = a i)
    (ha : FirstHalfMonotone (e - 1) a)
    (hsplit : ∀ i, h (i + 1) = a i + b (i + 1))
    (hstart : h 0 ≤ h 1)
    (hbound : ∀ i, b i ≤ i + 1)
    (htail : ∀ i j, i ≤ j → b i < i + 1 → b j ≤ b i) :
    FirstHalfMonotone e h := by
  intro i hi hhalf
  by_cases h₁ : i = 1
  · simpa [h₁] using hstart
  have hd : h i = a (i - 1) + b i := by
    simpa only [show i - 1 + 1 = i by omega] using hsplit (i - 1)
  have hp : h (i - 1) = a (i - 2) + b (i - 1) := by
    simpa only [show i - 2 + 1 = i - 1 by omega] using hsplit (i - 2)
  have ha' : a (i - 2) ≤ a (i - 1) := by
    simpa only [show i - 1 - 1 = i - 2 by omega] using
      ha (i - 1) (by omega) (by omega)
  by_contra! hdec
  have hb : b i < i + 1 := by
    have := hbound (i - 1)
    omega
  have hr : h (i - 1) = a (i - 1) + b (e - i + 1) := by
    have h' : h (e - i + 1) = h (i - 1) := by
      simpa only [show e - (i - 1) = e - i + 1 by omega] using hsymm (i - 1) (by omega)
    have a' : a (e - i) = a (i - 1) := by
      simpa only [show e - 1 - (i - 1) = e - i by omega] using asymm (i - 1) (by omega)
    simpa only [h', a'] using hsplit (e - i)
  have := htail i (e - i + 1) (by omega) hb
  omega

theorem firstHalfMonotone_le {e : ℕ} {h : ℕ → ℕ} (hh : FirstHalfMonotone e h)
    {i j : ℕ} (hij : i ≤ j) (hj : 2 * j ≤ e) : h i ≤ h j := by
  induction j with
  | zero => simp [show i = 0 by omega]
  | succ j ih =>
    by_cases heq : i = j + 1
    · simp [heq]
    · exact (ih (by omega) (by omega)).trans (hh (j + 1) (by omega) hj)

/-- Symmetry extends the lower bound in degree (i) to all complementary
pairs whose smaller index is at least (i). -/
theorem firstHalfMonotone_le_of_complement {e : ℕ} {h : ℕ → ℕ}
    (hs : ∀ i ≤ e, h (e - i) = h i) (hh : FirstHalfMonotone e h)
    {i j : ℕ} (hj : j ≤ e) (hij : i ≤ j) (hij' : i ≤ e - j) : h i ≤ h j := by
  by_cases ha : 2 * j ≤ e
  · exact firstHalfMonotone_le hh hij ha
  · rw [← hs j hj]
    exact firstHalfMonotone_le hh hij' (by omega)

section Binary

variable {K : Type*} [Field K]

private def variableMul {n : ℕ} (x : Fin n) (t : ℕ) :
    Forms K n t →ₗ[K] Forms K n (t + 1) :=
  (((LinearMap.mul K (Poly K n)) (X x)).comp (Forms K n t).subtype).codRestrict
    (Forms K n (t + 1)) fun f => by
      change (X x * f.val).IsHomogeneous (t + 1)
      simpa only [Nat.add_comm 1 t] using (isHomogeneous_X (σ := Fin n) (R := K) x).mul f.property

private theorem variableMul_apply {n : ℕ} (x : Fin n) (t : ℕ) (f : Forms K n t) :
    (variableMul x t f).val = X x * f.val := rfl

private theorem variableMul_injective {n : ℕ} (x : Fin n) (t : ℕ) :
    Function.Injective (variableMul (K := K) x t) := by
  intro f g h
  apply Subtype.ext
  exact mul_left_cancel₀ (X_ne_zero x) (congrArg Subtype.val h)

private def binaryIdealPiece (I : Ideal (Poly K 2)) (t : ℕ) :
    Submodule K (Forms K 2 t) := (formToRingQuotient K 2 I t).ker

private theorem mem_binaryIdealPiece (I : Ideal (Poly K 2)) (t : ℕ) (f : Forms K 2 t) :
    f ∈ binaryIdealPiece I t ↔ f.val ∈ I := Ideal.Quotient.eq_zero_iff_mem

private theorem binary_hilbertFunction_add_piece (I : Ideal (Poly K 2)) (t : ℕ) :
    hilbertFunction K 2 I t + finrank K (binaryIdealPiece I t) = t + 1 := by
  change finrank K (formToRingQuotient K 2 I t).range +
    finrank K (formToRingQuotient K 2 I t).ker = _
  rw [(formToRingQuotient K 2 I t).finrank_range_add_finrank_ker, finrank_forms,
    show 2 + t - 1 = t + 1 by omega, Nat.choose_succ_self_right]

/-- The degreewise quotient never exceeds the binary polynomial space. -/
theorem binary_hilbertFunction_le (I : Ideal (Poly K 2)) (t : ℕ) :
    hilbertFunction K 2 I t ≤ t + 1 := by
  have := binary_hilbertFunction_add_piece I t
  omega

/-- Once a binary ideal has a nonzero piece, that piece grows by at least
one dimension per step. The two coordinate multiplications witness growth:
one preserves a maximal coordinate degree, while the other exceeds it. -/
private theorem binaryIdealPiece_finrank_lt (I : Ideal (Poly K 2)) {t : ℕ}
    (hn : 0 < finrank K (binaryIdealPiece I t)) :
    finrank K (binaryIdealPiece I t) < finrank K (binaryIdealPiece I (t + 1)) := by
  classical
  let W := binaryIdealPiece I t
  let m (x : Fin 2) := (variableMul (K := K) x t).comp W.subtype
  have hm (x : Fin 2) : Function.Injective (m x) :=
    (variableMul_injective x t).comp W.injective_subtype
  have hm_mem (x : Fin 2) (f : W) : m x f ∈ binaryIdealPiece I (t + 1) := by
    apply (mem_binaryIdealPiece I _ _).2
    exact I.mul_mem_left _ ((mem_binaryIdealPiece I _ _).1 f.property)
  let P (j : ℕ) := ∃ f : W, f.val.val ≠ 0 ∧ degreeOf (0 : Fin 2) f.val.val = j
  have hbounded (f : W) : degreeOf (0 : Fin 2) f.val.val ≤ t :=
    (degreeOf_le_totalDegree _ _).trans f.val.property.totalDegree_le
  have hnontrivial : Nontrivial W := (Module.finrank_pos_iff.mp hn)
  obtain ⟨f, hf⟩ := exists_ne (0 : W)
  have hnonzero : f.val.val ≠ 0 := fun h => hf (Subtype.ext (Subtype.ext h))
  let j := Nat.findGreatest P t
  have hj : P j := Nat.findGreatest_spec (hbounded f) ⟨f, hnonzero, rfl⟩
  obtain ⟨w, hw, hwj⟩ := hj
  have hmax (u : W) : degreeOf (0 : Fin 2) u.val.val ≤ j := by
    by_cases hu : u.val.val = 0
    · simp [hu]
    · exact Nat.le_findGreatest (hbounded u) ⟨u, hu, rfl⟩
  have hle : (m 1).range ≤ binaryIdealPiece I (t + 1) := by
    rintro p ⟨u, rfl⟩
    exact hm_mem 1 u
  have hwout : m 0 w ∉ (m 1).range := by
    rintro ⟨u, hu⟩
    have hx : degreeOf (0 : Fin 2) (m 0 w).val = j + 1 := by
      change degreeOf _ (X (0 : Fin 2) * w.val.val) = _
      rw [mul_comm, (degreeOf_mul_X_eq_degreeOf_add_one_iff _ _).2 hw, hwj]
    have hy : degreeOf (0 : Fin 2) (m 1 u).val ≤ j := by
      change degreeOf _ (X (1 : Fin 2) * u.val.val) ≤ _
      rw [mul_comm, degreeOf_mul_X_of_ne _ (by decide)]
      exact hmax u
    rw [hu, hx] at hy
    omega
  have hlt : (m 1).range < binaryIdealPiece I (t + 1) :=
    lt_of_le_of_ne hle fun h => hwout (h ▸ hm_mem 0 w)
  have hr := Submodule.finrank_lt_finrank_of_lt hlt
  rwa [← (LinearEquiv.ofInjective (m 1) (hm 1)).finrank_eq] at hr

theorem binary_hilbertFunction_succ_le (I : Ideal (Poly K 2)) {t : ℕ}
    (ht : hilbertFunction K 2 I t < t + 1) :
    hilbertFunction K 2 I (t + 1) ≤ hilbertFunction K 2 I t := by
  have he := binary_hilbertFunction_add_piece I t
  have hnext := binary_hilbertFunction_add_piece I (t + 1)
  have hlt := binaryIdealPiece_finrank_lt I (t := t) (by omega)
  omega

theorem binary_hilbertFunction_le_of_deficit (I : Ideal (Poly K 2)) {i j : ℕ}
    (hij : i ≤ j) (hi : hilbertFunction K 2 I i < i + 1) :
    hilbertFunction K 2 I j ≤ hilbertFunction K 2 I i := by
  induction j with
  | zero => simp [show i = 0 by omega]
  | succ j ih =>
    by_cases h : i = j + 1
    · simp [h]
    · have h' := ih (by omega)
      have hj : hilbertFunction K 2 I j < j + 1 := by omega
      exact (binary_hilbertFunction_succ_le I hj).trans h'

end Binary

section CoordinateSection

variable {K : Type*} [Field K]

private def renameForms (i : Fin 3) (t : ℕ) : Forms K 2 t →ₗ[K] Forms K 3 t :=
  ((rename i.succAbove : Poly K 2 →ₐ[K] Poly K 3).toLinearMap.comp
    (Forms K 2 t).subtype).codRestrict (Forms K 3 t) fun f => f.property.rename_isHomogeneous

private def killVariableForm (i : Fin 3) {t : ℕ} (f : Forms K 3 t) : Forms K 2 t :=
  ⟨f.val.killCompl (Fin.succAbove_right_injective (p := i)), by
    intro m hm
    change (Finsupp.weight (fun _ : Fin 2 => (1 : ℕ))) m = t
    rw [← Finsupp.degree_eq_weight_one, ← Finsupp.degree_mapDomain i.succAbove m,
      Finsupp.degree_eq_weight_one]
    have hm' : f.val.coeff (m.mapDomain i.succAbove) ≠ 0 := by
      rw [← MvPolynomial.coeff_killCompl (Fin.succAbove_right_injective (p := i))]
      exact hm
    exact f.property hm'⟩

private theorem sub_rename_killVariable_mem (i : Fin 3) {t : ℕ} (f : Forms K 3 t) :
    f.val - rename i.succAbove (killVariableForm i f).val ∈
      Ideal.span ({X i} : Set (Poly K 3)) := by
  classical
  rw [← Set.image_singleton, MvPolynomial.mem_ideal_span_X_image]
  intro m hm
  refine ⟨i, Set.mem_singleton _, ?_⟩
  intro hmi
  have hsub : ↑m.support ⊆ Set.range i.succAbove := by
    rw [Fin.range_succAbove]
    intro j hj heq
    have : j = i := heq
    subst j
    exact (Finsupp.mem_support_iff.mp hj) hmi
  let m' := m.comapDomain i.succAbove (Fin.succAbove_right_injective (p := i)).injOn
  have hm' : m'.mapDomain i.succAbove = m :=
    m.mapDomain_comapDomain i.succAbove (Fin.succAbove_right_injective (p := i)) hsub
  have heq : (rename i.succAbove (killVariableForm i f).val).coeff m = f.val.coeff m := by
    rw [← hm', coeff_rename_mapDomain _ (Fin.succAbove_right_injective (p := i))]
    exact coeff_killCompl (Fin.succAbove_right_injective (p := i))
  exact (MvPolynomial.mem_support_iff.1 hm) (by rw [coeff_sub, heq, sub_self])

/-- After adding a coordinate to a ternary ideal, its degreewise quotient
is the binary quotient obtained by contracting the ideal along renaming. -/
theorem hilbertFunction_coordinate_section (I : Ideal (Poly K 3)) (i : Fin 3) (t : ℕ) :
    hilbertFunction K 3 (I ⊔ Ideal.span {X i}) t =
      hilbertFunction K 2 ((I ⊔ Ideal.span {X i}).comap (rename i.succAbove)) t := by
  let J : Ideal (Poly K 3) := I ⊔ Ideal.span {X i}
  let f := formToRingQuotient K 3 J t
  let g := f.comp (renameForms i t)
  let h := formToRingQuotient K 2 (J.comap (rename i.succAbove)) t
  have hrange : g.range = f.range := by
    apply le_antisymm
    · rintro y ⟨x, rfl⟩
      exact ⟨renameForms i t x, rfl⟩
    · rintro y ⟨x, rfl⟩
      refine ⟨killVariableForm i x, ?_⟩
      change Ideal.Quotient.mk J (rename i.succAbove (killVariableForm i x).val) =
        Ideal.Quotient.mk J x.val
      have hzero := Ideal.Quotient.eq_zero_iff_mem.2
        (show x.val - rename i.succAbove (killVariableForm i x).val ∈ J from
          Ideal.mem_sup_right (sub_rename_killVariable_mem i x))
      rw [map_sub, sub_eq_zero] at hzero
      exact hzero.symm
  have hker : g.ker = h.ker := by
    ext x
    simp only [LinearMap.mem_ker]
    change Ideal.Quotient.mk J (rename i.succAbove x.val) = 0 ↔
      Ideal.Quotient.mk (J.comap (rename i.succAbove)) x.val = 0
    simp only [Ideal.Quotient.eq_zero_iff_mem]
    rfl
  have h₁ := g.finrank_range_add_finrank_ker
  have h₂ := h.finrank_range_add_finrank_ker
  rw [hker, hrange] at h₁
  change finrank K f.range = finrank K h.range
  omega

end CoordinateSection

section Contraction

attribute [local instance] MvPolynomial.gradedAlgebra

variable {K : Type*} [Field K]

private def coordinateForm {n : ℕ} (x : Fin n) : Forms K n 1 :=
  ⟨X x, isHomogeneous_X K x⟩

set_option backward.isDefEq.respectTransparency false in
/-- The degreewise colon exact sequence for a homogeneous ideal and a
coordinate. Membership in the colon ideal is specified by multiplication. -/
theorem hilbertFunction_adjoin_coordinate_split {n : ℕ} (I L : Ideal (Poly K n))
    (hI : I.IsHomogeneous (Forms K n)) (x : Fin n)
    (hL : ∀ p : Poly K n, p ∈ L ↔ X x * p ∈ I) (t : ℕ) :
    hilbertFunction K n I (t + 1) =
      hilbertFunction K n L t + hilbertFunction K n (I ⊔ Ideal.span {X x}) (t + 1) := by
  let J : Ideal (Poly K n) := I ⊔ Ideal.span {X x}
  let F := formToRingQuotient K n I (t + 1)
  let H := formToRingQuotient K n J (t + 1)
  let G := variableMul (K := K) x t
  let C := formToRingQuotient K n L t
  have hker : H.ker = G.range ⊔ F.ker := by
    ext p
    rw [Submodule.mem_sup, LinearMap.mem_ker]
    change Ideal.Quotient.mk J p.val = 0 ↔ _
    rw [Ideal.Quotient.eq_zero_iff_mem, show J = Ideal.span {X x} ⊔ I from sup_comm _ _,
      Ideal.mem_span_singleton_sup]
    constructor
    · rintro ⟨a, b, hb, hab⟩
      let a' : Forms K n t := ⟨homogeneousComponent t a, homogeneousComponent_mem t a⟩
      let b' : Forms K n (t + 1) :=
        ⟨homogeneousComponent (t + 1) b, homogeneousComponent_mem (t + 1) b⟩
      refine ⟨G a', ⟨a', rfl⟩, b', ?_, ?_⟩
      · change Ideal.Quotient.mk I b'.val = 0
        exact Ideal.Quotient.eq_zero_iff_mem.2 (homogeneousComponent_mem_of_mem hI hb _)
      · apply Subtype.ext
        have hc := homogeneousComponent_mul_project (t := t + 1) (coordinateForm x) a
        change homogeneousComponent (t + 1) (X x * a) =
          X x * (if 1 ≤ t + 1 then homogeneousComponent (t + 1 - 1) a else 0) at hc
        rw [ite_eq_left (by omega : 1 ≤ t + 1), Nat.add_sub_cancel] at hc
        have hd := congrArg (homogeneousComponent (t + 1)) hab
        rw [homogeneousComponent_eq_self p.property, map_add, mul_comm a (X x), hc] at hd
        change X x * homogeneousComponent t a + homogeneousComponent (t + 1) b = p.val
        exact hd
    · rintro ⟨_, ⟨a, rfl⟩, b, hb, heq⟩
      have hb' : b.val ∈ I := Ideal.Quotient.eq_zero_iff_mem.1 (LinearMap.mem_ker.1 hb)
      refine ⟨a.val, b.val, hb', ?_⟩
      have hh := congrArg Subtype.val heq
      change X x * a.val + b.val = p.val at hh
      simpa only [mul_comm a.val (X x)] using hh
  have hle : F.ker ≤ H.ker := by
    rw [hker]
    exact le_sup_right
  have hmapker : F.ker.map F = ⊥ := by
    apply eq_bot_iff.mpr
    rintro z ⟨a, ha, rfl⟩
    exact ha
  have hmap : H.ker.map F = (F.comp G).range := by
    rw [hker, Submodule.map_sup, hmapker, sup_bot_eq, LinearMap.range_comp]
  have hdim := LinearMap.finrank_range_add_finrank_ker (K := K)
    (V := H.ker) (V₂ := Poly K n ⧸ I) (F.domRestrict H.ker)
  rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict,
    (Submodule.comapSubtypeEquivOfLe hle).finrank_eq, hmap] at hdim
  have hFG : (F.comp G).ker = C.ker := by
    ext p
    simp only [LinearMap.mem_ker]
    change Ideal.Quotient.mk I (X x * p.val) = 0 ↔ Ideal.Quotient.mk L p.val = 0
    simp only [Ideal.Quotient.eq_zero_iff_mem]
    exact (hL p.val).symm
  have hrange : finrank K (F.comp G).range = finrank K C.range := by
    rw [← (F.comp G).quotKerEquivRange.finrank_eq, ← C.quotKerEquivRange.finrank_eq, hFG]
  rw [hrange] at hdim
  have hF := F.finrank_range_add_finrank_ker
  have hH := H.finrank_range_add_finrank_ker
  change finrank K F.range = finrank K C.range + finrank K H.range
  omega

/-- The Hilbert function of the apolar quotient of a ternary functional. -/
def ternaryApolarHilbert {e : ℕ} (φ : Module.Dual K (Forms K 3 e)) (t : ℕ) : ℕ :=
  hilbertFunction K 3 (apolarIdeal (extendGradedFunctional (Forms K 3) φ)) t

theorem ternaryApolarHilbert_symm {e : ℕ} (φ : Module.Dual K (Forms K 3 e)) {t : ℕ}
    (ht : t ≤ e) : ternaryApolarHilbert φ (e - t) = ternaryApolarHilbert φ t :=
  (finrank_toApolarQuotient_symm (Forms K 3) φ ht).symm

private theorem exists_coordinate_not_in_apolarIdeal {e : ℕ} (he : 0 < e)
    {φ : Module.Dual K (Forms K 3 e)} (hφ : φ ≠ 0) :
    ∃ x : Fin 3, (X x : Poly K 3) ∉ apolarIdeal (extendGradedFunctional (Forms K 3) φ) := by
  by_contra! h
  apply hφ
  ext p
  have hle : idealOfVars (Fin 3) K ≤ apolarIdeal (extendGradedFunctional (Forms K 3) φ) :=
    Ideal.span_le.2 (by rintro _ ⟨x, rfl⟩; exact h x)
  have hp : p.val ∈ idealOfVars (Fin 3) K := by
    rw [← pow_one (idealOfVars (Fin 3) K), mem_pow_idealOfVars_iff]
    intro m hm
    have hf := p.property (MvPolynomial.mem_support_iff.1 hm)
    change (Finsupp.weight (fun _ : Fin 3 => (1 : ℕ))) m = e at hf
    rw [← Finsupp.degree_eq_weight_one] at hf
    omega
  have hap := (mem_apolarIdeal_iff _ _).1 (hle hp) 1
  rw [mul_one, extendGradedFunctional_apply_coe] at hap
  exact hap

/-- Stanley first-half monotonicity for every nonzero ternary apolar
functional. The proof inducts after contracting by a coordinate and uses
the binary Hilbert function of the coordinate section. -/
theorem ternaryApolarHilbert_firstHalfMonotone {e : ℕ}
    (φ : Module.Dual K (Forms K 3 e)) (hφ : φ ≠ 0) :
    FirstHalfMonotone e (ternaryApolarHilbert φ) := by
  induction e using Nat.strong_induction_on with
  | h e ih =>
    by_cases he0 : e = 0
    · intro i hi hhalf
      omega
    have he : 1 ≤ e := by omega
    obtain ⟨x, hx⟩ := exists_coordinate_not_in_apolarIdeal (by omega) hφ
    let I := apolarIdeal (extendGradedFunctional (Forms K 3) φ)
    let g := coordinateForm (K := K) x
    let ψ := contractGradedFunctional (Forms K 3) φ g
    let B := (I ⊔ Ideal.span {X x}).comap (rename x.succAbove)
    have hψ : ψ ≠ 0 := by
      intro hzero
      have hf := contractFunctional_ne_zero_of_not_mem_apolarIdeal hx
      apply hf
      change contractFunctional (extendGradedFunctional (Forms K 3) φ) g.val = 0
      change contractGradedFunctional (Forms K 3) φ g = 0 at hzero
      rw [← extend_contractGradedFunctional (Forms K 3) φ g he, hzero]
      ext p
      rfl
    have hsplit (t : ℕ) : ternaryApolarHilbert φ (t + 1) =
        ternaryApolarHilbert ψ t + hilbertFunction K 2 B (t + 1) := by
      have hL := mem_apolarIdeal_contractGradedFunctional_iff (Forms K 3) φ g he
      have hh := hilbertFunction_adjoin_coordinate_split I _
        (gradedApolarIdeal_isHomogeneous (Forms K 3) φ) x hL t
      rw [hilbertFunction_coordinate_section] at hh
      exact hh
    have hstart : ternaryApolarHilbert φ 0 ≤ ternaryApolarHilbert φ 1 := by
      have h0 : ternaryApolarHilbert φ 0 ≤ 1 := by
        have hm := (formToRingQuotient K 3 I 0).finrank_range_le
        rwa [finrank_forms, Nat.choose_zero_right] at hm
      have h1 : 0 < ternaryApolarHilbert φ 1 := by
        apply Nat.pos_of_ne_zero
        intro hz
        exact hx ((hilbertFunction_eq_zero_iff I 1).1 hz g)
      omega
    exact firstHalfMonotone_of_contraction (ternaryApolarHilbert φ)
      (ternaryApolarHilbert ψ) (hilbertFunction K 2 B)
      (fun i hi => ternaryApolarHilbert_symm φ hi)
      (fun i hi => ternaryApolarHilbert_symm ψ (by omega))
      (ih (e - 1) (by omega) ψ hψ) hsplit hstart
      (binary_hilbertFunction_le B) (fun _ _ => binary_hilbertFunction_le_of_deficit B)

end Contraction

section QuotientContraction

attribute [local instance] MvPolynomial.gradedAlgebra

variable {K : Type*} [Field K]

private theorem finrank_range_compl₁₂_surjective
    {U V W X : Type*} [AddCommGroup U] [AddCommGroup V] [AddCommGroup W] [AddCommGroup X]
    [Module K U] [Module K V] [Module K W] [Module K X]
    (B : V →ₗ[K] X →ₗ[K] K) (f : U →ₗ[K] V) (g : W →ₗ[K] X)
    (hf : Function.Surjective f) (hg : Function.Surjective g) :
    finrank K (B.compl₁₂ f g).range = finrank K B.range := by
  have he : B.compl₁₂ f g = g.dualMap.comp (B.comp f) := rfl
  rw [he, LinearMap.range_comp,
    LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.2 hf),
    ← LinearMap.range_domRestrict]
  have hi : Function.Injective (g.dualMap.domRestrict B.range) :=
    (LinearMap.dualMap_injective_of_surjective hg).comp B.range.injective_subtype
  exact (LinearEquiv.ofInjective _ hi).finrank_eq.symm

/-- Rank of the homogeneous contraction in a graded quotient of the
ternary polynomial ring. -/
def quotientTernaryContractionRank (I : Ideal (Poly K 3)) (hI : I.IsHomogeneous (Forms K 3))
    {e : ℕ} (φ : Module.Dual K (quotientGrade (Forms K 3) I e)) (t : ℕ) : ℕ :=
  letI := quotientGradedAlgebra (Forms K 3) I hI
  finrank K (apolarContraction (extendGradedFunctional (quotientGrade (Forms K 3) I) φ)
    (quotientGrade (Forms K 3) I t) (quotientGrade (Forms K 3) I (e - t))).range

/-- Pullback preserves contraction rank because the homogeneous quotient
maps on both factors are surjective. -/
theorem quotientTernaryContractionRank_eq_ternaryApolarHilbert
    (I : Ideal (Poly K 3)) (hI : I.IsHomogeneous (Forms K 3))
    {e : ℕ} (φ : Module.Dual K (quotientGrade (Forms K 3) I e)) {t : ℕ} (ht : t ≤ e) :
    quotientTernaryContractionRank I hI φ t =
      ternaryApolarHilbert (φ.comp (quotientGradeMap (Forms K 3) I e)) t := by
  let P := Forms K 3
  let Q := quotientGrade P I
  let : GradedAlgebra Q := quotientGradedAlgebra P I hI
  let q (v : ℕ) := quotientGradeMap P I v
  let ψ := φ.comp (q e)
  let B := apolarContraction (extendGradedFunctional Q φ) (Q t) (Q (e - t))
  let C := apolarContraction (extendGradedFunctional P ψ) (P t) (P (e - t))
  have hB : C = B.compl₁₂ (q t) (q (e - t)) := by
    ext x y
    change extendGradedFunctional P ψ (x.val * y.val) =
      extendGradedFunctional Q φ ((q t x).val * (q (e - t) y).val)
    have hsum : t + (e - t) = e := Nat.add_sub_of_le ht
    let z : P e := ⟨x.val * y.val, by
      simpa only [hsum] using
        (SetLike.GradedMul.mul_mem x.property y.property : x.val * y.val ∈ P (t + (e - t)))⟩
    have hz : (q e z).val = (q t x).val * (q (e - t) y).val :=
      map_mul (Ideal.Quotient.mk I) x.val y.val
    rw [← hz]
    change extendGradedFunctional P ψ z.val = extendGradedFunctional Q φ (q e z).val
    rw [extendGradedFunctional_apply_coe, extendGradedFunctional_apply_coe]
    rfl
  have hr := finrank_range_compl₁₂_surjective B (q t) (q (e - t))
    (quotientGradeMap_surjective P I t) (quotientGradeMap_surjective P I (e - t))
  rw [← hB] at hr
  change finrank K B.range = finrank K (toApolarQuotient P ψ t).range
  rw [finrank_toApolarQuotient_eq_contraction P ψ ht]
  exact hr.symm

/-- First-half monotonicity for contractions in any graded quotient of the
ternary polynomial ring, including plane curves and plane sections. -/
theorem quotientTernaryContractionRank_firstHalfMonotone
    (I : Ideal (Poly K 3)) (hI : I.IsHomogeneous (Forms K 3))
    {e : ℕ} (φ : Module.Dual K (quotientGrade (Forms K 3) I e)) (hφ : φ ≠ 0) :
    FirstHalfMonotone e (quotientTernaryContractionRank I hI φ) := by
  let q := quotientGradeMap (Forms K 3) I e
  have hψ : φ.comp q ≠ 0 := by
    intro hz
    apply hφ
    ext x
    obtain ⟨v, rfl⟩ := quotientGradeMap_surjective (Forms K 3) I e x
    exact LinearMap.congr_fun hz v
  intro i hi hhalf
  rw [quotientTernaryContractionRank_eq_ternaryApolarHilbert I hI φ (by omega : i - 1 ≤ e),
    quotientTernaryContractionRank_eq_ternaryApolarHilbert I hI φ (by omega : i ≤ e)]
  exact ternaryApolarHilbert_firstHalfMonotone (φ.comp q) hψ i hi hhalf

theorem quotientTernaryContractionRank_symm
    (I : Ideal (Poly K 3)) (hI : I.IsHomogeneous (Forms K 3))
    {e : ℕ} (φ : Module.Dual K (quotientGrade (Forms K 3) I e)) {i : ℕ} (hi : i ≤ e) :
    quotientTernaryContractionRank I hI φ (e - i) = quotientTernaryContractionRank I hI φ i := by
  rw [quotientTernaryContractionRank_eq_ternaryApolarHilbert I hI φ (Nat.sub_le e i),
    quotientTernaryContractionRank_eq_ternaryApolarHilbert I hI φ hi]
  exact ternaryApolarHilbert_symm _ hi

theorem quotientTernaryContractionRank_le_of_complement
    (I : Ideal (Poly K 3)) (hI : I.IsHomogeneous (Forms K 3))
    {e : ℕ} (φ : Module.Dual K (quotientGrade (Forms K 3) I e)) (hφ : φ ≠ 0)
    {i j : ℕ} (hj : j ≤ e) (hij : i ≤ j) (hij' : i ≤ e - j) :
    quotientTernaryContractionRank I hI φ i ≤ quotientTernaryContractionRank I hI φ j :=
  firstHalfMonotone_le_of_complement (fun _ hi => quotientTernaryContractionRank_symm I hI φ hi)
    (quotientTernaryContractionRank_firstHalfMonotone I hI φ hφ) hj hij hij'

end QuotientContraction

section PrincipalAnnihilator

variable {K A : Type*} [Field K] [CommRing A] [Algebra K A]
    (grade : ℕ → Submodule K A) [GradedAlgebra grade]

/-- When the degree piece of the apolar ideal is identified with that of
another ideal, contraction rank equals the corresponding quotient dimension. -/
theorem finrank_apolarContraction_eq_quotientGrade_of_annihilator_eq
    {e i : ℕ} [FiniteDimensional K (grade i)] (φ : Module.Dual K (grade e))
    (J : Ideal A) (hi : i ≤ e)
    (hAnn : ∀ f : grade i, f.val ∈ apolarIdeal (extendGradedFunctional grade φ) ↔ f.val ∈ J) :
    finrank K (apolarContraction (extendGradedFunctional grade φ) (grade i) (grade (e - i))).range =
      finrank K (quotientGrade grade J i) := by
  let f := toApolarQuotient grade φ i
  let g := quotientGradeMap grade J i
  have hker : f.ker = g.ker := by
    ext x
    rw [LinearMap.mem_ker, LinearMap.mem_ker]
    change Ideal.Quotient.mk _ x.val = 0 ↔ g x = 0
    have hg : g x = 0 ↔ Ideal.Quotient.mk J x.val = 0 :=
      ⟨congrArg Subtype.val, fun hg => Subtype.ext hg⟩
    rw [hg, Ideal.Quotient.eq_zero_iff_mem, Ideal.Quotient.eq_zero_iff_mem]
    exact hAnn x
  have h₁ := f.finrank_range_add_finrank_ker
  have h₂ := g.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (quotientGradeMap_surjective grade J i),
    finrank_top, ← hker] at h₂
  rw [← finrank_toApolarQuotient_eq_contraction grade φ hi]
  change finrank K f.range = _
  omega

/-- Below the initial degree of the apolar ideal, every contraction has
full rank on its source. -/
theorem finrank_apolarContraction_eq_of_annihilator_trivial
    {e i : ℕ} (φ : Module.Dual K (grade e)) (hi : i ≤ e)
    (hAnn : ∀ f : grade i, f.val ∈ apolarIdeal (extendGradedFunctional grade φ) → f = 0) :
    finrank K (apolarContraction (extendGradedFunctional grade φ) (grade i) (grade (e - i))).range =
      finrank K (grade i) := by
  rw [← finrank_toApolarQuotient_eq_contraction grade φ hi]
  apply LinearMap.finrank_range_of_inj
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro f hf
  exact hAnn f (Ideal.Quotient.eq_zero_iff_mem.1 hf)

/-- A principal apolar component in a domain has dimension given by its
shifted source. This is the contraction-rank formula used for the generic
plane curve after the principal-annihilator argument. -/
theorem finrank_apolarContraction_eq_sub_of_principal_annihilator
    [IsDomain A] {e i j : ℕ} [FiniteDimensional K (grade i)]
    (φ : Module.Dual K (grade e)) (Y : grade j) (hY : Y.val ≠ 0)
    (hji : j ≤ i) (hie : i ≤ e)
    (hAnn : ∀ f : grade i, f.val ∈ apolarIdeal (extendGradedFunctional grade φ) ↔
      f.val ∈ Ideal.span {Y.val}) :
    finrank K (apolarContraction (extendGradedFunctional grade φ) (grade i) (grade (e - i))).range =
      finrank K (grade i) - finrank K (grade (i - j)) := by
  rw [finrank_apolarContraction_eq_quotientGrade_of_annihilator_eq grade φ _ hie hAnn]
  have hd := finrank_quotientGrade_add_finrank grade Y hY hji
  omega

end PrincipalAnnihilator

section GenericCurveContraction

attribute [local instance] MvPolynomial.gradedAlgebra

variable {K σ : Type*} [Field K] [Finite σ] {a : ℕ} {c : TernaryRemainderIndex a → σ}

set_option backward.isDefEq.respectTransparency false in
/-- The apolar rank formula for a generic plane curve below the degree of
its equation, including the degrees before the principal annihilator starts. -/
theorem genericCurveContractionRank_eq_choose_sub
    (ha : 0 < a) {e i j : ℕ} (hi : i < a) (hie : i ≤ e)
    (φ : Module.Dual (GenericCurveField K σ) (genericCurveGrade K a c e))
    (Y : genericCurveGrade K a c j) (hY : Y.val ≠ 0)
    (hAnn : letI := genericCurveGradedAlgebra K a c
      ∀ f : genericCurveGrade K a c i,
        f.val ∈ apolarIdeal (extendGradedFunctional (K := GenericCurveField K σ)
          (A := GenericCurveRing K a c) (genericCurveGrade K a c) φ) ↔
          f.val ∈ Ideal.span {Y.val}) :
    quotientTernaryContractionRank (genericCurveIdeal K a c)
      (genericCurveIdeal_isHomogeneous K a c) φ i =
      (i + 2).choose 2 - if j ≤ i then (i - j + 2).choose 2 else 0 := by
  let : GradedAlgebra (genericCurveGrade K a c) := genericCurveGradedAlgebra K a c
  let : IsDomain (GenericCurveRing K a c) := (genericCurveRing_factorial K a c ha).1
  change finrank (GenericCurveField K σ)
    (apolarContraction (K := GenericCurveField K σ) (A := GenericCurveRing K a c)
      (extendGradedFunctional (K := GenericCurveField K σ) (A := GenericCurveRing K a c)
        (genericCurveGrade K a c) φ)
      (genericCurveGrade K a c i) (genericCurveGrade K a c (e - i))).range = _
  by_cases hji : j ≤ i
  · rw [ite_eq_left hji, finrank_apolarContraction_eq_sub_of_principal_annihilator
      (K := GenericCurveField K σ) (A := GenericCurveRing K a c)
      (genericCurveGrade K a c) φ Y hY hji hie hAnn,
      finrank_genericCurveGrade_below K a c hi,
      finrank_genericCurveGrade_below K a c ((Nat.sub_le i j).trans_lt hi)]
  · rw [ite_eq_right hji, Nat.sub_zero, finrank_apolarContraction_eq_quotientGrade_of_annihilator_eq
      (K := GenericCurveField K σ) (A := GenericCurveRing K a c)
      (genericCurveGrade K a c) φ _ hie hAnn,
      finrank_quotientGrade_eq_of_lt_degree (K := GenericCurveField K σ) (A := GenericCurveRing K a c)
        (genericCurveGrade K a c) Y (lt_of_not_ge hji),
      finrank_genericCurveGrade_below K a c hi]

end GenericCurveContraction

section TernaryCompleteIntersection

def finiteDifference (d : ℤ) (g : ℤ → ℤ) (v : ℤ) : ℤ := g v - g (v - d)

theorem twiceTernaryHilbert_eq_zero_of_neg {x : ℤ} (hx : x < 0) :
    twiceTernaryHilbert x = 0 := by
  unfold twiceTernaryHilbert
  rw [max_eq_right (by omega : x + 1 ≤ 0), zero_mul]

private theorem twiceTernaryHilbert_reflected (x : ℤ) :
    twiceTernaryHilbert (-x - 3) = (x + 1) * (x + 2) - twiceTernaryHilbert x := by
  by_cases hx : 0 ≤ x
  · rw [twiceTernaryHilbert_eq_zero_of_neg (show -x - 3 < 0 by omega)]
    simp [twiceTernaryHilbert, max_eq_left (by omega : 0 ≤ x+1),
      max_eq_left (by omega : 0 ≤ x+2)]
  · rw [twiceTernaryHilbert_eq_zero_of_neg (show x < 0 by omega)]
    by_cases h : x ≤ -3
    · unfold twiceTernaryHilbert
      rw [max_eq_left (by omega : 0 ≤ -x - 3 + 1), max_eq_left (by omega : 0 ≤ -x - 3 + 2)]
      ring
    · rw [twiceTernaryHilbert_eq_zero_of_neg (show -x - 3 < 0 by omega), sub_zero]
      have h' : x = -2 ∨ x = -1 := by omega
      rcases h' with rfl | rfl <;> decide

/-- Three differences kill the reflected quadratic tail of the ternary
series. This gives the complete-intersection symmetry in all integer grades. -/
theorem finiteDifference_CI3_reflect (a j e t : ℤ) :
    finiteDifference e (finiteDifference j (finiteDifference a twiceTernaryHilbert)) t =
      finiteDifference e (finiteDifference j (finiteDifference a twiceTernaryHilbert))
        (a + j + e - 3 - t) := by
  set u := a + j + e - 3 - t
  unfold finiteDifference
  rw [show u - e - j - a = -t - 3 by dsimp [u]; ring,
    show u - e - j = -(t - a) - 3 by dsimp [u]; ring,
    show u - e - a = -(t - j) - 3 by dsimp [u]; ring,
    show u - j - a = -(t - e) - 3 by dsimp [u]; ring,
    show u - e = -(t - j - a) - 3 by dsimp [u]; ring,
    show u - j = -(t - e - a) - 3 by dsimp [u]; ring,
    show u - a = -(t - e - j) - 3 by dsimp [u]; ring,
    show u = -(t - e - j - a) - 3 by dsimp [u]; ring]
  simp only [twiceTernaryHilbert_reflected]
  ring

/-- If the complementary degree is lower than every equation degree, the
complete-intersection dimension is just the ambient dimension in that degree. -/
theorem finiteDifference_CI3_small_complement {a j e : ℤ} (t : ℤ)
    (ha : 0 < a) (hj : 0 < j) (_he : 0 < e)
    (h₁ : a + j + e - 3 - t < a) (h₂ : a + j + e - 3 - t < j)
    (h₃ : a + j + e - 3 - t < e) :
    finiteDifference e (finiteDifference j (finiteDifference a twiceTernaryHilbert)) t =
      twiceTernaryHilbert (a + j + e - 3 - t) := by
  rw [finiteDifference_CI3_reflect]
  set u := a + j + e - 3 - t with hu
  unfold finiteDifference
  rw [twiceTernaryHilbert_eq_zero_of_neg (show u - a < 0 by omega),
    twiceTernaryHilbert_eq_zero_of_neg (show u - j < 0 by omega),
    twiceTernaryHilbert_eq_zero_of_neg (show u - j - a < 0 by omega),
    twiceTernaryHilbert_eq_zero_of_neg (show u - e < 0 by omega),
    twiceTernaryHilbert_eq_zero_of_neg (show u - e - a < 0 by omega),
    twiceTernaryHilbert_eq_zero_of_neg (show u - e - j < 0 by omega),
    twiceTernaryHilbert_eq_zero_of_neg (show u - e - j - a < 0 by omega)]
  simp

end TernaryCompleteIntersection

end FrobergFour.Mixed

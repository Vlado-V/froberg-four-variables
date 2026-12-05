module

public import FrobergFour.Mixed.GenericCompleteIntersection
public import FrobergFour.Mixed.QuotientGrading
public import FrobergFour.Mixed.ReflectionGeneric
import Mathlib.Algebra.CharP.Algebra

/-! Restriction to a coordinate plane and selection of a sublist retain
independent coordinates of the full ambient coefficient tuple. -/

@[expose] public section

noncomputable section

namespace FrobergFourMixed

open MvPolynomial

variable {p q : ℕ}

/-- The coefficients of the restricted sublist are the ambient coefficients
on its monomials that omit the first variable. -/
def planeSublistCoefficientIndex (n : ℕ) (D : Fin p → ℕ) (d : Fin q → ℕ)
    (e : Fin q ↪ Fin p) (h : ∀ i, D (e i) = d i) :
    CoefficientIndex n d ↪ CoefficientIndex (n + 1) D :=
  (coordinateCoefficientIndex n d).trans (coefficientIndexEmbedding (n + 1) D d e h)

theorem coordinateSectionForms_coefficientSublist {K : Type*} [Field K]
    (n : ℕ) (D : Fin p → ℕ) (d : Fin q → ℕ) (e : Fin q ↪ Fin p)
    (h : ∀ i, D (e i) = d i) (a : CoefficientIndex (n + 1) D → K) :
    (fun i => coordinateSectionForms n (d i)
        (formOfDegreeEq (h i) (coefficientForms K (n + 1) D a (e i)))) =
      coefficientForms K n d (a ∘ planeSublistCoefficientIndex n D d e h) := by
  funext i
  rw [← congrFun (coefficientForms_restrict D d e h a) i]
  exact coordinateSectionForms_coefficientForms _ i

/-- A nonzero polynomial in an embedded family of coefficient variables
remains nonzero on the universal coefficient tuple. -/
theorem eval₂_genericCoefficients_comp_embedding_ne_zero {σ : Type*}
    (n : ℕ) (D : Fin p → ℕ) (e : σ ↪ CoefficientIndex n D)
    (φ : ℚ →+* GenericField n D) {P : MvPolynomial σ ℚ} (hP : P ≠ 0) :
    eval₂ φ (genericCoefficients n D ∘ e) P ≠ 0 := by
  rw [← eval₂_rename]
  let R := MvPolynomial (CoefficientIndex n D) ℚ
  let F := GenericField n D
  have hEval : eval₂Hom φ (genericCoefficients n D) = algebraMap R F := by
    apply MvPolynomial.ringHom_ext
    · intro c
      rw [eval₂Hom_C]
      exact RingHom.congr_fun (Subsingleton.elim φ ((algebraMap R F).comp C)) c
    · intro i
      exact eval₂_X _ _ _
  change eval₂Hom φ (genericCoefficients n D) (rename e P) ≠ 0
  rw [hEval]
  apply (map_ne_zero_iff _ (IsFractionRing.injective R F)).mpr
  exact fun hz => hP ((rename_eq_zero_iff_of_injective P e.injective).mp hz)

/-- Each coordinate-plane sublist of the universal ambient tuple has the
generic Hilbert function for its degrees in one fewer variable. -/
theorem genericHilbertFunction_coordinateSection_sublist (n : ℕ)
    (D : Fin p → ℕ) (d : Fin q → ℕ) (e : Fin q ↪ Fin p)
    (h : ∀ i, D (e i) = d i) (t : ℕ) :
    let F := GenericField (n + 1) D
    let a := genericCoefficients (n + 1) D
    hilbertFunction F n (degreeIdeal F n d (fun i =>
      coordinateSectionForms n (d i)
        (formOfDegreeEq (h i) (coefficientForms F (n + 1) D a (e i))))) t =
      genericHilbertFunction n d t := by
  dsimp only
  rw [coordinateSectionForms_coefficientSublist n D d e h]
  let F := GenericField (n + 1) D
  let a := genericCoefficients (n + 1) D
  let b := planeSublistCoefficientIndex n D d e h
  let : CharZero F := charZero_of_injective_algebraMap (algebraMap ℚ F).injective
  obtain ⟨P, hP, hOpen⟩ := genericHilbertFunction_principal_open (n := n) d t
  exact hOpen F (a ∘ b)
    (eval₂_genericCoefficients_comp_embedding_ne_zero (n + 1) D b (algebraMap ℚ F) hP)

/-- The coordinate is a nonzerodivisor on the quotient of a universal
sublist whose length does not exceed the dimension of the section. -/
theorem genericCoordinate_nonZeroDivisor_of_coefficientSublist (n : ℕ)
    (D : Fin p → ℕ) (d : Fin q → ℕ) (e : Fin q ↪ Fin p)
    (h : ∀ i, D (e i) = d i) (hn : 0 < n) (hq : q ≤ n) :
    let F := GenericField (n + 1) D
    let f := fun i => formOfDegreeEq (h i)
      (coefficientForms F (n + 1) D (genericCoefficients (n + 1) D) (e i))
    let I := degreeIdeal F (n + 1) d f
    Ideal.Quotient.mk I (X 0) ∈ nonZeroDivisors (Poly F (n + 1) ⧸ I) := by
  let F := GenericField (n + 1) D
  let b := coefficientIndexEmbedding (n + 1) D d e h
  let a := genericCoefficients (n + 1) D ∘ b
  let f := fun i => formOfDegreeEq (h i)
    (coefficientForms F (n + 1) D (genericCoefficients (n + 1) D) (e i))
  let I := degreeIdeal F (n + 1) d f
  let g : Forms F (n + 1) 1 := ⟨X 0, isHomogeneous_X F 0⟩
  let : CharZero F := charZero_of_injective_algebraMap (algebraMap ℚ F).injective
  have hf : coefficientForms F (n + 1) d a = f :=
    coefficientForms_restrict D d e h (genericCoefficients (n + 1) D)
  obtain ⟨P, hP, hreg⟩ := rationalPrefixRegularOpen_le.{0}
    (Nat.zero_lt_succ n) (hq.trans (Nat.le_succ n)) d
  have hfr : prefixColonRegular f := hf ▸ hreg F a
    (eval₂_genericCoefficients_comp_embedding_ne_zero (n + 1) D b (algebraMap ℚ F) hP)
  have hs (t : ℕ) :
      (hilbertFunction F (n + 1) (degreeIdeal F (n + 1) (appendDegrees d 1)
        (appendForms f g)) t : ℤ) = predictionCoefficient (n + 1) (appendDegrees d 1) t := by
    rw [degreeIdeal_appendForms]
    change (hilbertFunction F (n + 1) (Ideal.span {X 0} ⊔ degreeIdeal F (n + 1) d f) t : ℤ) = _
    rw [hilbertFunction_adjoin_coordinate]
    change (hilbertFunction F n (degreeIdeal F n d
      (fun i => coordinateSectionForms n (d i) (formOfDegreeEq (h i)
        (coefficientForms F (n + 1) D (genericCoefficients (n + 1) D) (e i))))) t : ℤ) = _
    rw [genericHilbertFunction_coordinateSection_sublist n D d e h,
      genericHilbertFunction_eq_coefficient_of_le hn hq]
    unfold predictionCoefficient
    rw [predictionSeries_append, pow_one, predictionSeries_mul_one_sub_X]
  change Ideal.Quotient.mk I g.val ∈ nonZeroDivisors (Poly F (n + 1) ⧸ I)
  rw [mem_nonZeroDivisors_iff_left]
  intro x hx
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem] at hx
  exact Ideal.Quotient.eq_zero_iff_mem.mpr
    (colon_of_signed_adjoin (Nat.zero_lt_succ n) f g hfr hs y hx)

section ReductionGrading

open FrobergFour.Mixed

variable {K : Type*} [Field K] (n : ℕ) (I : Ideal (Poly K (n + 1)))

theorem coordinateReductionEquiv_map_quotientGrade (u : ℕ) :
    (quotientGrade (quotientGrade (Forms K (n + 1)) I)
      (Ideal.span {Ideal.Quotient.mk I (X 0)}) u).map
      (coordinateReductionEquiv n I).toLinearEquiv.toLinearMap =
        QuotientPiece (I.map (coordinateSection n).toRingHom) u := by
  let L := Ideal.span ({Ideal.Quotient.mk I (X 0)} : Set (Poly K (n + 1) ⧸ I))
  let F := coordinateReductionEquiv n I
  ext z
  constructor
  · rintro ⟨_, ⟨_, ⟨a, ha, rfl⟩, rfl⟩, rfl⟩
    let p : Forms K (n + 1) u := ⟨a, ha⟩
    refine ⟨coordinateSectionForms n u p, ?_⟩
    change Ideal.Quotient.mk (I.map (coordinateSection n).toRingHom) (coordinateSection n a) =
      F (Ideal.Quotient.mk L (Ideal.Quotient.mk I a))
    exact (coordinateReductionEquiv_apply_mk n I a).symm
  · rintro ⟨p, rfl⟩
    obtain ⟨a, ha⟩ := coordinateSectionForms_surjective n u p
    refine ⟨Ideal.Quotient.mk L (Ideal.Quotient.mk I a.val),
      ⟨Ideal.Quotient.mk I a.val, ⟨a.val, a.property, rfl⟩, rfl⟩, ?_⟩
    change F (Ideal.Quotient.mk L (Ideal.Quotient.mk I a.val)) =
      Ideal.Quotient.mk (I.map (coordinateSection n).toRingHom) p.val
    rw [coordinateReductionEquiv_apply_mk]
    exact congrArg (Ideal.Quotient.mk _) (congrArg Subtype.val ha)

/-- Reduction modulo the first coordinate identifies each inherited
homogeneous piece with the corresponding piece of the restricted quotient. -/
def coordinateReductionGradeEquiv (u : ℕ) :
    quotientGrade (quotientGrade (Forms K (n + 1)) I)
      (Ideal.span {Ideal.Quotient.mk I (X 0)}) u ≃ₗ[K]
        QuotientPiece (I.map (coordinateSection n).toRingHom) u :=
  (coordinateReductionEquiv n I).toLinearEquiv.ofSubmodules _ _
    (coordinateReductionEquiv_map_quotientGrade n I u)

@[simp]
theorem coordinateReductionGradeEquiv_apply (u : ℕ)
    (x : quotientGrade (quotientGrade (Forms K (n + 1)) I)
      (Ideal.span {Ideal.Quotient.mk I (X 0)}) u) :
    (coordinateReductionGradeEquiv n I u x).val =
      coordinateReductionEquiv n I x.val :=
  LinearEquiv.ofSubmodules_apply (coordinateReductionEquiv n I).toLinearEquiv _ x

theorem finrank_coordinateReduction_grade (u : ℕ) :
    Module.finrank K (quotientGrade (quotientGrade (Forms K (n + 1)) I)
      (Ideal.span {Ideal.Quotient.mk I (X 0)}) u) =
        hilbertFunction K n (I.map (coordinateSection n).toRingHom) u :=
  (coordinateReductionGradeEquiv n I u).finrank_eq

local notation "L" => Ideal.span ({Ideal.Quotient.mk I (X 0)} :
  Set (Poly K (n + 1) ⧸ I))

local notation "P" => ((Poly K (n + 1) ⧸ I) ⧸ L)

local notation "B" => Ideal.map (AlgHom.toRingHom (coordinateSection n)) I

/-- The ideal generated by the further equations in the plane section of
the ambient quotient. -/
def coordinateReducedTailIdeal {r : ℕ} {d : Fin r → ℕ}
    (g : (i : Fin r) → Forms K (n + 1) (d i)) : Ideal P :=
  Ideal.span (Set.range fun i => Ideal.Quotient.mk L (Ideal.Quotient.mk I (g i).val))

private def coordinateReductionTailHom (J : Ideal (Poly K n)) :
    P →ₐ[K] Poly K n ⧸ (B ⊔ J) :=
  (Ideal.Quotient.factorₐ K le_sup_left).comp (coordinateReductionEquiv n I).toAlgHom

private theorem coordinateReductionTailHom_ker {r : ℕ} {d : Fin r → ℕ}
    (g : (i : Fin r) → Forms K (n + 1) (d i)) :
    RingHom.ker (coordinateReductionTailHom n I
      (degreeIdeal K n d (fun i => coordinateSectionForms n (d i) (g i)))).toRingHom =
        coordinateReducedTailIdeal n I g := by
  let J := degreeIdeal K n d (fun i => coordinateSectionForms n (d i) (g i))
  let E := coordinateReductionEquiv n I
  let ρ := E.toAlgHom.toRingHom
  have hMap : (coordinateReducedTailIdeal n I g).map ρ = J.map (Ideal.Quotient.mk B) := by
    change (Ideal.span (Set.range fun i => Ideal.Quotient.mk L
      (Ideal.Quotient.mk I (g i).val))).map ρ =
        (Ideal.span (Set.range fun i => (coordinateSectionForms n (d i) (g i)).val)).map _
    rw [Ideal.map_span, Ideal.map_span, ← Set.range_comp, ← Set.range_comp]
    congr 2
  have hComap : (J.map (Ideal.Quotient.mk B)).comap ρ = coordinateReducedTailIdeal n I g := by
    have hSurj : Function.Surjective ρ := E.surjective
    have hInj : Function.Injective ρ := E.injective
    rw [← hMap, Ideal.comap_map_of_surjective ρ hSurj,
      ← RingHom.ker_eq_comap_bot, (RingHom.injective_iff_ker_eq_bot ρ).mp hInj, sup_bot_eq]
  rw [← hComap]
  ext x
  obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (E x)
  change Ideal.Quotient.factorₐ K (J := B ⊔ J) le_sup_left (E x) = 0 ↔
    E x ∈ J.map (Ideal.Quotient.mk B)
  rw [← hy, Ideal.Quotient.factorₐ_apply_mk, Ideal.Quotient.eq_zero_iff_mem,
    Ideal.mem_quotient_iff_mem_sup, sup_comm]

private theorem coordinateReductionTailHom_apply_mk (J : Ideal (Poly K n))
    (x : Poly K (n + 1)) :
    coordinateReductionTailHom n I J
      (Ideal.Quotient.mk L (Ideal.Quotient.mk I x)) =
      Ideal.Quotient.mk _ (coordinateSection n x) := by
  change Ideal.Quotient.factorₐ K le_sup_left
    (coordinateReductionEquiv n I (Ideal.Quotient.mk L (Ideal.Quotient.mk I x))) = _
  rw [coordinateReductionEquiv_apply_mk, Ideal.Quotient.factorₐ_apply_mk]

/-- Adjoining further equations in the plane section gives the same
degreewise dimension as quotienting the lower-variable polynomial ring by
the restricted ambient ideal and the restricted equations together. -/
theorem finrank_coordinateReduction_grade_tail {r : ℕ} {d : Fin r → ℕ}
    (g : (i : Fin r) → Forms K (n + 1) (d i)) (u : ℕ) :
    Module.finrank K (quotientGrade (quotientGrade (quotientGrade (Forms K (n + 1)) I) L)
      (coordinateReducedTailIdeal n I g) u) =
      hilbertFunction K n (B ⊔ degreeIdeal K n d
        (fun i => coordinateSectionForms n (d i) (g i))) u := by
  let G := quotientGrade (quotientGrade (Forms K (n + 1)) I) L
  let J := degreeIdeal K n d (fun i => coordinateSectionForms n (d i) (g i))
  let T := coordinateReductionTailHom n I J
  let f := T.toLinearMap.comp (G u).subtype
  let Q := coordinateReducedTailIdeal n I g
  let : Q.IsTwoSided := ⟨fun b ha => mul_comm b _ ▸ Q.smul_mem _ ha⟩
  let gmap := quotientGradeMap G Q u
  have hker : f.ker = gmap.ker := by
    ext z
    rw [LinearMap.mem_ker, LinearMap.mem_ker, Subtype.ext_iff]
    change T z.val = 0 ↔ Ideal.Quotient.mk Q z.val = 0
    rw [Ideal.Quotient.eq_zero_iff_mem]
    change z.val ∈ RingHom.ker T.toRingHom ↔ z.val ∈ Q
    rw [coordinateReductionTailHom_ker]
  have hf : f.range = QuotientPiece (B ⊔ J) u := by
    ext z
    constructor
    · rintro ⟨⟨_, ⟨_, ⟨a, ha, rfl⟩, rfl⟩⟩, rfl⟩
      let p : Forms K (n + 1) u := ⟨a, ha⟩
      refine ⟨coordinateSectionForms n u p, ?_⟩
      exact (coordinateReductionTailHom_apply_mk n I J a).symm
    · rintro ⟨p, rfl⟩
      obtain ⟨a, ha⟩ := coordinateSectionForms_surjective n u p
      refine ⟨⟨Ideal.Quotient.mk L (Ideal.Quotient.mk I a.val),
        ⟨_, ⟨a.val, a.property, rfl⟩, rfl⟩⟩, ?_⟩
      change T (Ideal.Quotient.mk L (Ideal.Quotient.mk I a.val)) =
        Ideal.Quotient.mk (B ⊔ J) p.val
      rw [coordinateReductionTailHom_apply_mk]
      exact congrArg (Ideal.Quotient.mk (B ⊔ J)) (congrArg Subtype.val ha)
  let : Module.Finite K (G u) := Module.Finite.of_surjective
    (coordinateReductionGradeEquiv n I u).symm.toLinearMap
    (coordinateReductionGradeEquiv n I u).symm.surjective
  have hg : gmap.range = ⊤ := LinearMap.range_eq_top.mpr (quotientGradeMap_surjective G Q u)
  have h₁ := f.finrank_range_add_finrank_ker
  have h₂ := gmap.finrank_range_add_finrank_ker
  rw [hf, hker] at h₁
  rw [hg, finrank_top] at h₂
  change Module.finrank K (quotientGrade G Q u) = Module.finrank K (QuotientPiece (B ⊔ J) u)
  omega

end ReductionGrading

end FrobergFourMixed

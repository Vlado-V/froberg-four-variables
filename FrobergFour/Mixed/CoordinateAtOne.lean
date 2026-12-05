module

public import FrobergFour.Mixed.Statement
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Algebra.MvPolynomial.Equiv

/-! Affine dehomogenization of a polynomial-ring quotient in the chart
`X 0 ≠ 0`, by setting the first coordinate to one. -/

@[expose] public section

noncomputable section

namespace FrobergFourMixed

open MvPolynomial

variable {K : Type*} [Field K] (n : ℕ)

/-- Send the first coordinate to one and the remaining coordinates to the
corresponding affine coordinates. -/
def coordinateAtOne : Poly K (n + 1) →ₐ[K] Poly K n :=
  ((Polynomial.aeval (R := Poly K n) (1 : Poly K n)).restrictScalars K).comp
    (finSuccEquiv K n).toAlgHom

theorem coordinateAtOne_eq_eval (p : Poly K (n + 1)) :
    coordinateAtOne n p = (finSuccEquiv K n p).eval 1 := by
  change Polynomial.aeval (1 : Poly K n) (finSuccEquiv K n p) = _
  rw [Polynomial.aeval_def, Algebra.algebraMap_self, Polynomial.eval₂_id]

@[simp] theorem coordinateAtOne_X_zero : coordinateAtOne (K := K) n (X 0) = 1 := by
  rw [coordinateAtOne_eq_eval, finSuccEquiv_X_zero, Polynomial.eval_X]

@[simp] theorem coordinateAtOne_X_succ (i : Fin n) : coordinateAtOne (K := K) n (X i.succ) = X i := by
  rw [coordinateAtOne_eq_eval, finSuccEquiv_X_succ, Polynomial.eval_C]

theorem coordinateAtOne_map {L : Type*} [Field L] (φ : K →+* L)
    (n : ℕ) (p : Poly K (n+1)) :
    coordinateAtOne n (MvPolynomial.map φ p) = MvPolynomial.map φ (coordinateAtOne n p) := by
  have h : (coordinateAtOne (K := L) n).toRingHom.comp (MvPolynomial.map φ) =
      (MvPolynomial.map φ).comp (coordinateAtOne (K := K) n).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.map_C]
      rw [show coordinateAtOne (K := L) n (C (φ c)) = C (φ c) from (coordinateAtOne n).commutes _,
        show coordinateAtOne (K := K) n (C c) = C c from (coordinateAtOne n).commutes _,
        MvPolynomial.map_C]
    · intro i
      induction i using Fin.cases with
      | zero => simp
      | succ i => simp
  exact DFunLike.congr_fun h p

theorem coordinateAtOne_rename (p : Poly K n) :
    coordinateAtOne n (rename Fin.succ p) = p := by
  have h : (coordinateAtOne (K := K) n).comp (rename Fin.succ) = AlgHom.id K (Poly K n) := by
    ext i
    simp
  exact DFunLike.congr_fun h p

theorem coordinateAtOne_surjective : Function.Surjective (coordinateAtOne (K := K) n) :=
  fun p => ⟨rename Fin.succ p, coordinateAtOne_rename n p⟩

theorem coordinateAtOne_eq_zero_iff {p : Poly K (n + 1)} :
    coordinateAtOne n p = 0 ↔ X 0 - 1 ∣ p := by
  constructor
  · intro hp
    rw [coordinateAtOne_eq_eval, ← Polynomial.IsRoot.def, ← Polynomial.dvd_iff_isRoot] at hp
    obtain ⟨q, hq⟩ := hp
    refine ⟨(finSuccEquiv K n).symm q, (finSuccEquiv K n).injective ?_⟩
    rw [hq]
    simp only [map_mul, map_sub, map_one, finSuccEquiv_X_zero,
      AlgEquiv.apply_symm_apply]
  · rintro ⟨q, rfl⟩
    simp

theorem coordinateAtOne_ker :
    RingHom.ker (coordinateAtOne (K := K) n).toRingHom =
      Ideal.span ({X 0 - 1} : Set (Poly K (n + 1))) := by
  ext p
  exact (coordinateAtOne_eq_zero_iff n).trans Ideal.mem_span_singleton.symm

@[simp] theorem coordinateAtOne_monomial (e : Fin (n + 1) →₀ ℕ) (c : K) :
    coordinateAtOne n (monomial e c) = monomial e.tail c := by
  classical
  rw [monomial_eq, monomial_eq, map_mul]
  have hC : coordinateAtOne n (C c) = C c := (coordinateAtOne n).commutes c
  rw [hC]
  simp only [Finsupp.prod_pow, map_mul, map_prod, map_pow, Fin.prod_univ_succ, coordinateAtOne_X_zero,
    coordinateAtOne_X_succ, one_pow, one_mul, Finsupp.tail_apply]

theorem degree_eq_coordinate_add_tail (e : Fin (n + 1) →₀ ℕ) :
    e.degree = e 0 + e.tail.degree := by
  simp only [Finsupp.degree_eq_sum, Fin.sum_univ_succ, Finsupp.tail_apply]

/-- The map on actual ring quotients induced by coordinate evaluation. -/
def quotientCoordinateAtOne (I : Ideal (Poly K (n + 1))) :
    (Poly K (n + 1) ⧸ I) →ₐ[K] Poly K n ⧸ I.map (coordinateAtOne n).toRingHom :=
  Ideal.quotientMapₐ _ (coordinateAtOne n) Ideal.le_comap_map

@[simp] theorem quotientCoordinateAtOne_mk (I : Ideal (Poly K (n + 1))) (p : Poly K (n + 1)) :
    quotientCoordinateAtOne n I (Ideal.Quotient.mk I p) =
      Ideal.Quotient.mk _ (coordinateAtOne n p) := rfl

theorem quotientCoordinateAtOne_surjective (I : Ideal (Poly K (n + 1))) :
    Function.Surjective (quotientCoordinateAtOne n I) := by
  intro x
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨q, hq⟩ := coordinateAtOne_surjective n p
  exact ⟨Ideal.Quotient.mk I q, by rw [quotientCoordinateAtOne_mk, hq]⟩

theorem quotientCoordinateAtOne_ker (I : Ideal (Poly K (n + 1))) :
    RingHom.ker (quotientCoordinateAtOne n I).toRingHom =
      Ideal.span ({Ideal.Quotient.mk I (X 0) - 1} : Set (Poly K (n + 1) ⧸ I)) := by
  ext x
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [RingHom.mem_ker]
  change quotientCoordinateAtOne n I (Ideal.Quotient.mk I p) = 0 ↔ _
  rw [quotientCoordinateAtOne_mk, Ideal.Quotient.eq_zero_iff_mem]
  change p ∈ (I.map (coordinateAtOne n).toRingHom).comap (coordinateAtOne n).toRingHom ↔
    p ∈ (Ideal.span {Ideal.Quotient.mk I (X 0) - 1}).comap (Ideal.Quotient.mk I)
  have hspan : Ideal.span ({Ideal.Quotient.mk I (X 0) - 1} : Set (Poly K (n + 1) ⧸ I)) =
      (Ideal.span ({X 0 - 1} : Set (Poly K (n + 1)))).map (Ideal.Quotient.mk I) := by
    rw [Ideal.map_span, Set.image_singleton, map_sub, map_one]
  have hsurj : Function.Surjective (coordinateAtOne (K := K) n).toRingHom :=
    coordinateAtOne_surjective n
  rw [Ideal.comap_map_of_surjective _ hsurj,
    ← RingHom.ker_eq_comap_bot, coordinateAtOne_ker, hspan,
    Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective,
    ← RingHom.ker_eq_comap_bot, Ideal.mk_ker, sup_comm]

/-- Setting the first coordinate to one in a homogeneous quotient gives
the quotient by the dehomogenized equations. -/
def coordinateAtOneReductionEquiv (I : Ideal (Poly K (n + 1))) :
    ((Poly K (n + 1) ⧸ I) ⧸ Ideal.span {Ideal.Quotient.mk I (X 0) - 1}) ≃ₐ[K]
      Poly K n ⧸ I.map (coordinateAtOne n).toRingHom :=
  (Ideal.quotientEquivAlgOfEq K (quotientCoordinateAtOne_ker n I).symm).trans
    (Ideal.quotientKerAlgEquivOfSurjective (quotientCoordinateAtOne_surjective n I))

@[simp] theorem coordinateAtOneReductionEquiv_apply_mk
    (I : Ideal (Poly K (n + 1))) (p : Poly K (n + 1)) :
    coordinateAtOneReductionEquiv n I (Ideal.Quotient.mk _ (Ideal.Quotient.mk I p)) =
      Ideal.Quotient.mk _ (coordinateAtOne n p) := rfl

end FrobergFourMixed

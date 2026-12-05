module

public import FrobergFour.Mixed.Statement
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! The graded coordinate section by a variable and its regularity on a complete
intersection when the restricted generators are relatively prime. -/

@[expose] public section

noncomputable section

namespace FrobergFourMixed

open MvPolynomial

variable {K : Type*} [Field K] (n : ℕ)

/-- Set the first coordinate to zero and reindex the remaining variables. -/
def coordinateSection : Poly K (n + 1) →ₐ[K] Poly K n :=
  ((Polynomial.aeval (R := Poly K n) (0 : Poly K n)).restrictScalars K).comp
    (finSuccEquiv K n).toAlgHom

theorem coordinateSection_eq_coeff (p : Poly K (n + 1)) :
    coordinateSection n p = (finSuccEquiv K n p).coeff 0 :=
  (Polynomial.coeff_zero_eq_aeval_zero _).symm

@[simp] theorem coordinateSection_X_zero : coordinateSection (K := K) n (X 0) = 0 := by
  rw [coordinateSection_eq_coeff, finSuccEquiv_X_zero]
  simp

@[simp] theorem coordinateSection_X_succ (i : Fin n) :
    coordinateSection (K := K) n (X i.succ) = X i := by
  rw [coordinateSection_eq_coeff, finSuccEquiv_X_succ, Polynomial.coeff_C_zero]

theorem coordinateSection_rename (p : Poly K n) :
    coordinateSection n (rename Fin.succ p) = p := by
  have h : (coordinateSection (K := K) n).comp (rename Fin.succ) = AlgHom.id K (Poly K n) := by
    ext i
    simp
  exact DFunLike.congr_fun h p

theorem coordinateSection_surjective : Function.Surjective (coordinateSection (K := K) n) :=
  fun p => ⟨rename Fin.succ p, coordinateSection_rename n p⟩

theorem coordinateSection_eq_zero_iff {p : Poly K (n + 1)} :
    coordinateSection n p = 0 ↔ X 0 ∣ p := by
  constructor
  · intro hp
    rw [coordinateSection_eq_coeff, ← Polynomial.X_dvd_iff] at hp
    obtain ⟨q, hq⟩ := hp
    refine ⟨(finSuccEquiv K n).symm q, (finSuccEquiv K n).injective ?_⟩
    rw [hq, map_mul, finSuccEquiv_X_zero, AlgEquiv.apply_symm_apply]
  · rintro ⟨q, rfl⟩
    simp

theorem coordinateSection_ker : RingHom.ker (coordinateSection (K := K) n).toRingHom =
    Ideal.span ({X 0} : Set (Poly K (n + 1))) := by
  ext p
  exact (coordinateSection_eq_zero_iff n).trans Ideal.mem_span_singleton.symm

theorem coordinateSection_isHomogeneous {p : Poly K (n + 1)} {d : ℕ}
    (h : p.IsHomogeneous d) : (coordinateSection n p).IsHomogeneous d := by
  rw [coordinateSection_eq_coeff]
  exact h.finSuccEquiv_coeff_isHomogeneous 0 d (zero_add d)

/-- Coordinate restriction in a fixed homogeneous degree. -/
def coordinateSectionForms (d : ℕ) : Forms K (n + 1) d →ₗ[K] Forms K n d :=
  ((coordinateSection n).toLinearMap.comp (Forms K (n + 1) d).subtype).codRestrict _
    fun p => coordinateSection_isHomogeneous n p.property

@[simp] theorem coordinateSectionForms_val (d : ℕ) (p : Forms K (n + 1) d) :
    (coordinateSectionForms n d p).val = coordinateSection n p.val := rfl

theorem coordinateSectionForms_surjective (d : ℕ) :
    Function.Surjective (coordinateSectionForms (K := K) n d) := by
  intro p
  exact ⟨⟨rename Fin.succ p.val, p.property.rename_isHomogeneous⟩,
    Subtype.ext (coordinateSection_rename n p.val)⟩

/-- The coordinate section on a polynomial quotient. -/
def quotientCoordinateSection (I : Ideal (Poly K (n + 1))) :
    (Poly K (n + 1) ⧸ I) →ₐ[K] Poly K n ⧸ I.map (coordinateSection n).toRingHom :=
  Ideal.quotientMapₐ _ (coordinateSection n) Ideal.le_comap_map

@[simp] theorem quotientCoordinateSection_mk (I : Ideal (Poly K (n + 1))) (p : Poly K (n + 1)) :
    quotientCoordinateSection n I (Ideal.Quotient.mk I p) =
      Ideal.Quotient.mk _ (coordinateSection n p) := rfl

theorem quotientCoordinateSection_surjective (I : Ideal (Poly K (n + 1))) :
    Function.Surjective (quotientCoordinateSection n I) := by
  intro x
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨q, hq⟩ := coordinateSection_surjective n p
  exact ⟨Ideal.Quotient.mk I q, by rw [quotientCoordinateSection_mk, hq]⟩

theorem quotientCoordinateSection_ker (I : Ideal (Poly K (n + 1))) :
    RingHom.ker (quotientCoordinateSection n I) =
      Ideal.span ({Ideal.Quotient.mk I (X 0)} : Set (Poly K (n + 1) ⧸ I)) := by
  ext x
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [RingHom.mem_ker]
  change quotientCoordinateSection n I (Ideal.Quotient.mk I p) = 0 ↔ _
  rw [quotientCoordinateSection_mk, Ideal.Quotient.eq_zero_iff_mem]
  change p ∈ (I.map (coordinateSection n).toRingHom).comap (coordinateSection n).toRingHom ↔
    p ∈ (Ideal.span {Ideal.Quotient.mk I (X 0)}).comap (Ideal.Quotient.mk I)
  have hspan : Ideal.span ({Ideal.Quotient.mk I (X 0)} : Set (Poly K (n + 1) ⧸ I)) =
      (Ideal.span ({X 0} : Set (Poly K (n + 1)))).map (Ideal.Quotient.mk I) := by
    rw [Ideal.map_span, Set.image_singleton]
  have hsurj : Function.Surjective (coordinateSection (K := K) n).toRingHom :=
    coordinateSection_surjective n
  rw [Ideal.comap_map_of_surjective _ hsurj,
    ← RingHom.ker_eq_comap_bot, coordinateSection_ker, hspan,
    Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective,
    ← RingHom.ker_eq_comap_bot, Ideal.mk_ker, sup_comm]

theorem coordinateSection_map_span_pair (f g : Poly K (n + 1)) :
    (Ideal.span {f, g}).map (coordinateSection n).toRingHom =
      Ideal.span {coordinateSection n f, coordinateSection n g} := by
  rw [Ideal.map_span]
  simp

/-- Quotienting by the first coordinate gives the quotient by the restricted ideal. -/
def coordinateReductionEquiv (I : Ideal (Poly K (n + 1))) :
    ((Poly K (n + 1) ⧸ I) ⧸ Ideal.span {Ideal.Quotient.mk I (X 0)}) ≃ₐ[K]
      Poly K n ⧸ I.map (coordinateSection n).toRingHom :=
  (Ideal.quotientEquivAlgOfEq K (quotientCoordinateSection_ker n I).symm).trans
    (Ideal.quotientKerAlgEquivOfSurjective (quotientCoordinateSection_surjective n I))

@[simp] theorem coordinateReductionEquiv_apply_mk (I : Ideal (Poly K (n + 1)))
    (p : Poly K (n + 1)) :
    coordinateReductionEquiv n I (Ideal.Quotient.mk _ (Ideal.Quotient.mk I p)) =
      Ideal.Quotient.mk _ (coordinateSection n p) := by
  rw [coordinateReductionEquiv, AlgEquiv.trans_apply, Ideal.quotientEquivAlgOfEq_mk,
    Ideal.quotientKerAlgEquivOfSurjective_mk, quotientCoordinateSection_mk]

section Regularity

variable {R S : Type*} [CommRing R] [IsDomain R] [CommRing S] [IsDomain S] [DecompositionMonoid S]

/-- For a surjective section map with kernel generated by `L`, a coprime restricted
pair makes `L` a nonzerodivisor modulo the original pair. -/
theorem section_regular_on_pair (φ : R →+* S) (hφ : Function.Surjective φ)
    (L f g : R) (hL : L ≠ 0) (hker : ∀ x : R, φ x = 0 ↔ L ∣ x)
    (hg : φ g ≠ 0) (hfg : IsRelPrime (φ f) (φ g)) :
    Ideal.Quotient.mk (Ideal.span {f, g}) L ∈ nonZeroDivisors (R ⧸ Ideal.span {f, g}) := by
  let I : Ideal R := Ideal.span {f, g}
  let q := Ideal.Quotient.mk I
  apply mem_nonZeroDivisors_iff_left.mpr
  intro x hx
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
  change q L * q p = 0 at hx
  rw [← map_mul] at hx
  obtain ⟨a, b, h⟩ := Ideal.mem_span_pair.mp (Ideal.Quotient.eq_zero_iff_mem.mp hx)
  have hzero := (hker L).mpr dvd_rfl
  have hbar : φ a * φ f + φ b * φ g = 0 := by
    simpa [hzero] using congrArg φ h
  have hdvd : φ g ∣ φ a * φ f := ⟨-φ b, by
    rw [mul_neg, eq_neg_iff_add_eq_zero, mul_comm (φ g) (φ b)]
    exact hbar⟩
  obtain ⟨c, hc⟩ := hfg.symm.dvd_of_dvd_mul_right hdvd
  have hb : φ b + φ f * c = 0 := by
    apply (mul_eq_zero.mp (show φ g * (φ b + φ f * c) = 0 from ?_)).resolve_left hg
    rw [hc] at hbar
    linear_combination hbar
  obtain ⟨C, hC⟩ := hφ c
  obtain ⟨A, hA⟩ := (hker (a - g * C)).mp (by rw [map_sub, map_mul, hC, hc, sub_self])
  obtain ⟨B, hB⟩ := (hker (b + f * C)).mp (by rw [map_add, map_mul, hC, hb])
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  refine Ideal.mem_span_pair.mpr ⟨A, B, mul_left_cancel₀ hL ?_⟩
  calc
    L * (A * f + B * g) = (L * A) * f + (L * B) * g := by ring
    _ = a * f + b * g := by rw [← hA, ← hB]; ring
    _ = L * p := h

end Regularity

theorem coordinateSection_regular_on_pair (f g : Poly K (n + 1))
    (hg : coordinateSection n g ≠ 0)
    (hfg : IsRelPrime (coordinateSection n f) (coordinateSection n g)) :
    Ideal.Quotient.mk (Ideal.span {f, g}) (X 0) ∈ nonZeroDivisors (Poly K (n + 1) ⧸ Ideal.span {f, g}) :=
  section_regular_on_pair (coordinateSection n).toRingHom (coordinateSection_surjective n)
    (X 0) f g (X_ne_zero 0) (fun _ => coordinateSection_eq_zero_iff n) hg hfg

end FrobergFourMixed

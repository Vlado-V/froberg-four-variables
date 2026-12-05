module

public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.LinearAlgebra.Matrix.Nondegenerate
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
public import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.Localization.Ideal
public import Mathlib.RingTheory.MvPolynomial.Localization

/-! The affine incidence ring of forms with independently variable constant
coefficients. Each incidence equation solves for one coefficient variable.
Consequently the universal incidence ring is a polynomial ring and its
nonempty generic fibre is integral. This applies to the affine charts of the
generic point schemes in Lemmas 3.1 and 5.1. -/

@[expose] public section

namespace FrobergFour.Mixed.GenericIncidence

open MvPolynomial
open AddMonoidAlgebra (coeff coeff_zero)

noncomputable section

variable {R ι σ : Type*} [CommRing R]

/-- The coefficient ring after adjoining one independent constant coefficient
for each incidence equation. Here `R` contains all other coefficients. -/
abbrev Coefficients (ι : Type*) (R : Type*) [CommRing R] :=
  MvPolynomial ι R

/-- Adjoining the constant coefficients preserves the remaining terms of each
incidence equation. -/
def equation (p : ι → MvPolynomial σ R) (i : ι) :
    MvPolynomial σ (Coefficients ι R) :=
  C (X i) + MvPolynomial.map C (p i)

def universalIdeal (p : ι → MvPolynomial σ R) :
    Ideal (MvPolynomial σ (Coefficients ι R)) :=
  Ideal.span (Set.range (equation p))

/-- Substitute the negative of the spatial polynomial for each newly
adjoined constant coefficient. -/
def substituteCoefficients (p : ι → MvPolynomial σ R) :
    Coefficients ι R →+* MvPolynomial σ R :=
  eval₂Hom C (fun i => -p i)

def substitute (p : ι → MvPolynomial σ R) :
    MvPolynomial σ (Coefficients ι R) →+* MvPolynomial σ R :=
  eval₂Hom (substituteCoefficients p) X

@[simp] theorem substitute_lift (p : ι → MvPolynomial σ R) (a : MvPolynomial σ R) :
    substitute p (MvPolynomial.map C a) = a := by
  have h : (substitute p).comp (MvPolynomial.map C) = RingHom.id _ := by
    apply MvPolynomial.ringHom_ext
    · simp [substitute, substituteCoefficients]
    · simp [substitute]
  exact RingHom.congr_fun h a

@[simp] theorem substitute_equation (p : ι → MvPolynomial σ R) (i : ι) :
    substitute p (equation p i) = 0 := by
  simp [equation, show substitute p (C (X i)) = -p i by
    simp [substitute, substituteCoefficients]]

theorem universalIdeal_le_ker (p : ι → MvPolynomial σ R) :
    universalIdeal p ≤ RingHom.ker (substitute p) := by
  apply Ideal.span_le.mpr
  rintro _ ⟨i, rfl⟩
  exact substitute_equation p i

/-- The universal quotient maps to the polynomial ring without the constant
coefficients. -/
def quotientSubstitute (p : ι → MvPolynomial σ R) :
    MvPolynomial σ (Coefficients ι R) ⧸ universalIdeal p →+* MvPolynomial σ R :=
  Ideal.Quotient.lift _ (substitute p) (fun _ ha => universalIdeal_le_ker p ha)

/-- The inverse is induced by the inclusion of the remaining coefficient
ring and the spatial variables. -/
def quotientInclude (p : ι → MvPolynomial σ R) :
    MvPolynomial σ R →+* MvPolynomial σ (Coefficients ι R) ⧸ universalIdeal p :=
  (Ideal.Quotient.mk _).comp (MvPolynomial.map C)

@[simp] theorem quotientSubstitute_include (p : ι → MvPolynomial σ R)
    (a : MvPolynomial σ R) : quotientSubstitute p (quotientInclude p a) = a :=
  substitute_lift p a

private theorem quotient_constant (p : ι → MvPolynomial σ R) (i : ι) :
    Ideal.Quotient.mk (universalIdeal p) (C (X i)) = -quotientInclude p (p i) := by
  apply eq_neg_of_add_eq_zero_left
  have h : Ideal.Quotient.mk (universalIdeal p) (equation p i) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨i, rfl⟩)
  simpa [equation, quotientInclude] using h

private theorem include_substituteCoefficients (p : ι → MvPolynomial σ R) :
    (quotientInclude p).comp (substituteCoefficients p) =
      (Ideal.Quotient.mk (universalIdeal p)).comp C := by
  apply MvPolynomial.ringHom_ext
  · simp [quotientInclude, substituteCoefficients]
  · intro i
    simpa [substituteCoefficients] using (quotient_constant p i).symm

/-- Eliminating the independent constant coefficients gives an isomorphism
of the universal affine coordinate ring with the polynomial ring on the
remaining coefficients and spatial variables. -/
def universalQuotientEquiv (p : ι → MvPolynomial σ R) :
    MvPolynomial σ (Coefficients ι R) ⧸ universalIdeal p ≃+* MvPolynomial σ R :=
  RingEquiv.ofRingHom (quotientSubstitute p) (quotientInclude p)
    (RingHom.ext (quotientSubstitute_include p))
    (by
      apply Ideal.Quotient.ringHom_ext
      apply MvPolynomial.ringHom_ext
      · intro a
        change quotientInclude p (substitute p (C a)) = Ideal.Quotient.mk _ (C a)
        simpa [substitute] using RingHom.congr_fun (include_substituteCoefficients p) a
      · intro i
        change quotientInclude p (substitute p (X i)) = Ideal.Quotient.mk _ (X i)
        simp [substitute, quotientInclude])

theorem universalIdeal_isPrime [IsDomain R] (p : ι → MvPolynomial σ R) :
    (universalIdeal p).IsPrime :=
  (Ideal.Quotient.isDomain_iff_prime (universalIdeal p)).mp
    ((universalQuotientEquiv p).toMulEquiv.isDomain (MvPolynomial σ R))

section GenericFibre

variable [IsDomain R]

abbrev CoefficientField (ι : Type*) (R : Type*) [CommRing R] [IsDomain R] :=
  FractionRing (Coefficients ι R)

/-- The equations over the rational function field of all coefficients. -/
def genericIdeal (p : ι → MvPolynomial σ R) :
    Ideal (MvPolynomial σ (CoefficientField ι R)) :=
  (universalIdeal p).map
    (MvPolynomial.map (algebraMap (Coefficients ι R) (CoefficientField ι R)))

theorem genericIdeal_eq_span (p : ι → MvPolynomial σ R) :
    genericIdeal p = Ideal.span (Set.range (fun i => MvPolynomial.map
      (algebraMap (Coefficients ι R) (CoefficientField ι R)) (equation p i))) := by
  rw [genericIdeal, universalIdeal, Ideal.map_span, ← Set.range_comp]
  rfl

abbrev GenericFibre (p : ι → MvPolynomial σ R) :=
  MvPolynomial σ (CoefficientField ι R) ⧸ genericIdeal p

/-- Localizing the coefficient ring preserves primality whenever the
generic fibre is nonempty. -/
theorem genericIdeal_isPrime (p : ι → MvPolynomial σ R)
    (h : genericIdeal p ≠ ⊤) : (genericIdeal p).IsPrime := by
  let B := Coefficients ι R
  let F := CoefficientField ι R
  let S := (nonZeroDivisors B).map (C (σ := σ))
  let _ : Algebra (MvPolynomial σ B) (MvPolynomial σ F) := MvPolynomial.algebraMvPolynomial
  let _ : IsLocalization S (MvPolynomial σ F) :=
    MvPolynomial.isLocalization (nonZeroDivisors B) F
  change (universalIdeal p).map (algebraMap (MvPolynomial σ B) (MvPolynomial σ F)) ≠ ⊤ at h
  change ((universalIdeal p).map (algebraMap (MvPolynomial σ B) (MvPolynomial σ F))).IsPrime
  exact IsLocalization.isPrime_of_isPrime_disjoint S _ _ (universalIdeal_isPrime p)
    ((IsLocalization.map_algebraMap_ne_top_iff_disjoint S _ _).mp h)

theorem genericFibre_isDomain (p : ι → MvPolynomial σ R)
    (h : genericIdeal p ≠ ⊤) : IsDomain (GenericFibre p) :=
  (Ideal.Quotient.isDomain_iff_prime (genericIdeal p)).mpr (genericIdeal_isPrime p h)

/-- A nonempty finite generic fibre is the spectrum of a field. -/
theorem genericFibre_isField (p : ι → MvPolynomial σ R)
    (h : genericIdeal p ≠ ⊤)
    [Module.Finite (CoefficientField ι R) (GenericFibre p)] :
    IsField (GenericFibre p) := by
  let _ := genericFibre_isDomain p h
  exact IsField.of_isDomain_of_finite (CoefficientField ι R) (GenericFibre p)

/-- When the coefficient functions on the incidence ring are algebraically
independent, its generic fibre is nonempty. -/
theorem genericIdeal_ne_top_of_substituteCoefficients_injective
    (p : ι → MvPolynomial σ R) (hinj : Function.Injective (substituteCoefficients p)) :
    genericIdeal p ≠ ⊤ := by
  let B := Coefficients ι R
  let F := CoefficientField ι R
  let S := (nonZeroDivisors B).map (C (σ := σ))
  let _ : Algebra (MvPolynomial σ B) (MvPolynomial σ F) := MvPolynomial.algebraMvPolynomial
  let _ : IsLocalization S (MvPolynomial σ F) :=
    MvPolynomial.isLocalization (nonZeroDivisors B) F
  change (universalIdeal p).map (algebraMap (MvPolynomial σ B) (MvPolynomial σ F)) ≠ ⊤
  apply (IsLocalization.map_algebraMap_ne_top_iff_disjoint S _ _).mpr
  rw [Set.disjoint_left]
  intro x hx hI
  obtain ⟨b, hb, rfl⟩ := hx
  have h : substitute p (C b) = 0 := universalIdeal_le_ker p hI
  rw [show substitute p (C b) = substituteCoefficients p b by simp [substitute],
    ← map_zero (substituteCoefficients p)] at h
  exact nonZeroDivisors.ne_zero hb (hinj h)

/-- If a specialization maps the substituted monomials to distinct monomials,
then the substitution is injective over the entire coefficient ring. For any
putative relation, the coefficient minor indexed by its support specializes
to the identity, so its determinant is nonzero in the coefficient domain. -/
theorem substituteCoefficients_injective_of_monomial_specialization
    (p : ι → MvPolynomial σ R)
    {K : Type*} [CommRing K] [Nontrivial K] (f : R →+* K)
    (w : (ι →₀ ℕ) ↪ (σ →₀ ℕ))
    (h : ∀ e, MvPolynomial.map f (substituteCoefficients p (monomial e 1)) =
      monomial (w e) 1) :
    Function.Injective (substituteCoefficients p) := by
  classical
  suffices hzero : ∀ q, substituteCoefficients p q = 0 → q = 0 by
    intro a b hab
    exact sub_eq_zero.mp (hzero (a - b) (by rw [map_sub, hab, sub_self]))
  intro q hq
  let s := q.support
  let M : Matrix s s R := fun i j =>
    (substituteCoefficients p (monomial j.1 1)).coeff (w i.1)
  have hmap : M.map f = 1 := by
    ext i j
    change f ((substituteCoefficients p (monomial j.1 1)).coeff (w i.1)) = _
    rw [← coeff_map, h, coeff_monomial, Matrix.one_apply]
    by_cases hij : i = j
    · subst j
      simp
    · rw [ite_eq_right (fun he => hij (Subtype.ext (w.injective he).symm)), ite_eq_right hij]
  have hdet : M.det ≠ 0 := by
    intro hz
    have hm := congrArg f hz
    rw [RingHom.map_det, RingHom.mapMatrix_apply, hmap, Matrix.det_one, map_zero] at hm
    exact one_ne_zero hm
  let v : s → R := fun i => q.coeff i.1
  have hv : M.mulVec v = 0 := by
    ext i
    have hs : q = ∑ j ∈ q.support, C (q.coeff j) * monomial j 1 := by
      conv_lhs => rw [q.as_sum]
      simp only [C_mul_monomial, mul_one]
    have hm := congrArg (fun a : MvPolynomial σ R => a.coeff (w i.1))
      (show substituteCoefficients p (∑ j ∈ q.support,
        C (q.coeff j) * monomial j 1) = 0 by rw [← hs, hq])
    simp only [map_sum, map_mul, substituteCoefficients, eval₂Hom_C,
      coeff_sum, coeff_C_mul, coeff_zero] at hm
    change ∑ j : s, M i j * v j = 0
    calc
      ∑ j : s, M i j * v j =
          ∑ j : s, q.coeff j.1 * (substituteCoefficients p (monomial j.1 1)).coeff (w i.1) := by
        apply Finset.sum_congr rfl
        intro j _
        exact mul_comm _ _
      _ = ∑ j ∈ s, q.coeff j * (substituteCoefficients p (monomial j 1)).coeff (w i.1) :=
        Finset.sum_coe_sort s
          (fun j => q.coeff j * (substituteCoefficients p (monomial j 1)).coeff (w i.1))
      _ = 0 := hm
  have hv0 : v = 0 := Matrix.mulVec_injective_of_det_ne_zero hdet
    (hv.trans (Matrix.mulVec_zero M).symm)
  apply MvPolynomial.ext
  intro e
  by_cases he : e ∈ s
  · exact congrFun hv0 ⟨e, he⟩
  · exact notMem_support_iff.mp he

private noncomputable def weightedExponents [Finite ι]
    (d : ι → ℕ) (hd : ∀ i, 0 < d i) : (ι →₀ ℕ) ↪ (ι →₀ ℕ) where
  toFun e := Finsupp.equivFunOnFinite.symm (fun i => d i * e i)
  inj' := by
    intro a b hab
    ext i
    have he := congrArg (fun e : ι →₀ ℕ => e i) hab
    exact Nat.eq_of_mul_eq_mul_left (hd i) (by simpa using he)

/-- Specializing the nonconstant parts to negative powers of the coordinate
variables proves the required algebraic independence before localization. -/
theorem substituteCoefficients_injective_of_pure_power_specialization [Fintype ι]
    (p : ι → MvPolynomial ι R) {K : Type*} [CommRing K] [Nontrivial K] (f : R →+* K)
    (d : ι → ℕ) (hd : ∀ i, 0 < d i)
    (hp : ∀ i, MvPolynomial.map f (p i) = -((X i : MvPolynomial ι K) ^ d i)) :
    Function.Injective (substituteCoefficients p) := by
  classical
  refine substituteCoefficients_injective_of_monomial_specialization p f
    (weightedExponents d hd) (fun e => ?_)
  rw [substituteCoefficients, eval₂Hom_monomial, map_one, one_mul, monic_monomial_eq,
    Finsupp.prod_fintype e (fun i a => (-p i) ^ a) (fun _ => pow_zero _),
    Finsupp.prod_fintype (weightedExponents d hd e)
      (fun i a => (X i : MvPolynomial ι K) ^ a) (fun _ => pow_zero _)]
  simp only [map_prod, map_pow, map_neg, hp, neg_neg, ← pow_mul]
  exact Finset.prod_congr rfl (fun _ _ => rfl)

open scoped BigOperators in
/-- The nonconstant terms of independent generic polynomials with specified
finite supports. The constant term of each polynomial is adjoined separately
by `equation`. -/
def genericPolynomialParts (K : Type*) [CommRing K]
    (supports : ι → Finset (ι →₀ ℕ)) (i : ι) :
    MvPolynomial ι (MvPolynomial (Σ j, ↥(supports j)) K) :=
  ∑ e : supports i, monomial e.1 (X ⟨i, e⟩)

/-- Pure powers in the supports guarantee algebraic independence of the
constant coefficients after elimination. -/
theorem substituteCoefficients_injective_of_support [Fintype ι]
    (K : Type*) [CommRing K] [IsDomain K]
    (supports : ι → Finset (ι →₀ ℕ)) (d : ι → ℕ) (hd : ∀ i, 0 < d i)
    (hs : ∀ i, Finsupp.single i (d i) ∈ supports i) :
    Function.Injective (substituteCoefficients (genericPolynomialParts K supports)) := by
  classical
  let a : (Σ j, ↥(supports j)) → K :=
    fun z => if z.2.1 = Finsupp.single z.1 (d z.1) then -1 else 0
  apply substituteCoefficients_injective_of_pure_power_specialization _ (MvPolynomial.eval a) d hd
  intro i
  let e : supports i := ⟨Finsupp.single i (d i), hs i⟩
  rw [genericPolynomialParts, map_sum, Finset.sum_eq_single e]
  · simp [a, e, X_pow_eq_monomial, ← map_neg]
  · intro b _ hbe
    have hb : b.1 ≠ Finsupp.single i (d i) := fun h => hbe (Subtype.ext h)
    simp [a, hb]
  · simp

/-- Independent supported coefficients give a nonempty generic fibre. -/
theorem genericIdeal_ne_top_of_support [Fintype ι]
    (K : Type*) [CommRing K] [IsDomain K]
    (supports : ι → Finset (ι →₀ ℕ)) (d : ι → ℕ) (hd : ∀ i, 0 < d i)
    (hs : ∀ i, Finsupp.single i (d i) ∈ supports i) :
    genericIdeal (genericPolynomialParts K supports) ≠ ⊤ :=
  genericIdeal_ne_top_of_substituteCoefficients_injective _
    (substituteCoefficients_injective_of_support K supports d hd hs)

private theorem square_substitution_polynomial_relation [Finite ι]
    (p : ι → MvPolynomial ι R) (hinj : Function.Injective (substituteCoefficients p))
    (x : MvPolynomial ι R) :
    ∃ P : Polynomial (Coefficients ι R), P ≠ 0 ∧
      P.eval₂ (substituteCoefficients p) x = 0 := by
  let y : ι → MvPolynomial ι R := fun i => -p i
  have hi : AlgebraicIndependent R y := hinj
  have hb := hi.isTranscendenceBasis_of_lift_trdeg_le_of_finite (by
    simp [MvPolynomial.trdeg_of_isDomain])
  obtain ⟨P, hP, hrel⟩ := hb.isAlgebraic.isAlgebraic x
  let f := hi.aevalEquiv.symm.toRingHom
  refine ⟨P.map f, (Polynomial.map_ne_zero_iff hi.aevalEquiv.symm.injective).mpr hP, ?_⟩
  rw [Polynomial.eval₂_map]
  have he : (substituteCoefficients p).comp f =
      algebraMap (Algebra.adjoin R (Set.range y)) (MvPolynomial ι R) := by
    apply RingHom.ext
    intro a
    change MvPolynomial.aeval y (hi.aevalEquiv.symm a) = _
    rw [← hi.algebraMap_aevalEquiv, AlgEquiv.apply_symm_apply]
  rw [he]
  exact hrel

private theorem universalIdeal_le_comap_generic (p : ι → MvPolynomial σ R) :
    universalIdeal p ≤
      (genericIdeal p).comap
        (MvPolynomial.map (algebraMap (Coefficients ι R) (CoefficientField ι R))) :=
  Ideal.le_comap_map

private noncomputable def universalToGeneric (p : ι → MvPolynomial σ R) :
    MvPolynomial σ (Coefficients ι R) ⧸ universalIdeal p →+* GenericFibre p :=
  Ideal.quotientMap (genericIdeal p)
    (MvPolynomial.map (algebraMap (Coefficients ι R) (CoefficientField ι R)))
    (universalIdeal_le_comap_generic p)

private theorem universalToGeneric_mk (p : ι → MvPolynomial σ R)
    (q : MvPolynomial σ (Coefficients ι R)) :
    universalToGeneric p (Ideal.Quotient.mk (universalIdeal p) q) =
      Ideal.Quotient.mk (genericIdeal p)
        (MvPolynomial.map (algebraMap (Coefficients ι R) (CoefficientField ι R)) q) :=
  Ideal.quotientMap_mk

private noncomputable def spatialToGeneric (p : ι → MvPolynomial σ R) :
    MvPolynomial σ R →+* GenericFibre p :=
  (universalToGeneric p).comp (quotientInclude p)

private theorem spatialToGeneric_comp (p : ι → MvPolynomial σ R) :
    (spatialToGeneric p).comp (substituteCoefficients p) =
      (algebraMap (CoefficientField ι R) (GenericFibre p)).comp
        (algebraMap (Coefficients ι R) (CoefficientField ι R)) := by
  rw [spatialToGeneric,
    RingHom.comp_assoc, include_substituteCoefficients p]
  apply RingHom.ext
  intro b
  change universalToGeneric p (Ideal.Quotient.mk (universalIdeal p) (C b)) = _
  rw [universalToGeneric_mk, MvPolynomial.map_C]
  rfl

set_option maxHeartbeats 500000 in
/-- The nonempty generic fibre of a square system is finite. Indeed the
injective substitution identifies the coefficient variables with as many
algebraically independent elements as there are spatial variables. -/
theorem genericFibre_finite_of_substituteCoefficients_injective [Finite ι]
    (p : ι → MvPolynomial ι R) (hinj : Function.Injective (substituteCoefficients p)) :
    Module.Finite (CoefficientField ι R) (GenericFibre p) := by
  let B := Coefficients ι R
  let F := CoefficientField ι R
  let Q := GenericFibre p
  let f := algebraMap B F
  let g := spatialToGeneric p
  have hg (x : MvPolynomial ι R) : IsAlgebraic F (g x) := by
    obtain ⟨P, hP, hx⟩ := square_substitution_polynomial_relation p hinj x
    refine ⟨P.map f, Polynomial.map_ne_zero_iff (IsFractionRing.injective B F) |>.mpr hP, ?_⟩
    rw [Polynomial.aeval_def, Polynomial.eval₂_map, ← spatialToGeneric_comp p,
      ← Polynomial.hom_eval₂, hx, map_zero]
  let mk : MvPolynomial ι F →ₐ[F] Q := Ideal.Quotient.mkₐ F (genericIdeal p)
  let ys : ι → Q := fun i => mk (X i)
  have hX (i : ι) : IsAlgebraic F (ys i) := by
    have he : g (X i) = ys i := by
      change universalToGeneric p
        (Ideal.Quotient.mk (universalIdeal p) (MvPolynomial.map C (X i))) = _
      rw [MvPolynomial.map_X, universalToGeneric_mk, MvPolynomial.map_X]
      rfl
    rw [← he]
    exact hg (X i)
  have hsurj : Function.Surjective mk := Ideal.Quotient.mk_surjective
  have htop : Algebra.adjoin F (Set.range ys) = ⊤ := by
    change Algebra.adjoin F (Set.range (mk ∘ X)) = ⊤
    rw [Set.range_comp, Algebra.adjoin_image, MvPolynomial.adjoin_range_X, Algebra.map_top]
    exact (AlgHom.range_eq_top mk).mpr hsurj
  have halg : (Algebra.adjoin F (Set.range ys)).IsAlgebraic := by
    apply (Algebra.isAlgebraic_adjoin_iff (R := F) (S := Q)).mpr
    rintro x ⟨i, rfl⟩
    exact hX i
  let _ : Algebra.IsAlgebraic F Q := ⟨fun x => halg x (by rw [htop]; exact Algebra.mem_top)⟩
  let _ : Algebra.FiniteType F Q :=
    Algebra.FiniteType.of_surjective mk hsurj
  exact Algebra.IsIntegral.finite (R := F) (A := Q)

/-- The rational generic affine coordinate algebra of a square system with
independent coefficients is a finite field extension when each support
contains the corresponding pure power. -/
theorem genericFibre_isField_of_support [Fintype ι]
    (K : Type*) [CommRing K] [IsDomain K]
    (supports : ι → Finset (ι →₀ ℕ)) (d : ι → ℕ) (hd : ∀ i, 0 < d i)
    (hs : ∀ i, Finsupp.single i (d i) ∈ supports i) :
    IsField (GenericFibre (genericPolynomialParts K supports)) := by
  let p := genericPolynomialParts K supports
  have hinj := substituteCoefficients_injective_of_support K supports d hd hs
  have h := genericIdeal_ne_top_of_substituteCoefficients_injective p hinj
  let _ := genericFibre_finite_of_substituteCoefficients_injective p hinj
  exact genericFibre_isField p h

end GenericFibre

end

end FrobergFour.Mixed.GenericIncidence

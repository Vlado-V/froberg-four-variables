module

public import FrobergFour.Mixed.GenericCurvePresentation
public import Mathlib.RingTheory.Ideal.UFD
public import Mathlib.RingTheory.Ideal.Quotient.Noetherian
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.Localization.Ideal
public import Mathlib.RingTheory.MvPolynomial.Localization
public import Mathlib.RingTheory.Polynomial.Quotient
public import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-! Factoriality of a generic curve via a distinguished coefficient and Nagata's criterion. -/

@[expose] public section

noncomputable section

open Polynomial

namespace FrobergFour.Mixed

variable {R : Type*} [CommRing R]

/-- The defining relation is linear in one independent coefficient. -/
def curveRelation (x f : R) (n : ℕ) : R[X] :=
  C (x ^ n) * X + C f

/-- The quotient before inverting the chosen coordinate. -/
abbrev curveCoefficientQuotient (x f : R) (n : ℕ) :=
  R[X] ⧸ Ideal.span {curveRelation x f n}

/-- Inverting the chosen coordinate allows elimination of its coefficient. -/
def curveCoefficientAwayEquiv (x f : R) (n : ℕ) :
    Localization.Away
      (Ideal.Quotient.mk (Ideal.span {curveRelation x f n}) (C x)) ≃+*
      Localization.Away x := by
  let I := Ideal.span ({curveRelation x f n} : Set R[X])
  let Q := R[X] ⧸ I
  let q : R[X] →+* Q := Ideal.Quotient.mk I
  let y : Q := q (C x)
  let A := Localization.Away y
  let B := Localization.Away x
  let i : Q →+* A := algebraMap Q A
  let j : R →+* B := algebraMap R B
  let g : R →+* A := (i.comp q).comp C
  have hg : IsUnit (g x) := IsLocalization.Away.algebraMap_isUnit (S := A) y
  let v : B := -(j f * IsLocalization.Away.invSelf (S := B) x ^ n)
  have hv : j x ^ n * v + j f = 0 := by
    change j x ^ n * -(j f * IsLocalization.Away.invSelf (S := B) x ^ n) + j f = 0
    rw [mul_neg, mul_left_comm, ← mul_pow, IsLocalization.Away.mul_invSelf, one_pow, mul_one,
      neg_add_cancel]
  let h₀ : Q →+* B := Ideal.Quotient.lift I (eval₂RingHom j v) (by
    change I ≤ RingHom.ker (eval₂RingHom j v)
    apply Ideal.span_le.mpr
    intro p hp
    rcases Set.mem_singleton_iff.mp hp with rfl
    change (eval₂RingHom j v) (curveRelation x f n) = 0
    simpa [curveRelation, eval₂_pow] using hv)
  have h₀C (r : R) : h₀ (q (C r)) = j r := by
    change eval₂RingHom j v (C r) = j r
    simp
  have h₀X : h₀ (q X) = v := by
    change eval₂RingHom j v X = v
    simp
  have hh : IsUnit (h₀ y) := by
    rw [show h₀ y = j x from h₀C x]
    exact IsLocalization.Away.algebraMap_isUnit (S := B) x
  let h : A →+* B := IsLocalization.Away.lift y hh
  let k : B →+* A := IsLocalization.Away.lift x hg
  have hi (z : Q) : h (i z) = h₀ z := IsLocalization.Away.lift_eq y hh z
  have hk (r : R) : k (j r) = g r := IsLocalization.Away.lift_eq x hg r
  refine RingEquiv.ofRingHom h k ?_ ?_
  · apply IsLocalization.ringHom_ext (Submonoid.powers x)
    ext r
    change h (k (j r)) = j r
    rw [hk]
    exact (hi (q (C r))).trans (h₀C r)
  · apply IsLocalization.ringHom_ext (Submonoid.powers y)
    apply Ideal.Quotient.ringHom_ext
    apply Polynomial.ringHom_ext
    · intro r
      change k (h (i (q (C r)))) = g r
      rw [hi, h₀C, hk]
    · change k (h (i (q X))) = i (q X)
      rw [hi, h₀X]
      have leftRoot : g x ^ n * k v + g f = 0 := by
        simpa only [map_add, map_mul, map_pow, hk, map_zero] using congrArg k hv
      have rightRoot : g x ^ n * i (q X) + g f = 0 := by
        have hrel : q (curveRelation x f n) = 0 :=
          Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
        change i (q (C x)) ^ n * i (q X) + i (q (C f)) = 0
        simpa only [curveRelation, map_add, map_mul, map_pow, map_zero] using congrArg i hrel
      exact (hg.pow n).mul_right_inj.mp (add_right_cancel (leftRoot.trans rightRoot.symm))

variable [IsDomain R] [UniqueFactorizationMonoid R] [IsNoetherianRing R]

omit [UniqueFactorizationMonoid R] [IsNoetherianRing R] in
/-- If setting the chosen coordinate to zero gives a prime section, the
coordinate is itself prime on the universal hypersurface. -/
theorem prime_coordinate_curveCoefficientQuotient {x f : R} (hx : Prime x)
    (n : ℕ) (hn : 0 < n)
    (hf : Prime (Ideal.Quotient.mk (Ideal.span {x}) f)) :
    Prime (Ideal.Quotient.mk (Ideal.span {curveRelation x f n}) (C x)) := by
  let I := Ideal.span ({curveRelation x f n} : Set R[X])
  let q := Ideal.Quotient.mk I
  let J := Ideal.span ({x} : Set R)
  let e := (Ideal.polynomialQuotientEquivQuotientPolynomial J).symm
  let T := J.map (C : R →+* R[X])
  have hxbar : q (C x) ≠ 0 := by
    intro h
    have hd : curveRelation x f n ∣ C x :=
      Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp h)
    have hdeg := Polynomial.natDegree_le_of_dvd hd (Polynomial.C_ne_zero.mpr hx.ne_zero)
    rw [curveRelation, Polynomial.natDegree_add_C, Polynomial.natDegree_C_mul_X _
      (pow_ne_zero _ hx.ne_zero), Polynomial.natDegree_C] at hdeg
    omega
  have hmap : Ideal.span ({C (Ideal.Quotient.mk J f)} : Set (R ⧸ J)[X]) =
      (I.map (Ideal.Quotient.mk T)).map (e : _ →+* _) := by
    have hxJ : Ideal.Quotient.mk J x = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
    simp only [I, Ideal.map_span, Set.image_singleton]
    congr 2
    change C (Ideal.Quotient.mk J f) = e (Ideal.Quotient.mk T (curveRelation x f n))
    rw [show e (Ideal.Quotient.mk T (curveRelation x f n)) =
      (curveRelation x f n).map (Ideal.Quotient.mk J) from
      Ideal.polynomialQuotientEquivQuotientPolynomial_symm_mk J _]
    rw [curveRelation, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C,
      map_pow, hxJ, zero_pow (Nat.ne_of_gt hn), Polynomial.C_0, zero_mul, zero_add,
      Polynomial.map_C]
  have hC : Prime (C (Ideal.Quotient.mk J f) : (R ⧸ J)[X]) :=
    Polynomial.prime_C_iff.mpr hf
  let hDom : IsDomain ((R ⧸ J)[X] ⧸ Ideal.span {C (Ideal.Quotient.mk J f)}) :=
    (Ideal.Quotient.isDomain_iff_prime _).mpr ((Ideal.span_singleton_prime hC.ne_zero).mpr hC)
  let E := (DoubleQuot.quotQuotEquivComm I T).trans
    (Ideal.quotientEquiv _ _ e hmap)
  have hSpan : T.map q = Ideal.span {q (C x)} := by
    simp [T, J, Ideal.map_span]
  rw [← Ideal.span_singleton_prime hxbar, ← Ideal.Quotient.isDomain_iff_prime, ← hSpan]
  exact E.toMulEquiv.isDomain _

/-- The universal coefficient quotient is a UFD by Nagata's criterion. -/
theorem curveCoefficientQuotient_factorial {x f : R} (hx : Prime x)
    (n : ℕ) (hn : 0 < n)
    (hf : Prime (Ideal.Quotient.mk (Ideal.span {x}) f)) :
    UniqueFactorizationMonoid (curveCoefficientQuotient x f n) := by
  have hx_f : ¬ x ∣ f := fun h ↦ hf.ne_zero
    (Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr h))
  have hrel : Prime (curveRelation x f n) := prime_C_pow_mul_X_add_C hx hx_f n
  let hDom : IsDomain (curveCoefficientQuotient x f n) :=
    (Ideal.Quotient.isDomain_iff_prime _).mpr ((Ideal.span_singleton_prime hrel.ne_zero).mpr hrel)
  exact (UniqueFactorizationMonoid.iff_localizationAway_of_prime
    (prime_coordinate_curveCoefficientQuotient hx n hn hf)).mpr
      ((curveCoefficientAwayEquiv x f n).toMulEquiv.uniqueFactorizationMonoid_iff.mpr inferInstance)

section PolynomialCoordinate

/-- The coefficient-linear quotient, with its distinguished variable a polynomial coordinate. -/
abbrev planeCurveRing (f : R[X]) (n : ℕ) : Type _ :=
  curveCoefficientQuotient (X : R[X]) f n

omit [IsDomain R] [UniqueFactorizationMonoid R] [IsNoetherianRing R] in
private theorem prime_residue_of_eval_zero {f : R[X]} (hf : Prime (f.eval 0)) :
    Prime (Ideal.Quotient.mk (Ideal.span {(X : R[X])}) f) := by
  let e : (R[X] ⧸ Ideal.span {(X : R[X])}) ≃+* R :=
    (Ideal.quotEquivOfEq (show Ideal.span {(X : R[X])} = Ideal.span {X - C (0 : R)} by simp)).trans
      (Polynomial.quotientSpanXSubCAlgEquiv (0 : R)).toRingEquiv
  apply (MulEquiv.prime_iff e).mp
  rw [show e (Ideal.Quotient.mk _ f) = f.eval 0 by
    dsimp only [e]
    rw [RingEquiv.trans_apply, Ideal.quotEquivOfEq_mk]
    exact Polynomial.quotientSpanXSubCAlgEquiv_mk _ _]
  exact hf

omit [IsNoetherianRing R] in
/-- The plane coordinate ring is a domain when the binary section is prime. -/
theorem isDomain_planeCurveRing {f : R[X]} (n : ℕ) (hf : Prime (f.eval 0)) :
    IsDomain (planeCurveRing f n) := by
  have hw : ¬ (X : R[X]) ∣ f := by
    intro h
    obtain ⟨p, rfl⟩ := h
    apply hf.ne_zero
    simp
  have hrel : Prime (curveRelation (X : R[X]) f n) :=
    prime_C_pow_mul_X_add_C Polynomial.prime_X hw n
  exact (Ideal.Quotient.isDomain_iff_prime _).mpr ((Ideal.span_singleton_prime hrel.ne_zero).mpr hrel)

/-- The localization formula and the prime binary section imply factoriality of the curve. -/
theorem planeCurveRing_factorial {f : R[X]} (n : ℕ) (hn : 0 < n)
    (hf : Prime (f.eval 0)) : UniqueFactorizationMonoid (planeCurveRing f n) :=
  curveCoefficientQuotient_factorial Polynomial.prime_X n hn (prime_residue_of_eval_zero hf)

/-- Factoriality persists after inverting coefficient polynomials.
Additional independent parameters can be placed in the coefficient ring before localization. -/
theorem planeCurveRing_localization_factorial {f : R[X]} (n : ℕ) (hn : 0 < n)
    (hf : Prime (f.eval 0)) (M : Submonoid (planeCurveRing f n)) :
    UniqueFactorizationMonoid (Localization M) := by
  have : UniqueFactorizationMonoid (planeCurveRing f n) := planeCurveRing_factorial n hn hf
  infer_instance

end PolynomialCoordinate

section TernaryCurve

set_option maxSynthPendingDepth 8 in
/-- The universal ring of the generic plane curve is factorial. -/
theorem genericTernaryRing_factorial (K : Type*) [Field K] {σ : Type*} [Finite σ]
    (a : ℕ) (ha : 0 < a) (c : TernaryRemainderIndex a → σ) :
    UniqueFactorizationMonoid (planeCurveRing (genericTernaryRemainder K a c) a) :=
  planeCurveRing_factorial a ha (prime_generic_ternary_remainder_eval_zero K a ha c)

set_option maxSynthPendingDepth 8 in
/-- The affine cone of the generic plane hypersurface has a domain as its coordinate ring. -/
theorem isDomain_genericTernaryRing (K : Type*) [Field K] {σ : Type*}
    (a : ℕ) (ha : 0 < a) (c : TernaryRemainderIndex a → σ) :
    IsDomain (planeCurveRing (genericTernaryRemainder K a c) a) :=
  isDomain_planeCurveRing a (prime_generic_ternary_remainder_eval_zero K a ha c)

end TernaryCurve

section CoefficientField

variable {A σ : Type*} [CommRing A] [IsDomain A]

-- The algebra of polynomials over a localization has the coefficientwise map.
attribute [local instance] MvPolynomial.algebraMvPolynomial

/-- Passing from coefficient polynomials to the rational coefficient field
preserves factoriality of the coordinate ring and preserves integrality when
the hypersurface contains the origin. -/
theorem hypersurface_fractionField (f : MvPolynomial σ A)
    (hf : MvPolynomial.eval (fun _ => 0) f = 0)
    (hD : IsDomain (MvPolynomial σ A ⧸ Ideal.span {f}))
    (hU : UniqueFactorizationMonoid (MvPolynomial σ A ⧸ Ideal.span {f})) :
    IsDomain (MvPolynomial σ (FractionRing A) ⧸
      Ideal.span {MvPolynomial.map (algebraMap A (FractionRing A)) f}) ∧
    UniqueFactorizationMonoid (MvPolynomial σ (FractionRing A) ⧸
      Ideal.span {MvPolynomial.map (algebraMap A (FractionRing A)) f}) := by
  let P := MvPolynomial σ A
  let S := MvPolynomial σ (FractionRing A)
  let I := Ideal.span ({f} : Set P)
  let J := I.map (algebraMap P S)
  let M := (nonZeroDivisors A).map (MvPolynomial.C (σ := σ))
  have hJ : J = Ideal.span {MvPolynomial.map (algebraMap A (FractionRing A)) f} := by
    simp only [J, I, P, S, Ideal.map_span, Set.image_singleton, MvPolynomial.algebraMap_def]
  let e := Ideal.quotEquivOfEq hJ
  have hP : IsLocalization M S := MvPolynomial.isLocalization _ _
  let N := Algebra.algebraMapSubmonoid (P ⧸ I) M
  have hQ : IsLocalization N (S ⧸ J) := inferInstanceAs
    (IsLocalization (Algebra.algebraMapSubmonoid (P ⧸ I) M)
      (S ⧸ I.map (algebraMap P S)))
  let q : P ⧸ I →+* A := Ideal.Quotient.lift I (MvPolynomial.eval fun _ => 0) (by
    change I ≤ RingHom.ker (MvPolynomial.eval fun _ => 0)
    exact Ideal.span_le.mpr (by simpa using hf))
  have hinj : Function.Injective ((Ideal.Quotient.mk I).comp (MvPolynomial.C (σ := σ))) :=
    Function.LeftInverse.injective (g := q) (by
      intro a
      change MvPolynomial.eval (fun _ : σ => (0 : A)) (MvPolynomial.C a) = a
      simp)
  have hN : N ≤ nonZeroDivisors (P ⧸ I) := by
    change M.map (Ideal.Quotient.mk I) ≤ nonZeroDivisors (P ⧸ I)
    rintro _ ⟨_, ⟨a, ha, rfl⟩, rfl⟩
    exact mem_nonZeroDivisors_of_ne_zero ((map_ne_zero_iff _ hinj).mpr
      (nonZeroDivisors.ne_zero ha))
  have hD' : IsDomain (S ⧸ J) := IsLocalization.isDomain_of_le_nonZeroDivisors (S ⧸ J) hN
  have hU' : UniqueFactorizationMonoid (S ⧸ J) :=
    UniqueFactorizationMonoid.of_isLocalization N (S ⧸ J)
  exact ⟨e.symm.toMulEquiv.isDomain (S ⧸ J), e.toMulEquiv.uniqueFactorizationMonoid hU'⟩

end CoefficientField

set_option maxSynthPendingDepth 8 in
/-- The plane curve with independent coefficients has a factorial homogeneous
coordinate ring over the rational function field of its coefficients. The
index type can also include additional independent coefficient parameters. -/
theorem genericCurve_fractionField (K : Type*) [Field K] {σ : Type*} [Finite σ]
    (a : ℕ) (ha : 0 < a) (c : TernaryRemainderIndex a → σ) :
    let A := MvPolynomial (Option (Option σ)) K
    let f := MvPolynomial.map (algebraMap A (FractionRing A)) (genericCurvePolynomial K a c)
    let Q := MvPolynomial (Fin 3) (FractionRing A) ⧸ Ideal.span {f}
    IsDomain Q ∧ UniqueFactorizationMonoid Q := by
  let e := curveQuotientPresentationEquiv K a c
  let hD : IsDomain (planeCurveRing (genericTernaryRemainder K a c) a) :=
    isDomain_genericTernaryRing K a ha c
  have hU := genericTernaryRing_factorial K a ha c
  apply hypersurface_fractionField _
    (genericCurvePolynomial_eval_zero K a ha c)
  · exact @MulEquiv.isDomain _ _ _ _ hD e.toMulEquiv
  · exact e.symm.toMulEquiv.uniqueFactorizationMonoid hU

end FrobergFour.Mixed

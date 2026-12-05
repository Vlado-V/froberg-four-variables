module

public import FrobergFour.Mixed.MonomialCI
public import Mathlib.Data.Fintype.Card
public import Mathlib.LinearAlgebra.Isomorphisms
public import Mathlib.LinearAlgebra.PerfectPairing.Basic
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-! Complementary monomials and the socle pairing for a mixed-degree
coordinate-power complete intersection. -/

@[expose] public section

noncomputable section

namespace FrobergFourMixed.MonomialCI

open MvPolynomial Module
open scoped BigOperators

variable {n : ℕ} (K : Type*) [Field K]

/-- The exponents of the surviving degree-`t` monomials. -/
abbrev Standard (d : Fin n → ℕ) (t : ℕ) :=
  {a : {a : Fin n →₀ ℕ // a.degree = t} // ∀ i, a.val i < d i}

instance standardFintype (d : Fin n → ℕ) (t : ℕ) : Fintype (Standard d t) := by
  classical
  letI : Fintype {a : Fin n →₀ ℕ // a.degree = t} :=
    Fintype.ofEquiv (Sym (Fin n) t) (Sym.equivNatSum (Fin n) t)
  unfold Standard
  infer_instance

private theorem standardExponent_injective (d : Fin n → ℕ) (t : ℕ) :
    Function.Injective (fun a : Standard d t => a.val.val) :=
  fun _ _ h => Subtype.ext (Subtype.ext h)

def standardCoefficients (d : Fin n → ℕ) (t : ℕ) : Forms K n t →ₗ[K] (Standard d t → K) where
  toFun p a := p.val.coeff a.val.val
  map_add' p q := by ext a; simp
  map_smul' c p := by ext a; simp

theorem standardCoefficients_surjective (d : Fin n → ℕ) (t : ℕ) :
    Function.Surjective (standardCoefficients K d t) := by
  classical
  intro c
  let p : Forms K n t :=
    ⟨∑ a : Standard d t, monomial a.val.val (c a),
      MvPolynomial.IsHomogeneous.sum _ _ t (fun a _ => isHomogeneous_monomial _ a.val.property)⟩
  refine ⟨p, ?_⟩
  ext a
  change (∑ b : Standard d t, monomial b.val.val (c b)).coeff a.val.val = c a
  simp [coeff_monomial, (standardExponent_injective d t).eq_iff]

theorem ker_standardCoefficients (d : Fin n → ℕ) (t : ℕ) :
    LinearMap.ker (standardCoefficients K d t) =
      LinearMap.ker (formToRingQuotient K n (ideal K d) t) := by
  classical
  ext p
  rw [LinearMap.mem_ker, LinearMap.mem_ker]
  change standardCoefficients K d t p = 0 ↔ Ideal.Quotient.mk (ideal K d) p.val = 0
  rw [Ideal.Quotient.eq_zero_iff_mem, mem_ideal]
  constructor
  · intro h a ha
    by_contra! hbad
    have hdegree : a.degree = t := by
      simpa only [Finsupp.degree_apply] using (p.property.degree_eq_sum_deg_support ha).symm
    let b : Standard d t := ⟨⟨a, hdegree⟩, hbad⟩
    have hz := congrFun h b
    change p.val.coeff a = 0 at hz
    exact (mem_support_iff.mp ha) hz
  · intro h
    ext a
    change p.val.coeff a.val.val = 0
    by_contra hn
    obtain ⟨i, hi⟩ := h a.val.val (mem_support_iff.mpr hn)
    exact (not_lt_of_ge hi) (a.property i)

/-- Surviving coefficients are full coordinates on the actual quotient piece. -/
def standardCoefficientEquiv (d : Fin n → ℕ) (t : ℕ) :
    DegreePiece K d t ≃ₗ[K] (Standard d t → K) :=
  (formToRingQuotient K n (ideal K d) t).quotKerEquivRange.symm.trans
    ((Submodule.quotEquivOfEq _ _ (ker_standardCoefficients K d t).symm).trans
      ((standardCoefficients K d t).quotKerEquivOfSurjective
        (standardCoefficients_surjective K d t)))

@[simp]
theorem standardCoefficientEquiv_degreePieceMap (d : Fin n → ℕ) (t : ℕ) (p : Forms K n t) :
    standardCoefficientEquiv K d t (degreePieceMap K d t p) = standardCoefficients K d t p := by
  change standardCoefficientEquiv K d t
    ((formToRingQuotient K n (ideal K d) t).quotKerEquivRange (Submodule.Quotient.mk p)) = _
  simp only [standardCoefficientEquiv, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]
  rfl

def standardMonomialForm {d : Fin n → ℕ} {t : ℕ} (a : Standard d t) : Forms K n t :=
  ⟨monomial a.val.val 1, isHomogeneous_monomial _ a.val.property⟩

/-- The standard monomial basis of the actual quotient degree. -/
def standardMonomialBasis (d : Fin n → ℕ) (t : ℕ) : Module.Basis (Standard d t) K (DegreePiece K d t) :=
  Module.Basis.ofEquivFun (standardCoefficientEquiv K d t)

@[simp]
theorem standardMonomialBasis_apply {d : Fin n → ℕ} {t : ℕ} (a : Standard d t) :
    standardMonomialBasis K d t a = degreePieceMap K d t (standardMonomialForm K a) := by
  classical
  apply (standardCoefficientEquiv K d t).injective
  rw [standardMonomialBasis, Module.Basis.coe_ofEquivFun]
  simp only [LinearEquiv.apply_symm_apply, standardCoefficientEquiv_degreePieceMap]
  funext b
  simp [standardCoefficients, standardMonomialForm, Pi.single_apply,
    (standardExponent_injective d t).eq_iff, eq_comm]

theorem finrank_degreePiece (d : Fin n → ℕ) (t : ℕ) :
    finrank K (DegreePiece K d t) = Fintype.card (Standard d t) :=
  Module.finrank_eq_card_basis (standardMonomialBasis K d t)

/-- The socle monomial has exponent `d i - 1` in each coordinate. -/
def topExponent (d : Fin n → ℕ) : Fin n →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun i => d i - 1)

@[simp] theorem topExponent_apply (d : Fin n → ℕ) (i : Fin n) : topExponent d i = d i - 1 := by
  simp [topExponent]

def complementExponent (d : Fin n → ℕ) (a : Fin n →₀ ℕ) : Fin n →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun i => d i - 1 - a i)

@[simp] theorem complementExponent_apply (d : Fin n → ℕ) (a : Fin n →₀ ℕ) (i : Fin n) :
    complementExponent d a i = d i - 1 - a i := by
  simp [complementExponent]

theorem complementExponent_bound {d : Fin n → ℕ} {a : Fin n →₀ ℕ}
    (ha : ∀ i, a i < d i) (i : Fin n) : complementExponent d a i < d i := by
  have hi := ha i
  rw [complementExponent_apply]
  omega

private theorem exponent_add_complement {d : Fin n → ℕ} {a : Fin n →₀ ℕ}
    (ha : ∀ i, a i < d i) : a + complementExponent d a = topExponent d := by
  ext i
  simp only [Finsupp.add_apply, complementExponent_apply, topExponent_apply]
  have hi := ha i
  omega

private theorem complementExponent_degree_add {d : Fin n → ℕ} {a : Fin n →₀ ℕ}
    (ha : ∀ i, a i < d i) : (complementExponent d a).degree + a.degree = topDegree d := by
  rw [Nat.add_comm, ← map_add, exponent_add_complement ha]
  simp [topExponent, topDegree, Finsupp.degree_eq_sum]

theorem complementExponent_involutive {d : Fin n → ℕ} {a : Fin n →₀ ℕ}
    (ha : ∀ i, a i < d i) : complementExponent d (complementExponent d a) = a := by
  ext i
  simp only [complementExponent_apply]
  have hi := ha i
  omega

theorem standard_degree_le_top {d : Fin n → ℕ} {t : ℕ} (a : Standard d t) : t ≤ topDegree d := by
  have h := complementExponent_degree_add a.property
  rw [a.val.property] at h
  omega

theorem degreePiece_zero_of_top_lt (d : Fin n → ℕ) (t : ℕ) (ht : topDegree d < t)
    (x : DegreePiece K d t) : x = 0 := by
  apply (standardCoefficientEquiv K d t).injective
  funext a
  have h := standard_degree_le_top a
  omega

/-- Complementing inside the exponent box exchanges complementary degrees. -/
def complementStandardEquiv (d : Fin n → ℕ) (t : ℕ) (ht : t ≤ topDegree d) :
    Standard d t ≃ Standard d (topDegree d - t) where
  toFun a := ⟨⟨complementExponent d a.val.val, by
    have h := complementExponent_degree_add a.property
    rw [a.val.property] at h
    omega⟩, complementExponent_bound a.property⟩
  invFun a := ⟨⟨complementExponent d a.val.val, by
    have h := complementExponent_degree_add a.property
    rw [a.val.property] at h
    omega⟩, complementExponent_bound a.property⟩
  left_inv a := Subtype.ext (Subtype.ext (complementExponent_involutive a.property))
  right_inv a := Subtype.ext (Subtype.ext (complementExponent_involutive a.property))

/-- Symmetry of the dimensions in complementary degrees. -/
theorem finrank_degreePiece_complement (d : Fin n → ℕ) (t : ℕ) (ht : t ≤ topDegree d) :
    finrank K (DegreePiece K d t) = finrank K (DegreePiece K d (topDegree d - t)) := by
  rw [finrank_degreePiece, finrank_degreePiece]
  exact Fintype.card_congr (complementStandardEquiv d t ht)

/-- The coefficient of the socle monomial is well defined on the quotient. -/
def topCoefficient (d : Fin n → ℕ) (hd : ∀ i, 0 < d i) : Quotient K d →ₗ[K] K :=
  ((ideal K d).restrictScalars K).liftQ (lcoeff K (topExponent d)) (by
    intro p hp
    rw [LinearMap.mem_ker]
    change p.coeff (topExponent d) = 0
    by_contra h
    obtain ⟨i, hi⟩ := ((mem_ideal K).mp hp) _ (mem_support_iff.mpr h)
    rw [topExponent_apply] at hi
    have hd' := hd i
    omega)

@[simp]
theorem topCoefficient_mk (d : Fin n → ℕ) (hd : ∀ i, 0 < d i) (p : Poly K n) :
    topCoefficient K d hd (Ideal.Quotient.mk (ideal K d) p) = p.coeff (topExponent d) := rfl

/-- Multiplication followed by the socle coefficient in complementary degrees. -/
def topCoefficientPairing (d : Fin n → ℕ) (hd : ∀ i, 0 < d i) (t : ℕ) :
    DegreePiece K d t →ₗ[K] DegreePiece K d (topDegree d - t) →ₗ[K] K where
  toFun x := (topCoefficient K d hd).comp
    ((LinearMap.mulLeft K x.val).comp (DegreePiece K d (topDegree d - t)).subtype)
  map_add' x y := by
    ext z
    change topCoefficient K d hd ((x.val + y.val) * z.val) =
      topCoefficient K d hd (x.val * z.val) + topCoefficient K d hd (y.val * z.val)
    rw [add_mul, map_add]
  map_smul' c x := by
    ext z
    change topCoefficient K d hd ((c • x.val) * z.val) =
      c • topCoefficient K d hd (x.val * z.val)
    rw [smul_mul_assoc, map_smul]

@[simp]
theorem topCoefficientPairing_degreePieceMap (d : Fin n → ℕ) (hd : ∀ i, 0 < d i)
    (t : ℕ) (p : Forms K n t) (q : Forms K n (topDegree d - t)) :
    topCoefficientPairing K d hd t (degreePieceMap K d t p)
        (degreePieceMap K d (topDegree d - t) q) =
      (p.val * q.val).coeff (topExponent d) := by
  change topCoefficient K d hd (Ideal.Quotient.mk (ideal K d) p.val *
    Ideal.Quotient.mk (ideal K d) q.val) = _
  rw [← map_mul, topCoefficient_mk]

theorem topCoefficientPairing_basis_right (d : Fin n → ℕ) (hd : ∀ i, 0 < d i)
    (t : ℕ) (ht : t ≤ topDegree d) (x : DegreePiece K d t) (a : Standard d t) :
    topCoefficientPairing K d hd t x
        (standardMonomialBasis K d (topDegree d - t) (complementStandardEquiv d t ht a)) =
      standardCoefficientEquiv K d t x a := by
  obtain ⟨p, hp⟩ := x.property
  have hx : degreePieceMap K d t p = x := Subtype.ext hp
  rw [← hx, standardMonomialBasis_apply, topCoefficientPairing_degreePieceMap,
    standardCoefficientEquiv_degreePieceMap]
  change (p.val * monomial (complementExponent d a.val.val) 1).coeff (topExponent d) =
    p.val.coeff a.val.val
  rw [← exponent_add_complement a.property, coeff_mul_monomial, mul_one]

theorem topCoefficientPairing_basis_left (d : Fin n → ℕ) (hd : ∀ i, 0 < d i)
    (t : ℕ) (ht : t ≤ topDegree d) (a : Standard d t) (y : DegreePiece K d (topDegree d - t)) :
    topCoefficientPairing K d hd t (standardMonomialBasis K d t a) y =
      standardCoefficientEquiv K d (topDegree d - t) y (complementStandardEquiv d t ht a) := by
  obtain ⟨q, hq⟩ := y.property
  have hy : degreePieceMap K d (topDegree d - t) q = y := Subtype.ext hq
  rw [← hy, standardMonomialBasis_apply, topCoefficientPairing_degreePieceMap,
    standardCoefficientEquiv_degreePieceMap]
  change (monomial a.val.val 1 * q.val).coeff (topExponent d) =
    q.val.coeff (complementExponent d a.val.val)
  rw [← exponent_add_complement a.property, coeff_monomial_mul, one_mul]

/-- The socle coefficient gives a perfect pairing on the actual quotient. -/
theorem topCoefficientPairing_isPerfPair (d : Fin n → ℕ) (hd : ∀ i, 0 < d i)
    (t : ℕ) (ht : t ≤ topDegree d) : (topCoefficientPairing K d hd t).IsPerfPair := by
  let : Module.Finite K (DegreePiece K d t) := Module.Finite.of_basis (standardMonomialBasis K d t)
  apply LinearMap.IsPerfPair.of_injective
  · intro x y hxy
    apply (standardCoefficientEquiv K d t).injective
    funext a
    have h := congrArg (fun f => f (standardMonomialBasis K d (topDegree d - t)
      (complementStandardEquiv d t ht a))) hxy
    simpa only [topCoefficientPairing_basis_right] using h
  · intro x y hxy
    apply (standardCoefficientEquiv K d (topDegree d - t)).injective
    funext b
    have h := congrArg (fun f => f (standardMonomialBasis K d t
      ((complementStandardEquiv d t ht).symm b))) hxy
    simpa only [LinearMap.flip_apply, topCoefficientPairing_basis_left K d hd t ht,
      Equiv.apply_symm_apply] using h

/-- Perfect duality under the socle pairing. -/
def topCoefficientDualEquiv (d : Fin n → ℕ) (hd : ∀ i, 0 < d i) (t : ℕ) (ht : t ≤ topDegree d) :
    DegreePiece K d t ≃ₗ[K] Module.Dual K (DegreePiece K d (topDegree d - t)) :=
  letI := topCoefficientPairing_isPerfPair K d hd t ht
  (topCoefficientPairing K d hd t).toPerfPair

@[simp]
theorem topCoefficientDualEquiv_apply (d : Fin n → ℕ) (hd : ∀ i, 0 < d i) (t : ℕ)
    (ht : t ≤ topDegree d) (x : DegreePiece K d t) (y : DegreePiece K d (topDegree d - t)) :
    topCoefficientDualEquiv K d hd t ht x y = topCoefficientPairing K d hd t x y := rfl

/-- Equal degrees give the same quotient classes. -/
def degreePieceCast (d : Fin n → ℕ) {u v : ℕ} (h : u = v) :
    DegreePiece K d u ≃ₗ[K] DegreePiece K d v := by
  subst v
  exact LinearEquiv.refl K _

@[simp]
theorem degreePieceCast_apply (d : Fin n → ℕ) {u v : ℕ} (h : u = v)
    (x : DegreePiece K d u) : (degreePieceCast K d h x).val = x.val := by
  subst v
  rfl

def complementaryPowerMap (d : Fin n → ℕ) (t k : ℕ) (htk : t + k ≤ topDegree d) :
    DegreePiece K d (topDegree d - (t + k)) →ₗ[K] DegreePiece K d (topDegree d - t) :=
  (degreePieceCast K d (show topDegree d - (t + k) + k = topDegree d - t by omega)).toLinearMap.comp
    (powerMap K d (topDegree d - (t + k)) k)

/-- The same linear-form power acts adjointly on the complementary pieces. -/
theorem powerMap_adjoint (d : Fin n → ℕ) (hd : ∀ i, 0 < d i) (t k : ℕ)
    (htk : t + k ≤ topDegree d) (x : DegreePiece K d t)
    (y : DegreePiece K d (topDegree d - (t + k))) :
    topCoefficientPairing K d hd (t + k) (powerMap K d t k x) y =
      topCoefficientPairing K d hd t x (complementaryPowerMap K d t k htk y) := by
  obtain ⟨p, rfl⟩ := degreePieceMap_surjective K d t x
  obtain ⟨q, rfl⟩ := degreePieceMap_surjective K d (topDegree d - (t + k)) y
  change topCoefficient K d hd
    ((powerMap K d t k (degreePieceMap K d t p)).val *
      (degreePieceMap K d (topDegree d - (t + k)) q).val) = topCoefficient K d hd
    ((degreePieceMap K d t p).val *
      (complementaryPowerMap K d t k htk (degreePieceMap K d (topDegree d - (t + k)) q)).val)
  simp only [complementaryPowerMap, LinearMap.comp_apply, LinearEquiv.coe_coe,
    degreePieceCast_apply, powerMap_mk, degreePieceMap_apply, ← map_mul]
  rw [mul_assoc, mul_left_comm (linearSum K n ^ k) p.val q.val]

/-- Injectivity on the complementary degrees gives surjectivity on the original degrees. -/
theorem powerMap_surjective_of_complement_injective
    (d : Fin n → ℕ) (hd : ∀ i, 0 < d i) (t k : ℕ)
    (htk : t + k ≤ topDegree d)
    (hinj : Function.Injective (powerMap K d (topDegree d - (t + k)) k)) :
    Function.Surjective (powerMap K d t k) := by
  have hcomp : Function.Injective (complementaryPowerMap K d t k htk) :=
    (degreePieceCast K d (show topDegree d - (t + k) + k = topDegree d - t by omega)).injective.comp hinj
  have hsurj := LinearMap.dualMap_surjective_of_injective hcomp
  intro y
  obtain ⟨φ, hφ⟩ := hsurj (topCoefficientDualEquiv K d hd (t + k) htk y)
  let ht : t ≤ topDegree d := by omega
  let x := (topCoefficientDualEquiv K d hd t ht).symm φ
  refine ⟨x, (topCoefficientDualEquiv K d hd (t + k) htk).injective ?_⟩
  apply LinearMap.ext
  intro z
  rw [topCoefficientDualEquiv_apply, powerMap_adjoint K d hd t k htk]
  change topCoefficientDualEquiv K d hd t ht x (complementaryPowerMap K d t k htk z) = _
  rw [show topCoefficientDualEquiv K d hd t ht x = φ from
    (topCoefficientDualEquiv K d hd t ht).apply_symm_apply φ]
  exact LinearMap.congr_fun hφ z

end FrobergFourMixed.MonomialCI

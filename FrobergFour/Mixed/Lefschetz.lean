module

public import FrobergFour.Mixed.MonomialCIDuality
public import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.RingTheory.MvPolynomial.EulerIdentity
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Strong Lefschetz for monomial complete intersections with arbitrary
coordinate exponents, using the exact raising–lowering commutator. The
operator proof is adapted from the earlier equal-degree formalization. -/

@[expose] public section

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace FrobergFourMixed.MonomialCI

open Module MvPolynomial
open scoped BigOperators

section Abstract

variable {K V : Type*} [Field K] [CharZero K]
  [AddCommGroup V] [Module K V]

/-- Actual raising and lowering data on homogeneous subspaces. -/
structure LefschetzOperators (s : ℕ) where
  level : ℕ → Submodule K V
  raising : Module.End K V
  lowering : Module.End K V
  raising_mem : ∀ j v, v ∈ level j → raising v ∈ level (j+1)
  lowering_mem : ∀ j v, v ∈ level (j+1) → lowering v ∈ level j
  lowering_zero : ∀ v, v ∈ level 0 → lowering v = 0
  commutator : ∀ j v, v ∈ level j →
    lowering (raising v) = raising (lowering v) + ((s : K) - 2 * j) • v

variable {s : ℕ} (T : LefschetzOperators (K := K) (V := V) s)

omit [CharZero K] in
theorem operators_raising_pow_mem (j k : ℕ) (v : V) (hv : v ∈ T.level j) :
    (T.raising ^ k) v ∈ T.level (j+k) := by
  induction k with
  | zero => simpa using hv
  | succ k ih =>
    simpa only [pow_succ', Module.End.mul_apply, Nat.add_assoc] using
      T.raising_mem (j+k) ((T.raising ^ k) v) ih

/-- The iterated commutator, with its explicit nonzero integer coefficient. -/
theorem lowering_raising_pow (j k : ℕ) (v : V) (hv : v ∈ T.level j) :
    T.lowering ((T.raising ^ (k+1)) v) =
      (T.raising ^ (k+1)) (T.lowering v) +
        (((k : K)+1) * ((s : K) - 2*j - k)) • ((T.raising ^ k) v) := by
  induction k with
  | zero => simpa using T.commutator j v hv
  | succ k ih =>
    have hm := operators_raising_pow_mem T j (k+1) v hv
    have he (n : ℕ) (x : V) : (T.raising ^ (n+1)) x = T.raising ((T.raising ^ n) x) :=
      congrArg (fun f : Module.End K V => f x) (pow_succ' T.raising n)
    calc
      T.lowering ((T.raising ^ (k+1+1)) v) =
          T.lowering (T.raising ((T.raising ^ (k+1)) v)) := congrArg T.lowering (he (k+1) v)
      _ = T.raising (T.lowering ((T.raising ^ (k+1)) v)) +
          ((s : K)-2*(j+(k+1))) • ((T.raising ^ (k+1)) v) := by
            simpa only [Nat.cast_add, Nat.cast_one] using T.commutator _ _ hm
      _ = _ := by
        rw [ih, map_add, map_smul, ← he (k+1) (T.lowering v), ← he k v,
          add_assoc, ← add_smul]
        congr 2
        push_cast
        ring

/-- Every raising power is injective on a homogeneous source lying below its
complementary degree. The proof uses double induction on degree and power. -/
theorem raising_pow_eq_zero (j : ℕ) :
    ∀ k : ℕ, 2*j+k ≤ s → ∀ v ∈ T.level j, (T.raising ^ k) v = 0 → v = 0 := by
  induction j using Nat.strong_induction_on with
  | h j ihj =>
    intro k
    induction k with
    | zero => intro _ v _ hv; simpa using hv
    | succ k ihk =>
      intro hjk v hv hz
      have h1 := lowering_raising_pow T j k v hv
      rw [hz, map_zero] at h1
      have h2 : (T.raising ^ (k+2)) (T.lowering v) = 0 := by
        have hh := congrArg T.raising h1
        rw [map_zero, map_add, map_smul] at hh
        have he (x : V) : T.raising ((T.raising ^ (k+1)) x) =
            (T.raising ^ (k+2)) x := by
          exact (congrArg (fun f : Module.End K V => f x) (pow_succ' T.raising (k+1))).symm
        have he' : T.raising ((T.raising ^ k) v) = (T.raising ^ (k+1)) v := by
          rw [pow_succ', Module.End.mul_apply]
        rw [he, he', hz, smul_zero, add_zero] at hh
        exact hh.symm
      have hD : T.lowering v = 0 := by
        cases j with
        | zero => exact T.lowering_zero v hv
        | succ j => exact ihj j (by omega) (k+2) (by omega) _ (T.lowering_mem j v hv) h2
      rw [hD, map_zero, zero_add] at h1
      have hc : (((k : K)+1) * ((s : K)-2*j-k)) ≠ 0 := by
        apply mul_ne_zero
        · exact_mod_cast Nat.succ_ne_zero k
        · intro hzero
          have heq : (s : K) = ((2*j+k : ℕ) : K) := by
            push_cast
            linear_combination hzero
          have hn := Nat.cast_injective heq
          omega
      have hprev : (T.raising ^ k) v = 0 := (smul_eq_zero.mp h1.symm).resolve_left hc
      exact ihk (by omega) v hv hprev

/-- The restriction of every such raising power to its actual homogeneous
source is injective. -/
theorem raising_pow_injective (j k : ℕ) (hjk : 2*j+k ≤ s) :
    Function.Injective (fun v : T.level j => (T.raising ^ k) v.val) := by
  intro v w hvw
  apply Subtype.ext
  apply sub_eq_zero.mp
  apply raising_pow_eq_zero T j k hjk (v.val-w.val) ((T.level j).sub_mem v.property w.property)
  change (T.raising ^ k) v.val = (T.raising ^ k) w.val at hvw
  rw [map_sub, hvw, sub_self]

end Abstract


section PolynomialOperators

variable (K : Type*) [Field K] {n : ℕ}

@[simp] theorem pderiv_linearSum (i : Fin n) : pderiv i (linearSum K n) = 1 := by
  classical
  simp [linearSum, pderiv_X, Pi.single_apply, eq_comm]

/-- The coordinate number operator `Xᵢ ∂ᵢ`. -/
def numberCoordinate (i : Fin n) : Poly K n →ₗ[K] Poly K n :=
  (LinearMap.mulLeft K (X i)).comp (pderiv i).toLinearMap

@[simp] theorem numberCoordinate_apply (i : Fin n) (f : Poly K n) :
    numberCoordinate K i f = X i * pderiv i f := rfl

/-- The actual truncated-power lowering operator in one coordinate:
`d ∂ᵢ - ∂ᵢ(Xᵢ ∂ᵢ)`. -/
def loweringCoordinate (d : ℕ) (i : Fin n) : Poly K n →ₗ[K] Poly K n :=
  (LinearMap.mulLeft K (C (d : K))).comp (pderiv i).toLinearMap -
    (pderiv i).toLinearMap.comp (numberCoordinate K i)

@[simp] theorem loweringCoordinate_apply (d : ℕ) (i : Fin n) (f : Poly K n) :
    loweringCoordinate K d i f = C (d : K) * pderiv i f - pderiv i (X i * pderiv i f) := rfl

/-- The polynomial lowering operator, before passing to the actual quotient. -/
def loweringPolynomial (d : Fin n → ℕ) : Poly K n →ₗ[K] Poly K n := ∑ i : Fin n, loweringCoordinate K (d i) i

@[simp] theorem loweringPolynomial_apply (d : Fin n → ℕ) (f : Poly K n) :
    loweringPolynomial K d f = ∑ i : Fin n, loweringCoordinate K (d i) i f := by
  simp only [loweringPolynomial, LinearMap.sum_apply]

theorem loweringCoordinate_monomial (d : ℕ) (i : Fin n) (a : Fin n →₀ ℕ) (c : K) :
    loweringCoordinate K d i (monomial a c) =
      monomial (a - Finsupp.single i 1) (c * (a i : K) * ((d : K) - a i)) := by
  have hn : X i * pderiv i (monomial a c) = (a i) • (monomial a c : Poly K n) :=
    X_mul_pderiv_monomial
  rw [loweringCoordinate_apply, hn, map_nsmul, pderiv_monomial]
  simp only [C_mul_monomial, smul_monomial, nsmul_eq_mul]
  rw [← map_sub]
  congr 1
  ring

theorem loweringCoordinate_homogeneous (d j : ℕ) (i : Fin n) (f : Poly K n)
    (hf : f.IsHomogeneous (j+1)) : (loweringCoordinate K d i f).IsHomogeneous j := by
  rw [loweringCoordinate_apply]
  have hp : (pderiv i f).IsHomogeneous j := by simpa using hf.pderiv (i := i)
  have hn : (X i * pderiv i f).IsHomogeneous (j+1) := by
    simpa only [Nat.add_comm] using (isHomogeneous_X K i).mul hp
  have hp2 : (pderiv i (X i * pderiv i f)).IsHomogeneous j := by
    simpa using hn.pderiv (i := i)
  exact (hp.C_mul (d : K)).sub hp2

theorem loweringPolynomial_homogeneous (d : Fin n → ℕ) (j : ℕ) (f : Poly K n)
    (hf : f.IsHomogeneous (j+1)) : (loweringPolynomial K d f).IsHomogeneous j := by
  rw [loweringPolynomial_apply]
  apply MvPolynomial.IsHomogeneous.sum
  intro i _
  exact loweringCoordinate_homogeneous K (d i) j i f hf

/-- The actual one-coordinate commutator, still in the ordinary polynomial ring. -/
theorem loweringCoordinate_linearSum_mul (d : ℕ) (i : Fin n) (f : Poly K n) :
    loweringCoordinate K d i (linearSum K n * f) =
      linearSum K n * loweringCoordinate K d i f + C ((d : K)-1) * f -
        C (2 : K) * (X i * pderiv i f) := by
  simp only [loweringCoordinate_apply, pderiv_mul, pderiv_linearSum, one_mul,
    pderiv_X_self, map_add, map_sub, map_one, map_ofNat]
  ring


/-- Euler's identity turns the actual polynomial commutator into its degree
scalar. This holds before reducing modulo the coordinate-power ideal. -/
theorem loweringPolynomial_linearSum_mul (d : Fin n → ℕ) (t : ℕ) (f : Poly K n) (hf : f.IsHomogeneous t) :
    loweringPolynomial K d (linearSum K n * f) =
      linearSum K n * loweringPolynomial K d f +
        C ((∑ i : Fin n, ((d i : K) - 1))-2*t) * f := by
  simp only [loweringPolynomial_apply, loweringCoordinate_linearSum_mul,
    Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
  rw [← map_sum, hf.sum_X_mul_pderiv]
  simp only [Finset.sum_sub_distrib, nsmul_eq_mul, map_sub, map_mul, map_ofNat, map_natCast]
  ring

/-- Lowering kills degree zero, as required by the actual graded operator data. -/
theorem loweringPolynomial_zero_degree (d : Fin n → ℕ) (f : Poly K n) (hf : f.IsHomogeneous 0) :
    loweringPolynomial K d f = 0 := by
  have hc : f = C (f.coeff 0) := by
    have hdeg : f.totalDegree = 0 := by rwa [totalDegree_zero_iff_isHomogeneous]
    exact totalDegree_eq_zero_iff_eq_C.mp hdeg
  rw [hc, loweringPolynomial_apply]
  simp [loweringCoordinate_apply]

/-- The lowering operator respects the actual monomial complete-intersection
ideal. At a boundary exponent `aᵢ=d`, its coefficient `aᵢ(d−aᵢ)` is zero. -/
theorem loweringCoordinate_mem_ideal (d : Fin n → ℕ) (i : Fin n) (f : Poly K n)
    (hf : f ∈ ideal K d) : loweringCoordinate K (d i) i f ∈ ideal K d := by
  classical
  rw [MvPolynomial.as_sum f, map_sum]
  apply Ideal.sum_mem
  intro a ha
  rw [loweringCoordinate_monomial]
  obtain ⟨j, hja⟩ := (mem_ideal K).mp hf a ha
  by_cases hji : j = i
  · subst j
    by_cases h : a i = d i
    · simp [h]
    · apply (mem_ideal K).mpr
      intro b hb
      have hba : b = a - Finsupp.single i 1 := Finset.mem_singleton.mp (support_monomial_subset hb)
      refine ⟨i, ?_⟩
      rw [hba, Finsupp.tsub_apply, Finsupp.single_eq_same]
      omega
  · apply (mem_ideal K).mpr
    intro b hb
    have hba : b = a - Finsupp.single i 1 := Finset.mem_singleton.mp (support_monomial_subset hb)
    refine ⟨j, ?_⟩
    simpa only [hba, Finsupp.tsub_apply, Finsupp.single_eq_of_ne hji, Nat.sub_zero] using hja

theorem loweringPolynomial_mem_ideal (d : Fin n → ℕ) (f : Poly K n) (hf : f ∈ ideal K d) :
    loweringPolynomial K d f ∈ ideal K d := by
  rw [loweringPolynomial_apply]
  exact Ideal.sum_mem _ (fun i _ => loweringCoordinate_mem_ideal K d i f hf)


/-- Lowering descends to the actual quotient because its boundary coefficients
vanish, as established above. -/
def quotientLowering (d : Fin n → ℕ) : Module.End K (Quotient K d) :=
  ((ideal K d).restrictScalars K).mapQ ((ideal K d).restrictScalars K)
    (loweringPolynomial K d) (fun f hf => loweringPolynomial_mem_ideal K d f hf)

@[simp] theorem quotientLowering_mk (d : Fin n → ℕ) (f : Poly K n) :
    quotientLowering K d (Ideal.Quotient.mk (ideal K d) f) =
      Ideal.Quotient.mk (ideal K d) (loweringPolynomial K d f) := rfl

theorem quotientLowering_mem (d : Fin n → ℕ) (j : ℕ) (v : Quotient K d) (hv : v ∈ DegreePiece K d (j+1)) :
    quotientLowering K d v ∈ DegreePiece K d j := by
  obtain ⟨f, hf⟩ := hv
  refine ⟨⟨loweringPolynomial K d f.val, loweringPolynomial_homogeneous K d j f.val f.property⟩, ?_⟩
  have hf' : Ideal.Quotient.mk (ideal K d) f.val = v := hf
  change Ideal.Quotient.mk (ideal K d) (loweringPolynomial K d f.val) = quotientLowering K d v
  rw [← hf', quotientLowering_mk]

theorem quotientLowering_zero (d : Fin n → ℕ) (v : Quotient K d) (hv : v ∈ DegreePiece K d 0) :
    quotientLowering K d v = 0 := by
  obtain ⟨f, hf⟩ := hv
  have hf' : Ideal.Quotient.mk (ideal K d) f.val = v := hf
  rw [← hf', quotientLowering_mk, loweringPolynomial_zero_degree K d f.val f.property, map_zero]

/-- The exact graded commutator on the actual complete-intersection quotient. -/
theorem quotient_commutator (d : Fin n → ℕ) (hd : ∀ i, 1 ≤ d i) (j : ℕ)
    (v : Quotient K d) (hv : v ∈ DegreePiece K d j) :
    quotientLowering K d (raising K d v) =
      raising K d (quotientLowering K d v) +
        ((topDegree d : K) - 2*j) • v := by
  obtain ⟨f, hf⟩ := hv
  let projection := (Ideal.Quotient.mkₐ K (ideal K d)).toLinearMap
  have hf' : projection f.val = v := hf
  have hpoly : loweringPolynomial K d (linearSum K n * f.val) =
      linearSum K n * loweringPolynomial K d f.val +
        ((∑ i : Fin n, ((d i : K) - 1))-2*j) • f.val := by
    simpa only [C_mul'] using loweringPolynomial_linearSum_mul K d j f.val f.property
  have hq := congrArg projection hpoly
  rw [map_add, map_smul] at hq
  have hscalar : ((∑ i : Fin n, ((d i : K) - 1))-2*j) = ((topDegree d : K)-2*j) := by
    simp only [topDegree, Nat.cast_sum, Nat.cast_sub (hd _), Nat.cast_one]
  rw [hscalar] at hq
  rw [← hf']
  change quotientLowering K d (raising K d (Ideal.Quotient.mk (ideal K d) f.val)) =
    raising K d (quotientLowering K d (Ideal.Quotient.mk (ideal K d) f.val)) +
      _ • Ideal.Quotient.mk (ideal K d) f.val
  rw [raising_mk, quotientLowering_mk, quotientLowering_mk, raising_mk]
  exact hq



end PolynomialOperators

section ActualLefschetz

variable (K : Type*) [Field K] [CharZero K] {n : ℕ}

/-- The concrete mixed-degree operators on the actual monomial quotient. -/
def ciOperators (d : Fin n → ℕ) (hd : ∀ i, 1 ≤ d i) :
    LefschetzOperators (K := K) (V := Quotient K d) (topDegree d) where
  level := DegreePiece K d
  raising := raising K d
  lowering := quotientLowering K d
  raising_mem := raising_mem K d
  lowering_mem := quotientLowering_mem K d
  lowering_zero := quotientLowering_zero K d
  commutator := quotient_commutator K d hd

/-- Below the complementary degree, multiplication by a power of the sum of
the variables is injective on the mixed-degree complete intersection. -/
theorem powerMap_injective (d : Fin n → ℕ) (hd : ∀ i, 1 ≤ d i) (t k : ℕ)
    (htk : 2*t+k ≤ topDegree d) : Function.Injective (powerMap K d t k) := by
  intro v w h
  apply raising_pow_injective (ciOperators K d hd) t k htk
  exact congrArg Subtype.val h

/-- Above the complementary degree, multiplication by a power of the sum of
the variables is surjective, including when the target is zero above the socle. -/
theorem powerMap_surjective (d : Fin n → ℕ) (hd : ∀ i, 1 ≤ d i) (t k : ℕ)
    (htk : topDegree d ≤ 2*t+k) : Function.Surjective (powerMap K d t k) := by
  by_cases htop : t + k ≤ topDegree d
  · apply powerMap_surjective_of_complement_injective K d hd t k htop
    apply powerMap_injective K d hd (topDegree d - (t + k)) k
    omega
  · intro y
    refine ⟨0, ?_⟩
    rw [map_zero]
    exact (degreePiece_zero_of_top_lt K d (t + k) (by omega) y).symm

/-- At complementary degrees the Lefschetz power gives an isomorphism. -/
def powerMap_equiv (d : Fin n → ℕ) (hd : ∀ i, 1 ≤ d i) (t k : ℕ)
    (htk : 2*t+k = topDegree d) : DegreePiece K d t ≃ₗ[K] DegreePiece K d (t+k) :=
  LinearEquiv.ofBijective (powerMap K d t k)
    ⟨powerMap_injective K d hd t k htk.le, powerMap_surjective K d hd t k htk.ge⟩

/-- Every power of the sum of variables has maximal rank in every degree of
the monomial complete intersection, for an arbitrary positive exponent vector. -/
theorem finrank_range_powerMap (d : Fin n → ℕ) (hd : ∀ i, 1 ≤ d i) (t k : ℕ) :
    finrank K (LinearMap.range (powerMap K d t k)) =
      min (hilbertFunction K n (ideal K d) t) (hilbertFunction K n (ideal K d) (t+k)) := by
  change _ = min (finrank K (DegreePiece K d t)) (finrank K (DegreePiece K d (t+k)))
  let : Module.Finite K (DegreePiece K d t) := Module.Finite.of_basis (standardMonomialBasis K d t)
  let : Module.Finite K (DegreePiece K d (t+k)) :=
    Module.Finite.of_basis (standardMonomialBasis K d (t+k))
  by_cases hlow : 2*t+k ≤ topDegree d
  · have hinj := powerMap_injective K d hd t k hlow
    rw [LinearMap.finrank_range_of_inj hinj,
      min_eq_left (LinearMap.finrank_le_finrank_of_injective hinj)]
  · have hsurj := powerMap_surjective K d hd t k (by omega)
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top,
      min_eq_right (LinearMap.finrank_le_finrank_of_surjective hsurj)]

end ActualLefschetz

end FrobergFourMixed.MonomialCI

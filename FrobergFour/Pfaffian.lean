module

public import Mathlib.LinearAlgebra.ExteriorPower.Basic
public import Mathlib.LinearAlgebra.ExteriorPower.Basis
public import Mathlib.LinearAlgebra.CliffordAlgebra.Contraction
public import Mathlib.LinearAlgebra.Alternating.Uncurry.Fin
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.Tactic

/-!
Pfaffians defined by divided exterior powers. The coordinate constructions
adapt the algebraic parts of the user's BassTrace ExteriorDetector and
PfaffianDetector files, with no analytic imports and over any rational algebra.
-/

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace FrobergFour.Pfaffian

open scoped BigOperators

variable (R : Type*) [CommRing R] [Algebra ℚ R]

def invNat (n : ℕ) : R := algebraMap ℚ R (n : ℚ)⁻¹

theorem invNat_mul_nat (n : ℕ) (hn : 0 < n) : invNat R n * (n : R) = 1 := by
  have hq : (n : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
  simpa only [invNat, map_mul, map_natCast, map_one] using
    congrArg (algebraMap ℚ R) (inv_mul_cancel₀ hq)

theorem invNat_two_add : invNat R 2 + invNat R 2 = 1 := by
  change algebraMap ℚ R ((2 : ℚ)⁻¹) + algebraMap ℚ R ((2 : ℚ)⁻¹) = 1
  rw [← map_add]
  norm_num

abbrev CoordinateSpace (I : Type*) := I →₀ R
abbrev CoordinateAlgebra (I : Type*) := ExteriorAlgebra R (CoordinateSpace R I)

def coordinate {I : Type*} (i : I) : CoordinateSpace R I := Finsupp.single i 1

def coordinateVector {I : Type*} [Fintype I] (a : I → R) : CoordinateSpace R I :=
  ∑ i, a i • coordinate R i

def rawTwoForm {I : Type*} [Fintype I] (B : I → I → R) : CoordinateAlgebra R I :=
  ∑ i, ∑ j, B i j • (ExteriorAlgebra.ι R (coordinate R i) *
    ExteriorAlgebra.ι R (coordinate R j))

def twoForm {I : Type*} [Fintype I] (B : I → I → R) : CoordinateAlgebra R I :=
  invNat R 2 • rawTwoForm R B

variable {R}

omit [Algebra ℚ R] in
theorem ι_mul_ι_neg {V : Type*} [AddCommGroup V] [Module R V] (u v : V) :
    ExteriorAlgebra.ι R u * ExteriorAlgebra.ι R v =
      -(ExteriorAlgebra.ι R v * ExteriorAlgebra.ι R u) :=
  eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap u v)

omit [Algebra ℚ R] in
theorem ι_commute_two {V : Type*} [AddCommGroup V] [Module R V] (u v w : V) :
    Commute (ExteriorAlgebra.ι R u)
      (ExteriorAlgebra.ι R v * ExteriorAlgebra.ι R w) := by
  change _ * _ = _ * _
  calc
    _ = (ExteriorAlgebra.ι R u * ExteriorAlgebra.ι R v) * ExteriorAlgebra.ι R w :=
      (mul_assoc _ _ _).symm
    _ = -(ExteriorAlgebra.ι R v * (ExteriorAlgebra.ι R u * ExteriorAlgebra.ι R w)) := by
      rw [ι_mul_ι_neg u v, neg_mul, mul_assoc]
    _ = ExteriorAlgebra.ι R v * (ExteriorAlgebra.ι R w * ExteriorAlgebra.ι R u) := by
      rw [ι_mul_ι_neg u w, mul_neg, neg_neg]
    _ = _ := (mul_assoc _ _ _).symm

omit [Algebra ℚ R] in
theorem ι_commute_degree_two {V : Type*} [AddCommGroup V] [Module R V]
    (u : V) {b : ExteriorAlgebra R V} (hb : b ∈ ⋀[R]^2 V) :
    Commute (ExteriorAlgebra.ι R u) b := by
  rw [← ExteriorAlgebra.ιMulti_span_fixedDegree R 2] at hb
  induction hb using Submodule.span_induction with
  | mem b hb =>
    obtain ⟨v, rfl⟩ := hb
    simpa [ExteriorAlgebra.ιMulti_succ_apply, ExteriorAlgebra.ιMulti_zero_apply,
      Matrix.vecTail] using ι_commute_two (R := R) u (v 0) (v 1)
  | zero => exact Commute.zero_right _
  | add b c _ _ hb hc => exact hb.add_right hc
  | smul a b _ hb =>
    change ExteriorAlgebra.ι R u * (a • b) = (a • b) * ExteriorAlgebra.ι R u
    rw [mul_smul_comm, smul_mul_assoc, hb.eq]

omit [Algebra ℚ R] in
theorem gauge_invariance {V : Type*} [AddCommGroup V] [Module R V]
    (u v : V) {b : ExteriorAlgebra R V} (hb : b ∈ ⋀[R]^2 V) (m : ℕ) :
    ExteriorAlgebra.ι R u * (b + ExteriorAlgebra.ι R u * ExteriorAlgebra.ι R v)^m =
      ExteriorAlgebra.ι R u * b^m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, ← mul_assoc, ih, mul_add, pow_succ, ← mul_assoc]
    have hcomm := (ι_commute_degree_two (R := R) u hb).pow_right m
    have hz : ExteriorAlgebra.ι R u * b^m *
        (ExteriorAlgebra.ι R u * ExteriorAlgebra.ι R v) = 0 := by
      rw [hcomm.eq, mul_assoc, ← mul_assoc (ExteriorAlgebra.ι R u),
        ExteriorAlgebra.ι_sq_zero, zero_mul, mul_zero]
    simp only [mul_assoc] at hz ⊢
    rw [hz, add_zero]

theorem twoForm_mem {I : Type*} [Fintype I] (B : I → I → R) :
    twoForm R B ∈ ⋀[R]^2 (CoordinateSpace R I) := by
  apply Submodule.smul_mem
  apply Submodule.sum_mem
  intro i _
  apply Submodule.sum_mem
  intro j _
  apply Submodule.smul_mem
  change _ ∈ (ExteriorAlgebra.ι R).range^2
  rw [pow_two]
  exact Submodule.mul_mem_mul (LinearMap.mem_range_self _ _) (LinearMap.mem_range_self _ _)

omit [Algebra ℚ R] in
theorem homogeneous_mul {V : Type*} [AddCommGroup V] [Module R V]
    {n m : ℕ} {x y : ExteriorAlgebra R V}
    (hx : x ∈ ⋀[R]^n V) (hy : y ∈ ⋀[R]^m V) : x*y ∈ ⋀[R]^(n+m) V := by
  change _ ∈ (ExteriorAlgebra.ι R).range^(n+m)
  rw [pow_add]
  exact Submodule.mul_mem_mul hx hy

omit [Algebra ℚ R] in
theorem homogeneous_pow {V : Type*} [AddCommGroup V] [Module R V]
    {n : ℕ} {x : ExteriorAlgebra R V} (hx : x ∈ ⋀[R]^n V) (m : ℕ) :
    x^m ∈ ⋀[R]^(n*m) V := by
  induction m with
  | zero => simp [ExteriorAlgebra.exteriorPower]
  | succ m ih =>
    rw [pow_succ, Nat.mul_succ]
    exact homogeneous_mul ih hx

variable (R)

abbrev coordinateBasis (n : ℕ) : Module.Basis (Fin n) R (CoordinateSpace R (Fin n)) :=
  Finsupp.basisSingleOne

def topIndex (n : ℕ) : Set.powersetCard (Fin n) n :=
  Set.powersetCard.ofFinEmbEquiv ((OrderIso.refl (Fin n)).toOrderEmbedding)

theorem topIndex_val (n : ℕ) : (topIndex n).val = Finset.univ := by
  ext i
  simp only [Finset.mem_univ, iff_true]
  change i ∈ Set.powersetCard.ofFinEmbEquiv ((OrderIso.refl (Fin n)).toOrderEmbedding)
  rw [Set.powersetCard.mem_ofFinEmbEquiv_iff_mem_range]
  exact ⟨i, rfl⟩

theorem topIndex_unique (n : ℕ) (s : Set.powersetCard (Fin n) n) : s = topIndex n := by
  apply Subtype.ext
  rw [topIndex_val]
  apply Finset.eq_univ_of_card
  simpa only [Fintype.card_fin] using Set.powersetCard.card_eq s

abbrev topBasis (n : ℕ) := (coordinateBasis R n).exteriorPower n

def topVolume (n : ℕ) : ⋀[R]^n (CoordinateSpace R (Fin n)) :=
  exteriorPower.ιMulti R n (coordinate R)

omit [Algebra ℚ R] in
theorem topBasis_topIndex (n : ℕ) : topBasis R n (topIndex n) = topVolume R n := by
  rw [exteriorPower.basis_apply]
  simp only [exteriorPower.ιMulti_family, topIndex, Equiv.symm_apply_apply]
  rfl

def topCoefficient (n : ℕ) : (⋀[R]^n (CoordinateSpace R (Fin n))) →ₗ[R] R :=
  (topBasis R n).coord (topIndex n)

omit [Algebra ℚ R] in
theorem topCoefficient_topVolume (n : ℕ) : topCoefficient R n (topVolume R n) = 1 := by
  rw [← topBasis_topIndex]
  change (topBasis R n).repr (topBasis R n (topIndex n)) (topIndex n) = 1
  rw [Module.Basis.repr_self, Finsupp.single_eq_same]

omit [Algebra ℚ R] in
theorem top_scalar (n : ℕ) (x : ⋀[R]^n (CoordinateSpace R (Fin n))) :
    x = topCoefficient R n x • topVolume R n := by
  classical
  have hsum : (∑ s : Set.powersetCard (Fin n) n,
      (topBasis R n).repr x s • topBasis R n s) =
      (topBasis R n).repr x (topIndex n) • topBasis R n (topIndex n) := by
    apply Finset.sum_eq_single (topIndex n)
    · intro s _ hs; exact (hs (topIndex_unique n s)).elim
    · simp
  calc
    x = ∑ s, (topBasis R n).repr x s • topBasis R n s := ((topBasis R n).sum_repr x).symm
    _ = _ := hsum
    _ = _ := by rw [topBasis_topIndex]; rfl

def coordinateMap {I J : Type*} (f : I → J) :
    CoordinateSpace R I →ₗ[R] CoordinateSpace R J := Finsupp.lmapDomain R R f

omit [Algebra ℚ R] in
@[simp] theorem coordinateMap_coordinate {I J : Type*} (f : I → J) (i : I) :
    coordinateMap R f (coordinate R i) = coordinate R (f i) := Finsupp.mapDomain_single

omit [Algebra ℚ R] in
theorem exteriorMap_coe {V W : Type*} [AddCommGroup V] [Module R V]
    [AddCommGroup W] [Module R W] (n : ℕ) (f : V →ₗ[R] W) (x : ⋀[R]^n V) :
    (exteriorPower.map n f x : ExteriorAlgebra R W) =
      ExteriorAlgebra.map f (x : ExteriorAlgebra R V) := by
  have he : (⋀[R]^n W).subtype.comp (exteriorPower.map n f) =
      (ExteriorAlgebra.map f).toLinearMap.comp (⋀[R]^n V).subtype := by
    apply exteriorPower.linearMap_ext
    ext v
    simp only [LinearMap.compAlternatingMap_apply, LinearMap.comp_apply,
      Submodule.subtype_apply, AlgHom.toLinearMap_apply, exteriorPower.map_apply_ιMulti,
      exteriorPower.ιMulti_apply_coe, ExteriorAlgebra.map_apply_ιMulti]
  exact LinearMap.congr_fun he x

def multiplyVector {I : Type*} (n : ℕ) (v : CoordinateSpace R I) :
    (⋀[R]^n (CoordinateSpace R I)) →ₗ[R] ⋀[R]^(n+1) (CoordinateSpace R I) where
  toFun x := ⟨ExteriorAlgebra.ι R v * x, by
    change _ ∈ (ExteriorAlgebra.ι R).range ^ (n+1)
    rw [pow_succ']
    exact Submodule.mul_mem_mul (LinearMap.mem_range.mpr ⟨v, rfl⟩) x.property⟩
  map_add' x y := by apply Subtype.ext; exact mul_add _ _ _
  map_smul' a x := by apply Subtype.ext; exact mul_smul_comm _ _ _

omit [Algebra ℚ R] in
@[simp] theorem multiplyVector_coe {I : Type*} (n : ℕ) (v : CoordinateSpace R I)
    (x : ⋀[R]^n (CoordinateSpace R I)) :
    (multiplyVector R n v x : CoordinateAlgebra R I) = ExteriorAlgebra.ι R v * x := rfl

def insertCoordinate {n : ℕ} (i : Fin (n+1)) :
    (⋀[R]^n (CoordinateSpace R (Fin n))) →ₗ[R]
      ⋀[R]^(n+1) (CoordinateSpace R (Fin (n+1))) :=
  (multiplyVector R n (coordinate R i)).comp (exteriorPower.map n (coordinateMap R i.succAbove))

omit [Algebra ℚ R] in
theorem insertCoordinate_topVolume {n : ℕ} (i : Fin (n+1)) :
    insertCoordinate R i (topVolume R n) = (-1 : R)^i.val • topVolume R (n+1) := by
  apply Subtype.ext
  simp only [insertCoordinate, LinearMap.comp_apply, multiplyVector_coe,
    exteriorMap_coe, topVolume, exteriorPower.ιMulti_apply_coe,
    ExteriorAlgebra.map_apply_ιMulti, Submodule.coe_smul]
  have he : coordinateMap R i.succAbove ∘ coordinate R =
      fun j => coordinate R (i.succAbove j) := by
    funext j
    exact coordinateMap_coordinate R _ _
  rw [he]
  have hi : i.insertNth (coordinate R i) (fun j => coordinate R (i.succAbove j)) =
      coordinate R := Fin.insertNth_eq_iff.mpr ⟨rfl, rfl⟩
  have hh := (ExteriorAlgebra.ιMulti R (n+1)).neg_one_pow_smul_map_insertNth i
    (coordinate R i) (fun j => coordinate R (i.succAbove j))
  rw [hi, ← Int.cast_smul_eq_zsmul R] at hh
  simpa only [ExteriorAlgebra.ιMulti_succ_apply, Matrix.cons_val_zero, Matrix.cons_val_succ,
    Matrix.vecTail, Function.comp_def, Int.cast_pow, Int.cast_neg, Int.cast_one] using hh.symm

omit [Algebra ℚ R] in
theorem topCoefficient_insertCoordinate {n : ℕ} (i : Fin (n+1))
    (x : ⋀[R]^n (CoordinateSpace R (Fin n))) :
    topCoefficient R (n+1) (insertCoordinate R i x) =
      (-1 : R)^i.val * topCoefficient R n x := by
  conv_lhs => rw [top_scalar R n x]
  rw [map_smul, insertCoordinate_topVolume, map_smul, map_smul, topCoefficient_topVolume]
  simp only [smul_eq_mul, one_mul, mul_comm]

def pfaffianForm {I : Type*} [Fintype I] (m : ℕ) (B : I → I → R) :
    ⋀[R]^(2*m) (CoordinateSpace R I) :=
  ⟨invNat R m.factorial • (twoForm R B)^m,
    Submodule.smul_mem _ _ (homogeneous_pow (twoForm_mem B) m)⟩

/-- The conventional Pfaffian, as the coefficient of the ordered top exterior
form in the divided power of the alternating two-form. -/
def pfaffian (m : ℕ) (B : Fin (2*m) → Fin (2*m) → R) : R :=
  topCoefficient R (2*m) (pfaffianForm R m B)

/-- Signed maximal Pfaffians in the increasing order induced by deleting `i`. -/
def signedMaximalPfaffians (m : ℕ) (B : Matrix (Fin (2*m+1)) (Fin (2*m+1)) R) :
    Fin (2*m+1) → R :=
  fun i => (-1 : R)^i.val * pfaffian R m
    (fun k l => B (i.succAbove k) (i.succAbove l))

omit [Algebra ℚ R] in
theorem rawTwoForm_map {I J : Type*} [Fintype I] (f : I → J) (B : I → I → R) :
    ExteriorAlgebra.map (coordinateMap R f) (rawTwoForm R B) =
      ∑ i, ∑ j, B i j • (ExteriorAlgebra.ι R (coordinate R (f i)) *
        ExteriorAlgebra.ι R (coordinate R (f j))) := by
  simp only [rawTwoForm, map_sum, map_smul, map_mul,
    ExteriorAlgebra.map_apply_ι, coordinateMap_coordinate]

theorem twoForm_row {n : ℕ} (B : Fin (n+1) → Fin (n+1) → R)
    (hB : ∀ i j, B i j = -B j i) (i : Fin (n+1)) :
    twoForm R B =
      ExteriorAlgebra.map (coordinateMap R i.succAbove)
        (twoForm R (fun k l => B (i.succAbove k) (i.succAbove l))) +
      ExteriorAlgebra.ι R (coordinate R i) *
        ExteriorAlgebra.ι R (coordinateVector R (B i)) := by
  let a (k l : Fin (n+1)) : CoordinateAlgebra R (Fin (n+1)) :=
    B k l • (ExteriorAlgebra.ι R (coordinate R k) * ExteriorAlgebra.ι R (coordinate R l))
  have ha (k l) : a k l = a l k := by
    dsimp only [a]
    rw [hB k l, ι_mul_ι_neg (coordinate R k) (coordinate R l), neg_smul, smul_neg, neg_neg]
  have hai : a i i = 0 := by simp only [a, ExteriorAlgebra.ι_sq_zero, smul_zero]
  have hsum : (∑ k, ∑ l, a k l) =
      (∑ k : Fin n, ∑ l : Fin n, a (i.succAbove k) (i.succAbove l)) +
        (∑ l, a i l) + (∑ l, a i l) := by
    rw [Fin.sum_univ_succAbove (fun k => ∑ l, a k l) i]
    have he : (∑ k : Fin n, ∑ l, a (i.succAbove k) l) =
        (∑ k : Fin n, a (i.succAbove k) i) +
          ∑ k : Fin n, ∑ l : Fin n, a (i.succAbove k) (i.succAbove l) := by
      simp_rw [Fin.sum_univ_succAbove (fun l => a (i.succAbove _) l) i]
      rw [Finset.sum_add_distrib]
    rw [he]
    have hr : (∑ k : Fin n, a (i.succAbove k) i) = ∑ l, a i l := by
      conv_rhs => rw [Fin.sum_univ_succAbove (a i) i, hai, zero_add]
      exact Finset.sum_congr rfl fun k _ => ha _ _
    rw [hr]
    abel
  have hrow : (∑ l, a i l) =
      ExteriorAlgebra.ι R (coordinate R i) *
        ExteriorAlgebra.ι R (coordinateVector R (B i)) := by
    simp only [coordinateVector, map_sum, map_smul, Finset.mul_sum, mul_smul_comm, a]
  simp only [twoForm, map_smul, rawTwoForm_map]
  change invNat R 2 • (∑ k, ∑ l, a k l) = _
  rw [hsum, hrow]
  change invNat R 2 • (_ + _ + _) = invNat R 2 •
    (∑ k : Fin n, ∑ l : Fin n, a (i.succAbove k) (i.succAbove l)) + _
  rw [smul_add, smul_add, add_assoc, ← add_smul, invNat_two_add, one_smul]

theorem multiplyVector_pfaffian_minor (m : ℕ)
    (B : Fin (2*m+1) → Fin (2*m+1) → R) (hB : ∀ i j, B i j = -B j i)
    (i : Fin (2*m+1)) :
    multiplyVector R (2*m) (coordinate R i) (pfaffianForm R m B) =
      insertCoordinate R i
        (pfaffianForm R m (fun k l => B (i.succAbove k) (i.succAbove l))) := by
  apply Subtype.ext
  simp only [multiplyVector_coe, insertCoordinate, LinearMap.comp_apply, exteriorMap_coe,
    pfaffianForm, map_smul, map_pow]
  rw [twoForm_row R B hB i, mul_smul_comm, mul_smul_comm]
  congr 1
  apply gauge_invariance
  have h := (exteriorPower.map 2 (coordinateMap R i.succAbove)
    (⟨twoForm R (fun k l => B (i.succAbove k) (i.succAbove l)), twoForm_mem _⟩ :
      ⋀[R]^2 (CoordinateSpace R (Fin (2*m))))).property
  simpa only [exteriorMap_coe] using h

theorem topCoefficient_multiplyVector (m : ℕ)
    (B : Matrix (Fin (2*m+1)) (Fin (2*m+1)) R) (hB : ∀ i j, B i j = -B j i)
    (a : Fin (2*m+1) → R) :
    topCoefficient R (2*m+1)
        (multiplyVector R (2*m) (coordinateVector R a) (pfaffianForm R m B)) =
      ∑ i, a i * signedMaximalPfaffians R m B i := by
  have he : multiplyVector R (2*m) (coordinateVector R a) (pfaffianForm R m B) =
      ∑ i, a i • multiplyVector R (2*m) (coordinate R i) (pfaffianForm R m B) := by
    apply Subtype.ext
    simp only [multiplyVector_coe, Submodule.coe_sum, coordinateVector, map_sum,
      map_smul, Finset.sum_mul, smul_mul_assoc, Submodule.coe_smul]
  rw [he, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul, multiplyVector_pfaffian_minor R m B hB i,
    topCoefficient_insertCoordinate]
  rfl

def contraction {V : Type*} [AddCommGroup V] [Module R V] (l : Module.Dual R V) :
    ExteriorAlgebra R V →ₗ[R] ExteriorAlgebra R V :=
  CliffordAlgebra.contractLeft (Q := 0) l

omit [Algebra ℚ R] in
theorem contraction_two_mul {V : Type*} [AddCommGroup V] [Module R V]
    (l : Module.Dual R V) {b : ExteriorAlgebra R V} (hb : b ∈ ⋀[R]^2 V)
    (x : ExteriorAlgebra R V) :
    contraction R l (b * x) = contraction R l b * x + b * contraction R l x := by
  rw [← ExteriorAlgebra.ιMulti_span_fixedDegree R 2] at hb
  induction hb using Submodule.span_induction with
  | mem b hb =>
    obtain ⟨v, rfl⟩ := hb
    simp only [ExteriorAlgebra.ιMulti_succ_apply, ExteriorAlgebra.ιMulti_zero_apply,
      Matrix.vecTail, mul_one]
    simp only [contraction, mul_assoc, CliffordAlgebra.contractLeft_ι_mul,
      CliffordAlgebra.contractLeft_ι]
    simp only [mul_sub, sub_mul, Algebra.smul_def]
    noncomm_ring
  | zero => simp
  | add b c _ _ hb hc => simp [add_mul, map_add, hb, hc, add_assoc, add_left_comm, add_comm]
  | smul a b _ hb =>
    simp only [smul_mul_assoc, map_smul, hb, smul_add]

omit [Algebra ℚ R] in
theorem contraction_coordinate_pair {I : Type*} [DecidableEq I] (i j k : I) :
    contraction R (Finsupp.lapply i)
        (ExteriorAlgebra.ι R (coordinate R j) * ExteriorAlgebra.ι R (coordinate R k)) =
      (if i = j then ExteriorAlgebra.ι R (coordinate R k) else 0) -
        (if i = k then ExteriorAlgebra.ι R (coordinate R j) else 0) := by
  by_cases hj : i = j <;> by_cases hk : i = k <;>
    simp [contraction, CliffordAlgebra.contractLeft_ι_mul,
      CliffordAlgebra.contractLeft_ι, coordinate, Finsupp.single_apply, hj, hk, eq_comm]

theorem contraction_twoForm {I : Type*} [Fintype I] [DecidableEq I]
    (B : I → I → R) (hB : ∀ i j, B i j = -B j i) (i : I) :
    contraction R (Finsupp.lapply i) (twoForm R B) =
      ExteriorAlgebra.ι R (coordinateVector R (B i)) := by
  have hraw : contraction R (Finsupp.lapply i) (rawTwoForm R B) =
      (∑ j, B i j • ExteriorAlgebra.ι R (coordinate R j)) -
        (∑ j, B j i • ExteriorAlgebra.ι R (coordinate R j)) := by
    simp only [rawTwoForm, map_sum, map_smul, contraction_coordinate_pair,
      smul_sub, smul_ite, smul_zero, Finset.sum_sub_distrib]
    congr 1
    · rw [Finset.sum_comm]
      simp
    · simp
  have hcol : (∑ j, B j i • ExteriorAlgebra.ι R (coordinate R j)) =
      -(∑ j, B i j • ExteriorAlgebra.ι R (coordinate R j)) := by
    simp_rw [hB _ i, neg_smul]
    simp only [Finset.sum_neg_distrib]
  rw [twoForm, map_smul, hraw, hcol, sub_neg_eq_add, smul_add, ← add_smul,
    invNat_two_add, one_smul]
  simp only [coordinateVector, map_sum, map_smul]

theorem contraction_twoForm_pow {I : Type*} [Fintype I] [DecidableEq I]
    (B : I → I → R) (hB : ∀ i j, B i j = -B j i) (i : I) (m : ℕ) :
    contraction R (Finsupp.lapply i) ((twoForm R B)^(m+1)) =
      (m+1 : R) • (ExteriorAlgebra.ι R (coordinateVector R (B i)) * (twoForm R B)^m) := by
  induction m with
  | zero => simp [contraction_twoForm R B hB i]
  | succ m ih =>
    have hcomm := ι_commute_degree_two (R := R) (coordinateVector R (B i)) (twoForm_mem B)
    have hprod : twoForm R B *
        (ExteriorAlgebra.ι R (coordinateVector R (B i)) * (twoForm R B)^m) =
        ExteriorAlgebra.ι R (coordinateVector R (B i)) * (twoForm R B)^(m+1) := by
      rw [← mul_assoc, ← hcomm.eq, mul_assoc, ← pow_succ']
    rw [pow_succ', contraction_two_mul R _ (twoForm_mem B),
      contraction_twoForm R B hB i, ih, mul_smul_comm, hprod]
    push_cast
    module

omit [Algebra ℚ R] in
theorem exterior_above_dimension (n k : ℕ) (hk : n < k)
    (x : ⋀[R]^k (CoordinateSpace R (Fin n))) : x = 0 := by
  have hs : Subsingleton (⋀[R]^k (CoordinateSpace R (Fin n))) :=
    exteriorPower.subsingleton_of_span_eq_top_of_card_lt
      (coordinateBasis R n) (coordinateBasis R n).span_eq k (by simpa using hk)
  exact @Subsingleton.elim _ hs x 0

theorem pfaffian_row_wedge_zero (m : ℕ)
    (B : Matrix (Fin (2*m+1)) (Fin (2*m+1)) R) (hB : ∀ i j, B i j = -B j i)
    (i : Fin (2*m+1)) :
    multiplyVector R (2*m) (coordinateVector R (B i)) (pfaffianForm R m B) = 0 := by
  have hpow : (twoForm R B)^(m+1) = 0 := by
    have hz := exterior_above_dimension R (2*m+1) (2*(m+1)) (by omega)
      ⟨_, homogeneous_pow (twoForm_mem B) (m+1)⟩
    exact congrArg Subtype.val hz
  have hdelta : (m+1 : R) •
      (ExteriorAlgebra.ι R (coordinateVector R (B i)) * (twoForm R B)^m) = 0 := by
    rw [← contraction_twoForm_pow R B hB i m, hpow, map_zero]
  have hz := congrArg (fun x : CoordinateAlgebra R (Fin (2*m+1)) =>
    invNat R (m+1) • x) hdelta
  have hinv : invNat R (m+1) * (m+1 : R) = 1 := by
    simpa only [Nat.cast_add, Nat.cast_one] using invNat_mul_nat R (m+1) (by omega)
  rw [smul_smul, hinv, one_smul, smul_zero] at hz
  apply Subtype.ext
  change ExteriorAlgebra.ι R (coordinateVector R (B i)) *
    (invNat R m.factorial • (twoForm R B)^m) = 0
  rw [mul_smul_comm, hz, smul_zero]

/-- Every odd alternating matrix kills its vector of signed maximal Pfaffians. -/
theorem signedMaximalPfaffians_kernel (m : ℕ)
    (B : Matrix (Fin (2*m+1)) (Fin (2*m+1)) R) (hB : ∀ i j, B i j = -B j i) :
    B.mulVec (signedMaximalPfaffians R m B) = 0 := by
  funext i
  change (∑ j, B i j * signedMaximalPfaffians R m B j) = 0
  rw [← topCoefficient_multiplyVector R m B hB (B i),
    pfaffian_row_wedge_zero R m B hB i, map_zero]

/-- The transpose composition also vanishes, by alternation. -/
theorem signedMaximalPfaffians_vecMul (m : ℕ)
    (B : Matrix (Fin (2*m+1)) (Fin (2*m+1)) R) (hB : ∀ i j, B i j = -B j i) :
    Matrix.vecMul (signedMaximalPfaffians R m B) B = 0 := by
  have hk := signedMaximalPfaffians_kernel R m B hB
  funext j
  change (∑ i, signedMaximalPfaffians R m B i * B i j) = 0
  have hj : (∑ i, B j i * signedMaximalPfaffians R m B i) = 0 := congrFun hk j
  calc
    _ = -(∑ i, B j i * signedMaximalPfaffians R m B i) := by
      simp_rw [hB _ j, mul_neg, mul_comm (signedMaximalPfaffians R m B _)]
      simp only [Finset.sum_neg_distrib]
    _ = 0 := by rw [hj, neg_zero]

theorem invNat_factorial_mul (m : ℕ) :
    invNat R (m+1).factorial * (m+1 : R) = invNat R m.factorial := by
  have hm : (m.factorial : ℚ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos m).ne'
  have hs : ((m+1 : ℕ) : ℚ) ≠ 0 := by exact_mod_cast (Nat.succ_pos m).ne'
  have h : (((m+1).factorial : ℚ)⁻¹) * ((m+1 : ℕ) : ℚ) = (m.factorial : ℚ)⁻¹ := by
    rw [Nat.factorial_succ, Nat.cast_mul]
    field_simp
  simpa only [invNat, map_mul, map_add, map_natCast, map_one, Nat.cast_add, Nat.cast_one] using
    congrArg (algebraMap ℚ R) h

/-- Remove the first basis coordinate. -/
def dropFirst (n : ℕ) : CoordinateSpace R (Fin (n+1)) →ₗ[R] CoordinateSpace R (Fin n) :=
  Finsupp.linearCombination R (Fin.cases 0 (coordinate R))

omit [Algebra ℚ R] in
@[simp] theorem dropFirst_coordinate_zero (n : ℕ) :
    dropFirst R n (coordinate R (0 : Fin (n+1))) = 0 := by
  simp [dropFirst, coordinate]

omit [Algebra ℚ R] in
@[simp] theorem dropFirst_coordinate_succ (n : ℕ) (i : Fin n) :
    dropFirst R n (coordinate R i.succ) = coordinate R i := by
  simp [dropFirst, coordinate]

omit [Algebra ℚ R] in
theorem dropFirst_coordinateVector (n : ℕ) (a : Fin (n+1) → R) :
    dropFirst R n (coordinateVector R a) = coordinateVector R (fun i => a i.succ) := by
  simp [coordinateVector, Fin.sum_univ_succ]

theorem dropFirst_twoForm (n : ℕ) (B : Matrix (Fin (n+1)) (Fin (n+1)) R) :
    ExteriorAlgebra.map (dropFirst R n) (twoForm R B) =
      twoForm R (fun i j => B i.succ j.succ) := by
  simp only [twoForm, rawTwoForm, map_smul, map_sum, map_mul,
    ExteriorAlgebra.map_apply_ι]
  simp [Fin.sum_univ_succ]

omit [Algebra ℚ R] in
theorem dropFirst_contraction_topVolume (n : ℕ) :
    ExteriorAlgebra.map (dropFirst R n)
        (contraction R (Finsupp.lapply (0 : Fin (n+1))) (topVolume R (n+1)).val) =
      (topVolume R n).val := by
  change ExteriorAlgebra.map (dropFirst R n)
    (contraction R (Finsupp.lapply (0 : Fin (n+1)))
      (ExteriorAlgebra.ιMulti R (n+1) (coordinate R))) = _
  rw [ExteriorAlgebra.ιMulti_succ_apply]
  simp only [contraction, CliffordAlgebra.contractLeft_ι_mul, map_sub, map_smul,
    map_mul, ExteriorAlgebra.map_apply_ι,
    dropFirst_coordinate_zero, map_zero, zero_mul, sub_zero]
  have hz : (Finsupp.lapply (0 : Fin (n+1)) : CoordinateSpace R (Fin (n+1)) →ₗ[R] R)
      (coordinate R 0) = 1 := by
    simp [coordinate]
  rw [hz, one_smul, ExteriorAlgebra.map_apply_ιMulti]
  change ExteriorAlgebra.ιMulti R n
    (fun i => dropFirst R n (coordinate R i.succ)) = _
  simp only [dropFirst_coordinate_succ]
  rfl

/-- Expansion of an even Pfaffian along its first row. -/
theorem pfaffian_succ (m : ℕ)
    (B : Fin (2*(m+1)) → Fin (2*(m+1)) → R)
    (hB : ∀ i j, B i j = -B j i) :
    pfaffian R (m+1) B = ∑ j : Fin (2*m+1), B 0 j.succ *
      signedMaximalPfaffians R m (fun i j => B i.succ j.succ) j := by
  let φ := ExteriorAlgebra.map (dropFirst R (2*m+1))
  let l : Module.Dual R (CoordinateSpace R (Fin (2*(m+1)))) := Finsupp.lapply 0
  let C : Fin (2*m+1) → Fin (2*m+1) → R := fun i j => B i.succ j.succ
  let a : Fin (2*m+1) → R := fun i => B 0 i.succ
  have hι : ExteriorAlgebra.map (dropFirst R (2*m+1))
      (ExteriorAlgebra.ι R (coordinateVector R (B 0))) =
      ExteriorAlgebra.ι R (coordinateVector R a) := by
    rw [ExteriorAlgebra.map_apply_ι]
    congr 1
    exact dropFirst_coordinateVector R (2*m+1) (B 0)
  have hmap : φ (contraction R l (pfaffianForm R (m+1) B).val) =
      (multiplyVector R (2*m) (coordinateVector R a) (pfaffianForm R m C)).val := by
    change φ (contraction R l
      (invNat R (m+1).factorial • (twoForm R B)^(m+1))) = _
    dsimp only [φ, l]
    rw [map_smul, contraction_twoForm_pow R B hB 0 m]
    simp only [map_smul, smul_smul]
    rw [invNat_factorial_mul, map_mul]
    erw [hι]
    simp only [map_pow, dropFirst_twoForm]
    change invNat R m.factorial •
      (ExteriorAlgebra.ι R (coordinateVector R a) * (twoForm R C)^m) = _
    rw [← mul_smul_comm]
    rfl
  have htop := congrArg (fun x : CoordinateAlgebra R (Fin (2*(m+1))) =>
      φ (contraction R l x))
    (congrArg Subtype.val (top_scalar R (2*(m+1)) (pfaffianForm R (m+1) B)))
  change φ (contraction R l (pfaffianForm R (m+1) B).val) =
    φ (contraction R l (pfaffian R (m+1) B • (topVolume R (2*(m+1))).val)) at htop
  have htvol : φ (contraction R l (topVolume R (2*(m+1))).val) =
      (topVolume R (2*m+1)).val := dropFirst_contraction_topVolume R (2*m+1)
  simp only [map_smul, htvol, hmap] at htop
  have hforms : multiplyVector R (2*m) (coordinateVector R a) (pfaffianForm R m C) =
      pfaffian R (m+1) B • topVolume R (2*m+1) := Subtype.ext htop
  have hs := congrArg (topCoefficient R (2*m+1)) hforms
  rw [topCoefficient_multiplyVector R m C (fun i j => hB i.succ j.succ) a,
    map_smul, topCoefficient_topVolume, smul_eq_mul, mul_one] at hs
  exact hs.symm

theorem pfaffian_zero (B : Matrix (Fin (2*0)) (Fin (2*0)) R) : pfaffian R 0 B = 1 := by
  have h : pfaffianForm R 0 B = topVolume R 0 := by
    apply Subtype.ext
    simp [pfaffianForm, invNat, topVolume, exteriorPower.ιMulti_apply_coe,
      ExteriorAlgebra.ιMulti_zero_apply]
  rw [pfaffian, h, topCoefficient_topVolume]

/-- The normalization gives the upper-right entry for a two-by-two alternating matrix. -/
theorem pfaffian_one (B : Fin 2 → Fin 2 → R) (hB : ∀ i j, B i j = -B j i) :
    pfaffian R 1 B = B 0 1 := by
  rw [pfaffian_succ R 0 B hB]
  simp [signedMaximalPfaffians, pfaffian_zero]

section Polynomial

variable {K σ : Type*} [Field K] [CharZero K]

/-- Entries of common degree `e` give an even Pfaffian of degree `m*e`. -/
theorem pfaffian_isHomogeneous (m e : ℕ)
    (B : Fin (2*m) → Fin (2*m) → MvPolynomial σ K)
    (hB : ∀ i j, B i j = -B j i)
    (hdegree : ∀ i j, (B i j).IsHomogeneous e) :
    (pfaffian (MvPolynomial σ K) m B).IsHomogeneous (m*e) := by
  induction m with
  | zero =>
    rw [pfaffian_zero]
    simpa using MvPolynomial.isHomogeneous_C σ (1 : K)
  | succ m ih =>
    rw [pfaffian_succ (MvPolynomial σ K) m B hB]
    apply MvPolynomial.IsHomogeneous.sum
    intro j _
    have hminor := ih
      (fun k l => B (j.succAbove k).succ (j.succAbove l).succ)
      (fun k l => hB _ _) (fun k l => hdegree _ _)
    have hsign : ((-1 : MvPolynomial σ K)^j.val).IsHomogeneous 0 := by
      simpa only [map_pow, map_neg, map_one] using
        MvPolynomial.isHomogeneous_C σ ((-1 : K)^j.val)
    simpa [signedMaximalPfaffians, Nat.add_mul, Nat.add_comm, Nat.add_assoc] using
      (hdegree 0 j.succ).mul (hsign.mul hminor)

/-- Every signed maximal Pfaffian of an odd homogeneous matrix has degree `m*e`. -/
theorem signedMaximalPfaffians_isHomogeneous (m e : ℕ)
    (B : Matrix (Fin (2*m+1)) (Fin (2*m+1)) (MvPolynomial σ K))
    (hB : ∀ i j, B i j = -B j i)
    (hdegree : ∀ i j, (B i j).IsHomogeneous e) (i : Fin (2*m+1)) :
    (signedMaximalPfaffians (MvPolynomial σ K) m B i).IsHomogeneous (m*e) := by
  have hminor := pfaffian_isHomogeneous m e
    (fun k l => B (i.succAbove k) (i.succAbove l))
    (fun k l => hB _ _) (fun k l => hdegree _ _)
  have hsign : ((-1 : MvPolynomial σ K)^i.val).IsHomogeneous 0 := by
    simpa only [map_pow, map_neg, map_one] using
      MvPolynomial.isHomogeneous_C σ ((-1 : K)^i.val)
  simpa only [signedMaximalPfaffians, zero_add] using hsign.mul hminor

/-- For an odd alternating matrix of linear forms, its maximal Pfaffians
are homogeneous of degree `m`. -/
theorem signedMaximalPfaffians_linear (m : ℕ)
    (B : Matrix (Fin (2*m+1)) (Fin (2*m+1)) (MvPolynomial σ K))
    (hB : ∀ i j, B i j = -B j i)
    (hdegree : ∀ i j, (B i j).IsHomogeneous 1) (i : Fin (2*m+1)) :
    (signedMaximalPfaffians (MvPolynomial σ K) m B i).IsHomogeneous m := by
  simpa only [Nat.mul_one] using signedMaximalPfaffians_isHomogeneous m 1 B hB hdegree i

end Polynomial

end FrobergFour.Pfaffian

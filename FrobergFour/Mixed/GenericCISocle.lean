module

public import FrobergFour.Mixed.GenericFibre
public import FrobergFour.Mixed.GenericLefschetz
public import FrobergFour.Mixed.GradedTopMultiplication
public import FrobergFour.Mixed.MonomialCIDuality
public import FrobergFour.Mixed.MonomialCIHilbert
public import Mathlib.LinearAlgebra.Basis.Prod

/-! # The generic complete-intersection socle

Multiplication by the variables, together with independent copies of the
ideal image in the next degree, forms a polynomial matrix. Its rank shows
that socle concentration survives from coordinate powers to a generic
complete intersection with the same Hilbert function.
-/

@[expose] public section

noncomputable section

namespace FrobergFourMixed

open Matrix Module MvPolynomial
open scoped BigOperators Classical

variable {K : Type*} [Field K] {n : ℕ} {d : Fin n → ℕ}

def multiplyCoordinate (j : Fin n) (t : ℕ) : Forms K n t →ₗ[K] Forms K n (t + 1) where
  toFun p := ⟨p.val * X j, p.property.mul (isHomogeneous_X K j)⟩
  map_add' p q := Subtype.ext (add_mul p.val q.val (X j))
  map_smul' c p := Subtype.ext (smul_mul_assoc c p.val (X j))

@[simp]
theorem multiplyCoordinate_val (j : Fin n) (t : ℕ) (p : Forms K n t) :
    (multiplyCoordinate j t p).val = p.val * X j := rfl

abbrev SocleRow (n t : ℕ) := Σ _ : Fin n, Sym (Fin n) (t + 1)

abbrev SocleColumn (n : ℕ) (d : Fin n → ℕ) (t : ℕ) :=
  (Σ _ : Fin n, MultiplicationColumn n d (t + 1)) ⊕ Sym (Fin n) t

abbrev CofactorFamily (K : Type*) [Field K] (n : ℕ) (d : Fin n → ℕ) (t : ℕ) :=
  (i : Fin n) → Multipliers K n (d i) t

/-- The augmented map with a separate ideal-image input in each component. -/
def socleAugmentedMap (f : (i : Fin n) → Forms K n (d i)) (t : ℕ) :
    ((Fin n → CofactorFamily K n d (t + 1)) × Forms K n t) →ₗ[K]
      (Fin n → Forms K n (t + 1)) :=
  LinearMap.pi fun j =>
    ((multiplication f (t + 1)).comp (LinearMap.proj j)).comp (LinearMap.fst _ _ _) +
    (multiplyCoordinate j t).comp (LinearMap.snd _ _ _)

@[simp]
theorem socleAugmentedMap_apply (f : (i : Fin n) → Forms K n (d i)) (t : ℕ)
    (x : (Fin n → CofactorFamily K n d (t + 1)) × Forms K n t) (j : Fin n) :
    socleAugmentedMap f t x j = multiplication f (t + 1) (x.1 j) + multiplyCoordinate j t x.2 := rfl

def socleSourceBasis (K : Type*) [Field K] (n : ℕ) (d : Fin n → ℕ) (t : ℕ) :
    Basis (SocleColumn n d t) K ((Fin n → CofactorFamily K n d (t + 1)) × Forms K n t) :=
  (Pi.basis fun _ : Fin n => sourceBasis K n d (t + 1)).prod (formsBasis K n t)

def socleTargetBasis (K : Type*) [Field K] (n : ℕ) (t : ℕ) :
    Basis (SocleRow n t) K (Fin n → Forms K n (t + 1)) :=
  Pi.basis fun _ : Fin n => formsBasis K n (t + 1)

/-- The universal matrix of the augmented socle test. -/
def universalSocleAugmentedMatrix (R : Type*) [CommSemiring R] (n : ℕ)
    (d : Fin n → ℕ) (t : ℕ) : Matrix (SocleRow n t) (SocleColumn n d t)
      (MvPolynomial (CoefficientIndex n d) R) :=
  fun row col => match col with
    | Sum.inl c => if row.1 = c.1 then universalMultiplicationMatrix R n d (t + 1) row.2 c.2 else 0
    | Sum.inr c => if monomialExponent n t c + Finsupp.single row.1 1 =
        monomialExponent n (t + 1) row.2 then 1 else 0

theorem universalSocleAugmentedMatrix_specialization {R : Type*} [CommSemiring R]
    (φ : R →+* K) (a : CoefficientIndex n d → K) (t : ℕ) :
    (universalSocleAugmentedMatrix R n d t).map (eval₂ φ a) =
      (socleAugmentedMap (coefficientForms K n d a) t).toMatrix
        (socleSourceBasis K n d t) (socleTargetBasis K n t) := by
  ext row col
  simp only [Matrix.map_apply, LinearMap.toMatrix_apply, socleTargetBasis, Pi.basis_repr,
    socleAugmentedMap_apply]
  cases col with
  | inl c =>
    simp only [socleSourceBasis, Basis.prod_apply_inl_fst, Basis.prod_apply_inl_snd, map_zero,
      add_zero, Pi.basis_apply, universalSocleAugmentedMatrix]
    by_cases h : row.1 = c.1
    · have hd :
          (Pi.single c.1 (sourceBasis K n d (t + 1) c.2) : Fin n → CofactorFamily K n d (t + 1)) row.1 =
            sourceBasis K n d (t + 1) c.2 := by
        rw [h, Pi.single_eq_same]
      rw [ite_eq_left h, hd]
      have hh := congrFun₂ (universalMultiplicationMatrix_specialization_eq_toMatrix φ (t + 1) a)
        row.2 c.2
      simpa only [Matrix.map_apply, LinearMap.toMatrix_apply] using hh
    · simp [h]
  | inr c =>
    simp only [socleSourceBasis, Basis.prod_apply_inr_fst, Basis.prod_apply_inr_snd, Pi.zero_apply,
      map_zero, zero_add, universalSocleAugmentedMatrix, ← Basis.equivFun_apply,
      formsBasis_equivFun_coeff, multiplyCoordinate_val, formsBasis_val]
    rw [X, monomial_mul_monomial, one_mul, coeff_monomial]
    split_ifs with h <;> simp

theorem universalSocleAugmentedMatrix_specialization_rank {R : Type*} [CommSemiring R]
    (φ : R →+* K) (a : CoefficientIndex n d → K) (t : ℕ) :
    ((universalSocleAugmentedMatrix R n d t).map (eval₂ φ a)).rank =
      finrank K (socleAugmentedMap (coefficientForms K n d a) t).range := by
  rw [universalSocleAugmentedMatrix_specialization,
    Matrix.rank_eq_finrank_range_toLin _ (socleTargetBasis K n t) (socleSourceBasis K n d t),
    Matrix.toLin_toMatrix]

/-- The classes obtained by multiplying an input by each coordinate variable. -/
def coordinateQuotientMap (f : (i : Fin n) → Forms K n (d i)) (t : ℕ) :
    Forms K n t →ₗ[K] (Fin n → (Poly K n ⧸ degreeIdeal K n d f)) :=
  LinearMap.pi fun j =>
    (formToRingQuotient K n (degreeIdeal K n d f) (t + 1)).comp (multiplyCoordinate j t)

@[simp] theorem coordinateQuotientMap_apply (f : (i : Fin n) → Forms K n (d i)) (t : ℕ)
    (p : Forms K n t) (j : Fin n) :
    coordinateQuotientMap f t p j = Ideal.Quotient.mk (degreeIdeal K n d f) (p.val * X j) := rfl

theorem ker_formToRingQuotient_le_ker_coordinateQuotientMap
    (f : (i : Fin n) → Forms K n (d i)) (t : ℕ) :
    (formToRingQuotient K n (degreeIdeal K n d f) t).ker ≤ (coordinateQuotientMap f t).ker := by
  intro p hp
  have hp' : p.val ∈ degreeIdeal K n d f := Ideal.Quotient.eq_zero_iff_mem.mp hp
  apply LinearMap.mem_ker.mpr
  funext j
  simpa only [coordinateQuotientMap_apply, Pi.zero_apply, Ideal.Quotient.eq_zero_iff_mem] using
    Ideal.mul_mem_right _ _ hp'

private def productKernelEquiv (V W : Type*) [AddCommGroup V] [Module K V] [AddCommGroup W]
    [Module K W] (q : V →ₗ[K] W) :
    (Fin n → q.ker) ≃ₗ[K] (q.compLeft (Fin n)).ker where
  toFun x := ⟨fun i => x i, by
    apply LinearMap.mem_ker.mpr
    exact funext fun i => LinearMap.mem_ker.mp (x i).property⟩
  invFun x i := ⟨x.val i, congrFun (LinearMap.mem_ker.mp x.property) i⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

set_option backward.isDefEq.respectTransparency false in
/-- The augmented rank is the fixed ideal-image rank plus the actual rank
of the coordinate multiplication test on the quotient. -/
theorem finrank_socleAugmentedMap_range (f : (i : Fin n) → Forms K n (d i)) (t : ℕ) :
    finrank K (socleAugmentedMap f t).range =
      n * finrank K (formToRingQuotient K n (degreeIdeal K n d f) (t + 1)).ker +
        finrank K (coordinateQuotientMap f t).range := by
  let I := degreeIdeal K n d f
  let q := formToRingQuotient K n I (t + 1)
  let Q := q.compLeft (Fin n)
  let A := socleAugmentedMap f t
  let H := A.range
  let B := coordinateQuotientMap f t
  have hkill (c : CofactorFamily K n d (t + 1)) : q (multiplication f (t + 1) c) = 0 := by
    apply LinearMap.mem_ker.mp
    rw [← range_multiplication_eq_ker]
    exact LinearMap.mem_range_self _ _
  have hKer : Q.ker ≤ H := by
    intro x hx
    have hin (j : Fin n) : x j ∈ (multiplication f (t + 1)).range := by
      rw [range_multiplication_eq_ker]
      exact congrFun (LinearMap.mem_ker.mp hx) j
    choose c hc using hin
    refine ⟨(c, 0), ?_⟩
    funext j
    simp [A, hc]
  have hRange : (Q.domRestrict H).range = B.range := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      obtain ⟨c, hc⟩ := x.property
      refine ⟨c.2, ?_⟩
      funext j
      change q (multiplyCoordinate j t c.2) = q (x.val j)
      rw [← congrFun hc j, socleAugmentedMap_apply, map_add, hkill, zero_add]
    · rintro ⟨x, rfl⟩
      refine ⟨⟨A (0, x), LinearMap.mem_range_self _ _⟩, ?_⟩
      funext j
      change q (A (0, x) j) = q (multiplyCoordinate j t x)
      simp [A]
  have hdim := LinearMap.finrank_range_add_finrank_ker (K := K) (V := ↥H)
    (V₂ := Fin n → Poly K n ⧸ I) (Q.domRestrict H)
  rw [hRange, LinearMap.ker_domRestrict, (Submodule.comapSubtypeEquivOfLe hKer).finrank_eq] at hdim
  have hQ : finrank K Q.ker = n * finrank K q.ker := by
    rw [← (productKernelEquiv (n := n) _ _ q).finrank_eq, Module.finrank_pi_fintype]
    simp
  rw [hQ, add_comm] at hdim
  exact hdim.symm

/-- Any standard monomial below the top degree can still be multiplied by
one of the variables without entering the monomial ideal. -/
theorem monomialCI_not_all_variables_kill {t : ℕ} (p : Forms K n t)
    (ht : t < MonomialCI.topDegree d) (hp : p.val ∉ MonomialCI.ideal K d) :
    ∃ j : Fin n, p.val * X j ∉ MonomialCI.ideal K d := by
  rw [MonomialCI.mem_ideal] at hp
  push Not at hp
  obtain ⟨a, ha, hab⟩ := hp
  have hdeg : a.degree = t := by
    rw [Finsupp.degree_eq_weight_one]
    exact p.property ((mem_support_iff).mp ha)
  have hle (i : Fin n) : a i ≤ d i - 1 := by
    have := hab i
    omega
  have hj : ∃ j : Fin n, a j < d j - 1 := by
    by_contra! h
    have hEq (i : Fin n) : a i = d i - 1 := le_antisymm (hle i) (h i)
    rw [Finsupp.degree_eq_sum, Finset.sum_congr rfl (fun i _ => hEq i)] at hdeg
    exact (Nat.ne_of_gt ht) hdeg
  obtain ⟨j, hj⟩ := hj
  refine ⟨j, ?_⟩
  rw [MonomialCI.mem_ideal]
  intro h
  have hb : a + Finsupp.single j 1 ∈ (p.val * X j).support := by
    simpa only [mem_support_iff, coeff_mul_X] using ha
  obtain ⟨i, hi⟩ := h _ hb
  by_cases hji : i = j
  · subst i
    simp [Finsupp.add_apply] at hi
    omega
  · simp [Finsupp.add_apply, hji] at hi
    have hb' := hab i
    omega

private theorem monomialCI_ker_coordinateQuotientMap (d : Fin n → ℕ) (t : ℕ)
    (ht : t < MonomialCI.topDegree d) :
    let f := MonomialCI.coordinatePowerTuple K (Function.Embedding.refl (Fin n)) d
    (coordinateQuotientMap f t).ker = (formToRingQuotient K n (degreeIdeal K n d f) t).ker := by
  dsimp only
  apply le_antisymm ?_ (ker_formToRingQuotient_le_ker_coordinateQuotientMap _ _)
  intro p hp
  apply LinearMap.mem_ker.mpr
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  rw [MonomialCI.degreeIdeal_coordinatePowerTuple_refl]
  by_contra hn
  obtain ⟨j, hj⟩ := monomialCI_not_all_variables_kill p ht hn
  apply hj
  have h := congrFun (LinearMap.mem_ker.mp hp) j
  rw [coordinateQuotientMap_apply, Pi.zero_apply] at h
  exact MonomialCI.degreeIdeal_coordinatePowerTuple_refl K d ▸ Ideal.Quotient.eq_zero_iff_mem.mp h

/-- A rank improvement at fixed adjacent Hilbert dimensions preserves
injectivity of the multiplication test on the quotient. -/
theorem ker_coordinateQuotientMap_of_rank_le {L : Type*} [Field L]
    (f : (i : Fin n) → Forms K n (d i)) (g : (i : Fin n) → Forms L n (d i)) (t : ℕ)
    (hf : (coordinateQuotientMap f t).ker = (formToRingQuotient K n (degreeIdeal K n d f) t).ker)
    (hdim : ∀ v, hilbertFunction L n (degreeIdeal L n d g) v = hilbertFunction K n (degreeIdeal K n d f) v)
    (hrank : finrank K (socleAugmentedMap f t).range ≤ finrank L (socleAugmentedMap g t).range) :
    (coordinateQuotientMap g t).ker = (formToRingQuotient L n (degreeIdeal L n d g) t).ker := by
  have hk (v : ℕ) :
      finrank L (formToRingQuotient L n (degreeIdeal L n d g) v).ker =
        finrank K (formToRingQuotient K n (degreeIdeal K n d f) v).ker := by
    have hL := (formToRingQuotient L n (degreeIdeal L n d g) v).finrank_range_add_finrank_ker
    have hK := (formToRingQuotient K n (degreeIdeal K n d f) v).finrank_range_add_finrank_ker
    change hilbertFunction L n (degreeIdeal L n d g) v + _ = _ at hL
    change hilbertFunction K n (degreeIdeal K n d f) v + _ = _ at hK
    rw [hdim v, finrank_forms] at hL
    rw [finrank_forms] at hK
    exact Nat.add_left_cancel (hL.trans hK.symm)
  rw [finrank_socleAugmentedMap_range, finrank_socleAugmentedMap_range, hk (t + 1),
    Nat.add_le_add_iff_left] at hrank
  have hL := (coordinateQuotientMap g t).finrank_range_add_finrank_ker
  have hK := (coordinateQuotientMap f t).finrank_range_add_finrank_ker
  rw [hf, ← hk t, finrank_forms] at hK
  rw [finrank_forms] at hL
  exact (Submodule.eq_of_le_of_finrank_le (ker_formToRingQuotient_le_ker_coordinateQuotientMap g t)
    (by omega)).symm

/-- The socle of a generic zero-dimensional complete intersection has no
elements below the top degree. -/
theorem genericCI_ker_coordinateQuotientMap (hn : 0 < n) (d : Fin n → ℕ) (t : ℕ)
    (ht : t < MonomialCI.topDegree d) :
    let L := GenericField n d
    let f := coefficientForms L n d (genericCoefficients n d)
    (coordinateQuotientMap f t).ker = (formToRingQuotient L n (degreeIdeal L n d f) t).ker := by
  dsimp only
  let L := GenericField n d
  let g := coefficientForms L n d (genericCoefficients n d)
  let e : Fin n ↪ Fin n := Function.Embedding.refl (Fin n)
  let f := MonomialCI.coordinatePowerTuple ℚ e d
  let a : CoefficientIndex n d → ℚ := fun p => (formsBasis ℚ n (d p.1)).equivFun (f p.1) p.2
  have hf : coefficientForms ℚ n d a = f := by
    funext j
    exact (formsBasis ℚ n (d j)).equivFun.symm_apply_apply (f j)
  have hr := specialization_rank_le_fraction_rank (F := L)
    (universalSocleAugmentedMatrix ℚ n d t) (RingHom.id ℚ) a
  rw [universalSocleAugmentedMatrix_specialization_rank, hf, ← eval₂_genericCoefficients_eq,
    universalSocleAugmentedMatrix_specialization_rank] at hr
  have hdim (v : ℕ) : hilbertFunction L n (degreeIdeal L n d g) v =
      hilbertFunction ℚ n (degreeIdeal ℚ n d f) v := by
    have hg := genericHilbertFunction_eq_coefficient_of_le hn (le_refl n) d v
    have hf := MonomialCI.coordinatePower_hilbertFunction_coefficient ℚ hn e d v
    exact_mod_cast hg.trans hf.symm
  exact ker_coordinateQuotientMap_of_rank_le f g t (monomialCI_ker_coordinateQuotientMap d t ht) hdim hr

/-- The complete-intersection top dimension and vanishing above it. -/
theorem genericCI_hilbert_top (hn : 0 < n) (d : Fin n → ℕ) (hd : ∀ i, 0 < d i) :
    let s := MonomialCI.topDegree d
    genericHilbertFunction n d s = 1 ∧ ∀ t : ℕ, s < t → genericHilbertFunction n d t = 0 := by
  dsimp only
  let s := MonomialCI.topDegree d
  have he (t : ℕ) : genericHilbertFunction n d t = hilbertFunction ℚ n (MonomialCI.ideal ℚ d) t := by
    let e : Fin n ↪ Fin n := Function.Embedding.refl (Fin n)
    have hg := genericHilbertFunction_eq_coefficient_of_le hn (le_refl n) d t
    have hf := MonomialCI.coordinatePower_hilbertFunction_coefficient ℚ hn e d t
    rw [MonomialCI.degreeIdeal_coordinatePowerTuple_refl] at hf
    exact_mod_cast hg.trans hf.symm
  constructor
  · rw [he]
    change finrank ℚ (MonomialCI.DegreePiece ℚ d s) = 1
    have hcard := Fintype.card_congr (MonomialCI.complementStandardEquiv d 0 (Nat.zero_le _))
    rw [Nat.sub_zero] at hcard
    rw [MonomialCI.finrank_degreePiece, ← hcard]
    let z : MonomialCI.Standard d 0 := ⟨⟨0, by simp⟩, fun i => by simpa using hd i⟩
    let _ : Unique (MonomialCI.Standard d 0) :=
      { default := z, uniq := fun a =>
          Subtype.ext (Subtype.ext ((Finsupp.degree_eq_zero_iff _).mp a.val.property)) }
    exact Fintype.card_unique
  · intro t ht
    rw [he]
    change finrank ℚ (MonomialCI.DegreePiece ℚ d t) = 0
    let _ : Subsingleton (MonomialCI.DegreePiece ℚ d t) :=
      ⟨fun a b => (MonomialCI.degreePiece_zero_of_top_lt ℚ d t ht a).trans
        (MonomialCI.degreePiece_zero_of_top_lt ℚ d t ht b).symm⟩
    exact Module.finrank_zero_of_subsingleton

/-- Nondegeneracy of the top pairing follows from the absence of lower-degree socle elements. -/
theorem exists_top_multiplier_of_coordinate_kernels (f : (i : Fin n) → Forms K n (d i))
    (s : ℕ) (hker : ∀ i < s, (coordinateQuotientMap f i).ker =
      (formToRingQuotient K n (degreeIdeal K n d f) i).ker) (t : ℕ) (ht : t ≤ s) :
    let I := degreeIdeal K n d f
    ∀ p : Forms K n t, p.val ∉ I → ∃ q : Forms K n (s - t), p.val * q.val ∉ I := by
  dsimp only
  let I := degreeIdeal K n d f
  let φ := Ideal.Quotient.mk I
  intro p hp
  have hbelow : ∀ i : ℕ, i < s → ∀ a : Forms K n i, φ a.val ≠ 0 →
      ∃ b : Forms K n 1, φ a.val * φ b.val ≠ 0 := by
    intro i hi a ha
    by_contra! hall
    apply ha
    have haKer : a ∈ (coordinateQuotientMap f i).ker := by
      apply LinearMap.mem_ker.mpr
      funext j
      rw [coordinateQuotientMap_apply, Pi.zero_apply, map_mul]
      exact hall ⟨X j, isHomogeneous_X K j⟩
    rw [hker i hi] at haKer
    exact LinearMap.mem_ker.mp haKer
  obtain ⟨q, hq⟩ := exists_top_homogeneous_multiplier
    (homogeneousSubmodule (Fin n) K) φ s hbelow t ht p
    (fun h => hp (Ideal.Quotient.eq_zero_iff_mem.mp h))
  refine ⟨q, fun h => hq ?_⟩
  rw [← map_mul]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr h

/-- Any nonzero homogeneous class in a generic complete intersection has a
complementary multiplier giving a nonzero class in the top degree. -/
theorem genericCI_exists_top_multiplier (hn : 0 < n) (d : Fin n → ℕ)
    (t : ℕ) (ht : t ≤ MonomialCI.topDegree d) :
    let L := GenericField n d
    let f := coefficientForms L n d (genericCoefficients n d)
    let I := degreeIdeal L n d f
    ∀ p : Forms L n t, p.val ∉ I →
      ∃ q : Forms L n (MonomialCI.topDegree d - t), p.val * q.val ∉ I :=
  exists_top_multiplier_of_coordinate_kernels _ _ (genericCI_ker_coordinateQuotientMap hn d) t ht

end FrobergFourMixed

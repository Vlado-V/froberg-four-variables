module

public import FrobergFour.Mixed.TernaryDegeneration
public import FrobergFour.Mixed.TernaryIdealLeading
public import Mathlib.Data.Fin.VecNotation

/-! The diagonal variable substitution realizes the finite weight deformation. -/

@[expose] public section

noncomputable section

namespace FrobergFour.Mixed.Ternary

open FrobergFourMixed MvPolynomial
open scoped BigOperators

variable {K : Type*} [Field K]

/-- Variable weights that realize reverse lexicographic order in degree `k`. -/
def ternaryVariableWeight (k : ℕ) (i : Fin 3) : ℕ := ![0, k + 1, k + 2] i

/-- The weighted diagonal scaling of the three variables. -/
def ternaryScale (k : ℕ) (s : K) : Poly K 3 →ₐ[K] Poly K 3 :=
  MvPolynomial.aeval fun i => C (s ^ ternaryVariableWeight k i) * X i

theorem ternaryScale_monomial (k : ℕ) (s : K) (d : Fin 3 →₀ ℕ) (a : K) :
    ternaryScale k s (monomial d a) =
      monomial d (s ^ ((k + 1) * d 1 + (k + 2) * d 2) * a) := by
  classical
  rw [ternaryScale, aeval_monomial]
  change C a * d.prod (fun i n => (C (s ^ ternaryVariableWeight k i) * X i) ^ n) = _
  simp_rw [mul_pow, ← map_pow]
  unfold Finsupp.prod
  rw [Finset.prod_mul_distrib, ← map_prod, prod_X_pow_eq_monomial, ← mul_assoc,
    ← map_mul, C_mul_monomial, mul_one, mul_comm a]
  congr 2
  rw [← Finsupp.prod, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_three]
  change (s ^ 0) ^ d 0 * (s ^ (k + 1)) ^ d 1 * (s ^ (k + 2)) ^ d 2 = _
  rw [pow_zero, one_pow, one_mul, ← pow_mul, ← pow_mul, ← pow_add]

theorem ternaryScale_coeff (k : ℕ) (s : K) (f : Poly K 3) (d : Fin 3 →₀ ℕ) :
    (ternaryScale k s f).coeff d = s ^ ((k + 1) * d 1 + (k + 2) * d 2) * f.coeff d := by
  classical
  conv_lhs => rw [f.as_sum]
  simp only [map_sum, ternaryScale_monomial, coeff_sum, coeff_monomial]
  by_cases h : d ∈ f.support
  · rw [Finset.sum_eq_single_of_mem d h]
    · simp
    · intro e _ hed
      rw [ite_eq_right hed]
  · rw [notMem_support_iff.mp h, mul_zero]
    apply Finset.sum_eq_zero
    intro e he
    have hed : e ≠ d := fun heq => h (heq ▸ he)
    rw [ite_eq_right hed]

theorem ternaryScale_cellCoeff (k : ℕ) (s : K) (f : Poly K 3) (p : MonomialCell k) :
    (ternaryScale k s f).coeff p.exponent = s ^ ternaryCellWeight k p * f.coeff p.exponent := by
  rw [ternaryScale_coeff, ternaryCellWeight_exponents]

theorem ternaryScale_isHomogeneous (k : ℕ) (s : K) {f : Poly K 3} {t : ℕ}
    (hf : f.IsHomogeneous t) : (ternaryScale k s f).IsHomogeneous t := by
  intro d hd
  apply hf
  rw [ternaryScale_coeff] at hd
  exact right_ne_zero_of_mul hd

/-- The substitution preserves the degree of every homogeneous form. -/
def ternaryScaleForm (k : ℕ) (s : K) {t : ℕ} (f : Forms K 3 t) : Forms K 3 t :=
  ⟨ternaryScale k s f.val, ternaryScale_isHomogeneous k s f.property⟩

@[simp] theorem ternaryFormsCoefficients_scale (k : ℕ) (s : K) (f : Forms K 3 k)
    (p : MonomialCell k) : ternaryFormsCoefficients K k (ternaryScaleForm k s f) p =
      s ^ ternaryCellWeight k p * ternaryFormsCoefficients K k f p :=
  ternaryScale_cellCoeff k s f.val p

theorem ternaryScale_degreeIdeal (k : ℕ) (s : K) {r : ℕ} {d : Fin r → ℕ}
    (f : (i : Fin r) → Forms K 3 (d i)) :
    (degreeIdeal K 3 d f).map (ternaryScale k s).toRingHom =
      degreeIdeal K 3 d (fun i => ternaryScaleForm k s (f i)) := by
  rw [degreeIdeal, degreeIdeal, Ideal.map_span, ← Set.range_comp']
  rfl

/-- A weighted coefficient vector belongs to the actual transformed ideal. -/
theorem ternaryScale_coefficientSpace {I : Ideal (Poly K 3)} {k : ℕ} (s : K)
    {a : MonomialCell k → K} (ha : a ∈ idealCoefficientSpace I k) :
    (fun p => s ^ ternaryCellWeight k p * a p) ∈
      idealCoefficientSpace (I.map (ternaryScale k s).toRingHom) k := by
  let f := (ternaryFormsCoefficients K k).symm a
  have hf : f.val ∈ I := mem_idealCoefficientSpace_iff.mp ha
  have hscale : (ternaryScaleForm k s f).val ∈ I.map (ternaryScale k s).toRingHom :=
    Ideal.mem_map_of_mem _ hf
  have hcoeff : (fun p => s ^ ternaryCellWeight k p * a p) =
      ternaryFormsCoefficients K k (ternaryScaleForm k s f) := by
    funext p
    rw [ternaryFormsCoefficients_scale]
    simp [f]
  rw [hcoeff, mem_idealCoefficientSpace_iff, LinearEquiv.symm_apply_apply]
  exact hscale

theorem ternaryScale_mul_apply (k : ℕ) (s t : K) (f : Poly K 3) :
    ternaryScale k (s * t) f = ternaryScale k s (ternaryScale k t f) := by
  apply MvPolynomial.ext
  intro d
  simp only [ternaryScale_coeff, mul_pow, mul_assoc]

@[simp] theorem ternaryScale_one_apply (k : ℕ) (f : Poly K 3) : ternaryScale k 1 f = f := by
  apply MvPolynomial.ext
  intro d
  simp [ternaryScale_coeff]

theorem ternaryScale_inv_apply (k : ℕ) {s : K} (hs : s ≠ 0) (f : Poly K 3) :
    ternaryScale k s⁻¹ (ternaryScale k s f) = f := by
  rw [← ternaryScale_mul_apply, inv_mul_cancel₀ hs, ternaryScale_one_apply]

theorem ternaryScale_apply_inv (k : ℕ) {s : K} (hs : s ≠ 0) (f : Poly K 3) :
    ternaryScale k s (ternaryScale k s⁻¹ f) = f := by
  rw [← ternaryScale_mul_apply, mul_inv_cancel₀ hs, ternaryScale_one_apply]

theorem ternaryScale_injective (k : ℕ) {s : K} (hs : s ≠ 0) :
    Function.Injective (ternaryScale k s) :=
  (show Function.LeftInverse (ternaryScale k s⁻¹) (ternaryScale k s) from
    ternaryScale_inv_apply k hs).injective

theorem ternaryScale_surjective (k : ℕ) {s : K} (hs : s ≠ 0) :
    Function.Surjective (ternaryScale k s) :=
  fun f => ⟨ternaryScale k s⁻¹ f, ternaryScale_apply_inv k hs f⟩

theorem mem_ternaryScale_ideal_iff {I : Ideal (Poly K 3)} (k : ℕ) {s : K} (hs : s ≠ 0)
    {f : Poly K 3} : f ∈ I.map (ternaryScale k s).toRingHom ↔ ternaryScale k s⁻¹ f ∈ I := by
  rw [Ideal.mem_map_iff_of_surjective (ternaryScale k s).toRingHom (ternaryScale_surjective k hs)]
  constructor
  · rintro ⟨g, hg, rfl⟩
    change ternaryScale k s⁻¹ (ternaryScale k s g) ∈ I
    rwa [ternaryScale_inv_apply k hs]
  · intro hf
    exact ⟨ternaryScale k s⁻¹ f, hf, ternaryScale_apply_inv k hs f⟩

theorem ternaryScale_support (k : ℕ) {s : K} (hs : s ≠ 0) (f : Poly K 3) :
    (ternaryScale k s f).support = f.support := by
  classical
  ext d
  simp [mem_support_iff, ternaryScale_coeff, pow_ne_zero _ hs]

theorem ternaryScale_leadingExponent (k : ℕ) {s : K} (hs : s ≠ 0) (f : Poly K 3) :
    ternaryRevLex.degree (ternaryScale k s f) = ternaryRevLex.degree f := by
  unfold MonomialOrder.degree
  rw [ternaryScale_support k hs]

/-- Nonzero diagonal scaling preserves the homogeneous leading exponent set. -/
theorem homogeneousLeadingExponents_ternaryScale (I : Ideal (Poly K 3)) (k : ℕ)
    {s : K} (hs : s ≠ 0) :
    homogeneousLeadingExponents (I.map (ternaryScale k s).toRingHom) =
      homogeneousLeadingExponents I := by
  ext e
  constructor
  · rintro ⟨f, hfI, hf0, hfH, hfLead⟩
    refine ⟨ternaryScale k s⁻¹ f, (mem_ternaryScale_ideal_iff k hs).mp hfI, ?_,
      ternaryScale_isHomogeneous k _ hfH, (ternaryScale_leadingExponent k (inv_ne_zero hs) f).trans hfLead⟩
    exact fun h => hf0 ((ternaryScale_injective k (inv_ne_zero hs)) (by simpa using h))
  · rintro ⟨f, hfI, hf0, hfH, hfLead⟩
    refine ⟨ternaryScale k s f, Ideal.mem_map_of_mem _ hfI, ?_,
      ternaryScale_isHomogeneous k s hfH, (ternaryScale_leadingExponent k hs f).trans hfLead⟩
    exact fun h => hf0 ((ternaryScale_injective k hs) (by simpa using h))

/-- The weight degree and the degree of the measured Hilbert function may differ. -/
theorem hilbertFunction_ternaryScale (I : Ideal (Poly K 3)) (k t : ℕ) {s : K} (hs : s ≠ 0) :
    hilbertFunction K 3 (I.map (ternaryScale k s).toRingHom) t = hilbertFunction K 3 I t := by
  have hlead : leadingCoordinates (idealCoefficientSpace (I.map (ternaryScale k s).toRingHom) t) =
      leadingCoordinates (idealCoefficientSpace I t) := by
    ext p
    rw [mem_leadingCoordinates_ideal_iff, mem_leadingCoordinates_ideal_iff,
      homogeneousLeadingExponents_ternaryScale I k hs]
  rw [hilbertFunction_eq_card_standardCells, hilbertFunction_eq_card_standardCells, hlead]

end FrobergFour.Mixed.Ternary

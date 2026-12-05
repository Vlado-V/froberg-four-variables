module

public import FrobergFour.Mixed.CoordinateSection
public import FrobergFour.Mixed.GenericRegular
import Mathlib.Algebra.CharP.Algebra

/-! Restricting a universal form to the coordinate hyperplane retains
precisely the independent coefficients on monomials that omit the first
variable. For the generic complete-intersection tuple with one fewer equation
than variables, the marked coordinate is regular on the graded quotient. -/

@[expose] public section

noncomputable section

open scoped BigOperators

namespace FrobergFourMixed

open MvPolynomial Module

variable {K : Type*} [Field K] {n r : ℕ} {d : Fin r → ℕ}

theorem exponent_cons_zero_degree (m : Fin n →₀ ℕ) :
    (m.cons 0).degree = m.degree := by
  rw [Finsupp.degree_eq_sum, Fin.sum_univ_succ, Finsupp.degree_eq_sum]
  simp

/-- Regard a monomial of the hyperplane as a monomial of the ambient space. -/
def coordinateMonomialIndex (n t : ℕ) : Sym (Fin n) t ↪ Sym (Fin (n + 1)) t where
  toFun m :=
    (Sym.equivNatSum (Fin (n + 1)) t).symm
      ⟨(monomialExponent n t m).cons 0,
        (exponent_cons_zero_degree _).trans ((Sym.equivNatSum (Fin n) t m).property)⟩
  inj' := by
    intro m m' h
    apply monomialExponent_injective n t
    apply Finsupp.cons_right_injective 0
    exact congrArg Subtype.val ((Sym.equivNatSum (Fin (n + 1)) t).symm.injective h)

theorem monomialExponent_coordinateMonomialIndex (n t : ℕ) (m : Sym (Fin n) t) :
    monomialExponent (n + 1) t (coordinateMonomialIndex n t m) =
      (monomialExponent n t m).cons 0 := by
  exact congrArg Subtype.val ((Sym.equivNatSum (Fin (n + 1)) t).apply_symm_apply
    ⟨(monomialExponent n t m).cons 0,
      (exponent_cons_zero_degree _).trans ((Sym.equivNatSum (Fin n) t m).property)⟩)

/-- The coefficient indices retained by restriction to the coordinate hyperplane. -/
def coordinateCoefficientIndex (n : ℕ) (d : Fin r → ℕ) :
    CoefficientIndex n d ↪ CoefficientIndex (n + 1) d where
  toFun im := ⟨im.1, coordinateMonomialIndex n (d im.1) im.2⟩
  inj' := by
    rintro ⟨i,m⟩ ⟨j,m'⟩ h
    have hij : i = j := congrArg Sigma.fst h
    subst j
    exact congrArg (Sigma.mk i) ((coordinateMonomialIndex _ _).injective
      (eq_of_heq (Sigma.ext_iff.mp h).2))

theorem coordinateSectionForms_coefficientForms (a : CoefficientIndex (n + 1) d → K)
    (i : Fin r) :
    coordinateSectionForms n (d i) (coefficientForms K (n + 1) d a i) =
      coefficientForms K n d (a ∘ coordinateCoefficientIndex n d) i := by
  apply (formsBasis K n (d i)).equivFun.injective
  funext m
  rw [formsBasis_equivFun_coeff, coordinateSectionForms_val, coordinateSection_eq_coeff,
    finSuccEquiv_coeff_coeff, ← monomialExponent_coordinateMonomialIndex, ← formsBasis_equivFun_coeff]
  simp only [coefficientForms, LinearEquiv.apply_symm_apply, Function.comp_apply,
    coordinateCoefficientIndex]
  rfl

theorem coordinateSection_map_degreeIdeal (f : (i : Fin r) → Forms K (n + 1) (d i)) :
    (degreeIdeal K (n + 1) d f).map (coordinateSection n).toRingHom =
      degreeIdeal K n d (fun i => coordinateSectionForms n (d i) (f i)) := by
  unfold degreeIdeal
  rw [Ideal.map_span]
  congr 1
  ext p
  constructor
  · rintro ⟨_, ⟨i, rfl⟩, hi⟩
    exact ⟨i, hi⟩
  · rintro ⟨i, rfl⟩
    exact ⟨(f i).val, ⟨i, rfl⟩, rfl⟩

theorem coordinateSection_preimage_degreeIdeal (f : (i : Fin r) → Forms K (n + 1) (d i)) :
    (degreeIdeal K n d (fun i => coordinateSectionForms n (d i) (f i))).comap
        (coordinateSection n).toRingHom =
      Ideal.span {X 0} ⊔ degreeIdeal K (n + 1) d f := by
  have hsurj : Function.Surjective (coordinateSection (K := K) n).toRingHom :=
    coordinateSection_surjective n
  rw [← coordinateSection_map_degreeIdeal, Ideal.comap_map_of_surjective _ hsurj,
    ← RingHom.ker_eq_comap_bot, coordinateSection_ker, sup_comm]

/-- Adjoining the first coordinate kills a grade exactly when the restricted
quotient has zero in that grade. -/
theorem hilbertFunction_adjoin_coordinate_eq_zero_iff
    (f : (i : Fin r) → Forms K (n + 1) (d i)) (t : ℕ) :
    hilbertFunction K (n + 1) (Ideal.span {X 0} ⊔ degreeIdeal K (n + 1) d f) t = 0 ↔
      hilbertFunction K n (degreeIdeal K n d (fun i => coordinateSectionForms n (d i) (f i))) t = 0 := by
  rw [hilbertFunction_eq_zero_iff, hilbertFunction_eq_zero_iff,
    ← coordinateSection_preimage_degreeIdeal]
  let J := degreeIdeal K n d (fun i => coordinateSectionForms n (d i) (f i))
  change (∀ p : Forms K (n + 1) t, (coordinateSectionForms n t p).val ∈ J) ↔
    ∀ p : Forms K n t, p.val ∈ J
  exact ((coordinateSectionForms_surjective (K := K) n t).forall
    (p := fun q : Forms K n t => q.val ∈ J)).symm

/-- The actual homogeneous restriction of the universal ambient tuple has the
same Hilbert function as a universal tuple in one fewer variable. -/
theorem genericHilbertFunction_coordinateSection (n : ℕ) (d : Fin r → ℕ) (t : ℕ) :
    let F := GenericField (n + 1) d
    let f := coefficientForms F (n + 1) d (genericCoefficients (n + 1) d)
    hilbertFunction F n (degreeIdeal F n d (fun i => coordinateSectionForms n (d i) (f i))) t =
      genericHilbertFunction n d t := by
  let F := GenericField (n + 1) d
  let a := genericCoefficients (n + 1) d
  let e := coordinateCoefficientIndex n d
  let R := MvPolynomial (CoefficientIndex (n + 1) d) ℚ
  let : CharZero F := charZero_of_injective_algebraMap (algebraMap ℚ F).injective
  obtain ⟨D, hD, htest⟩ := genericHilbertFunction_principal_open d t
  change hilbertFunction F n (degreeIdeal F n d
    (fun i => coordinateSectionForms n (d i) (coefficientForms F (n + 1) d a i))) t = _
  simp only [coordinateSectionForms_coefficientForms]
  apply htest F (a ∘ e)
  have heval : eval₂Hom (algebraMap ℚ F) a = algebraMap R F := by
    apply MvPolynomial.ringHom_ext
    · intro q
      rw [eval₂Hom_C]
      exact RingHom.congr_fun (Subsingleton.elim (algebraMap ℚ F)
        ((algebraMap R F).comp (C : ℚ →+* R))) q
    · intro i
      exact eval₂_X _ _ _
  rw [← eval₂_rename]
  change eval₂Hom (algebraMap ℚ F) a (rename e D) ≠ 0
  rw [heval]
  apply (map_ne_zero_iff _ (IsFractionRing.injective R F)).mpr
  exact fun hz => hD ((rename_eq_zero_iff_of_injective D e.injective).mp hz)

/-- A general tuple of `n` forms in `n+1` variables becomes an
Artinian quotient after adjoining the marked coordinate. -/
theorem genericHilbertFunction_adjoin_coordinate_zero (hn : 0 < n) (d : Fin n → ℕ) :
    let F := GenericField (n + 1) d
    let f := coefficientForms F (n + 1) d (genericCoefficients (n + 1) d)
    hilbertFunction F (n + 1) (Ideal.span {X 0} ⊔ degreeIdeal F (n + 1) d f)
      ((∑ i, (d i - 1)) + 1) = 0 := by
  let T := (∑ i, (d i - 1)) + 1
  apply (hilbertFunction_adjoin_coordinate_eq_zero_iff _ T).mpr
  rw [genericHilbertFunction_coordinateSection]
  have hd := genericHilbertFunction_eq_coefficient_of_le hn le_rfl d T
  have hzero := predictionCoefficient_zero_above_degree le_rfl d (t := T) (by simp [T])
  rw [hzero] at hd
  exact_mod_cast hd

private theorem appendDegrees_one_pos {d : Fin r → ℕ} (hd : ∀ i, 0 < d i) :
    ∀ i, 0 < appendDegrees d 1 i := by
  intro i
  induction i using Fin.lastCases with
  | last => simp
  | cast j => simpa using hd j

/-- The marked coordinate is regular in the actual quotient by three
generic positive-degree forms in four variables. -/
theorem genericCoordinate_nonZeroDivisor_four (d : Fin 3 → ℕ) (hd : ∀ i, 0 < d i) :
    let F := GenericField 4 d
    let f := coefficientForms F 4 d (genericCoefficients 4 d)
    let I := degreeIdeal F 4 d f
    Ideal.Quotient.mk I (X 0) ∈ nonZeroDivisors (Poly F 4 ⧸ I) := by
  let F := GenericField 4 d
  let f := coefficientForms F 4 d (genericCoefficients 4 d)
  let g : Forms F 4 1 := ⟨X 0, isHomogeneous_X F 0⟩
  have hz := genericHilbertFunction_adjoin_coordinate_zero (n := 3) (by decide) d
  change hilbertFunction F 4 (Ideal.span {g.val} ⊔ degreeIdeal F 4 d f) _ = 0 at hz
  rw [← degreeIdeal_appendForms f g] at hz
  have hreg := prefixColonRegular_of_hilbert_zero (appendForms f g)
    (appendDegrees_one_pos hd) hz
  exact hreg.adjoin_nonZeroDivisor

/-- The marked coordinate is regular in the actual quotient by two generic
positive-degree forms in three variables. -/
theorem genericCoordinate_nonZeroDivisor_three (d : Fin 2 → ℕ) (hd : ∀ i, 0 < d i) :
    let F := GenericField 3 d
    let f := coefficientForms F 3 d (genericCoefficients 3 d)
    let I := degreeIdeal F 3 d f
    Ideal.Quotient.mk I (X 0) ∈ nonZeroDivisors (Poly F 3 ⧸ I) := by
  let F := GenericField 3 d
  let f := coefficientForms F 3 d (genericCoefficients 3 d)
  let g : Forms F 3 1 := ⟨X 0, isHomogeneous_X F 0⟩
  have hz := genericHilbertFunction_adjoin_coordinate_zero (n := 2) (by decide) d
  change hilbertFunction F 3 (Ideal.span {g.val} ⊔ degreeIdeal F 3 d f) _ = 0 at hz
  rw [← degreeIdeal_appendForms f g] at hz
  have hreg := FrobergFour.Mixed.weaklyRegular_of_three_hilbertFunction_eq_zero (appendForms f g)
    (appendDegrees_one_pos hd) _ hz
  have hcol : prefixColonRegular (appendForms f g) :=
    FrobergFour.Mixed.prefix_colon_of_weaklyRegular (fun i => (appendForms f g i).val) hreg
  exact hcol.adjoin_nonZeroDivisor

end FrobergFourMixed

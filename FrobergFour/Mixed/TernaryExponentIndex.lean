module

public import FrobergFour.Mixed.GenericCurveFactorial
public import Mathlib.Data.Finsupp.Multiset
public import Mathlib.Data.Fin.VecNotation

/-! The coefficient axes of the generic ternary equation index exactly the
monomials of the prescribed degree. -/

@[expose] public section

noncomputable section

namespace FrobergFour.Mixed

abbrev TernaryCoefficientIndex (a : ℕ) := Option (Option (TernaryRemainderIndex a))

abbrev TernaryExponentTriples (a : ℕ) :=
  {e : ℕ × ℕ × ℕ // e.1 + e.2.1 + e.2.2 = a}

def ternaryExponentTriple (a : ℕ) : TernaryCoefficientIndex a → TernaryExponentTriples a
  | none => ⟨(a, 0, 0), by simp⟩
  | some none => ⟨(0, a, 0), by simp⟩
  | some (some (.inl j)) => ⟨(0, j, a - j.val), by dsimp; omega⟩
  | some (some (.inr ⟨i, j⟩)) => ⟨(i.val + 1, j, a - (i.val + 1) - j.val), by dsimp; omega⟩

def ternaryLabelFromTriple {a : ℕ} (e : TernaryExponentTriples a) : TernaryCoefficientIndex a :=
  if hx : e.1.1 = a then none
  else if hzero : e.1.1 = 0 then
    if hy : e.1.2.1 = a then some none else
      some (some (.inl ⟨e.1.2.1, by have := e.property; omega⟩))
  else
    some (some (.inr
      ⟨⟨e.1.1 - 1, by have := e.property; omega⟩,
        ⟨e.1.2.1, by
          change e.1.2.1 < a - (e.1.1 - 1)
          have := e.property
          omega⟩⟩))

/-- The two chosen pure powers and the remaining labels enumerate all
exponent triples of the required degree. -/
def ternaryExponentTriplesEquiv (a : ℕ) (ha : 0 < a) :
    TernaryCoefficientIndex a ≃ TernaryExponentTriples a where
  toFun := ternaryExponentTriple a
  invFun := ternaryLabelFromTriple
  left_inv := by
    rintro (_ | _ | j | ⟨i, j⟩)
    · simp [ternaryExponentTriple, ternaryLabelFromTriple]
    · simp [ternaryExponentTriple, ternaryLabelFromTriple, ha.ne]
    · simp [ternaryExponentTriple, ternaryLabelFromTriple, ha.ne, j.isLt.ne]
    · have hxa : i.val + 1 ≠ a := by omega
      simp [ternaryExponentTriple, ternaryLabelFromTriple, hxa]
  right_inv := by
    rintro ⟨⟨x, y, z⟩, h⟩
    change x + y + z = a at h
    apply Subtype.ext
    by_cases hx : x = a
    · have hyz : y = 0 ∧ z = 0 := by omega
      simp [ternaryExponentTriple, ternaryLabelFromTriple, hx, hyz]
    · by_cases hzero : x = 0
      · by_cases hy : y = a
        · have hz : z = 0 := by omega
          simp [ternaryExponentTriple, ternaryLabelFromTriple, ha.ne, hzero, hy, hz]
        · have hz : a - y = z := by omega
          simp [ternaryExponentTriple, ternaryLabelFromTriple, ha.ne, hzero, hy, hz]
      · have hx' : x - 1 + 1 = x := by omega
        have hz : a - x - y = z := by omega
        simp [ternaryExponentTriple, ternaryLabelFromTriple, hx, hzero, hx', hz]

def ternaryExponentsFinEquiv : (ℕ × ℕ × ℕ) ≃ (Fin 3 → ℕ) where
  toFun e := ![e.1, e.2.1, e.2.2]
  invFun e := (e 0, e 1, e 2)
  left_inv _ := rfl
  right_inv e := by
    funext i
    fin_cases i <;> rfl

@[simp]
theorem ternaryExponentsFinEquiv_apply (e : ℕ × ℕ × ℕ) (i : Fin 3) :
    ternaryExponentsFinEquiv e i = ![e.1, e.2.1, e.2.2] i := rfl

/-- Coefficient labels give the same monomial index as the homogeneous-piece
basis in the four-variable statement. -/
def ternaryCoefficientEquivSym (a : ℕ) (ha : 0 < a) :
    TernaryCoefficientIndex a ≃ Sym (Fin 3) a :=
  (ternaryExponentTriplesEquiv a ha).trans
    ((ternaryExponentsFinEquiv.subtypeEquiv
      (by
        intro e
        change e.1 + e.2.1 + e.2.2 = a ↔ (∑ i : Fin 3, ![e.1, e.2.1, e.2.2] i) = a
        rw [Fin.sum_univ_three]
        rfl)).trans
      (Sym.equivNatSumOfFintype (Fin 3) a).symm)

@[simp]
theorem ternaryCoefficientEquivSym_exponents {a : ℕ} (ha : 0 < a)
    (c : TernaryCoefficientIndex a) :
    (Sym.equivNatSumOfFintype (Fin 3) a (ternaryCoefficientEquivSym a ha c)).val =
      ternaryExponentsFinEquiv (ternaryExponentTriple a c).val := by
  simp only [ternaryCoefficientEquivSym, Equiv.trans_apply, Equiv.apply_symm_apply]
  rfl

/-- The generic curve equation with the usual monomial indexing. -/
def universalTernaryForm (K : Type*) [CommRing K] (a : ℕ) :
    MvPolynomial (Fin 3) (MvPolynomial (Sym (Fin 3) a) K) :=
  ∑ m : Sym (Fin 3) a, MvPolynomial.C (MvPolynomial.X m) *
    ∏ i : Fin 3, MvPolynomial.X i ^ (Sym.equivNatSumOfFintype (Fin 3) a m).val i

theorem genericCurvePolynomial_eq_sum (K : Type*) [CommRing K] {σ : Type*}
    (a : ℕ) (c : TernaryRemainderIndex a → σ) :
    genericCurvePolynomial K a c =
      ∑ b : TernaryCoefficientIndex a,
        MvPolynomial.C (MvPolynomial.X (Option.map (Option.map c) b)) *
          ∏ i : Fin 3, MvPolynomial.X i ^
            ternaryExponentsFinEquiv (ternaryExponentTriple a b).val i := by
  classical
  rw [Fintype.sum_option, Fintype.sum_option, Fintype.sum_sum_type, Fintype.sum_sigma]
  simp [genericCurvePolynomial, ternaryExponentTriple, Fin.prod_univ_three]
  simp only [add_assoc]
  congr 3
  · apply Finset.sum_congr rfl
    intro j _
    ac_rfl
  · apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ac_rfl

/-- Renaming the coefficient axes by their exponent triples recovers one
independent coefficient for every monomial of the required degree. -/
theorem genericCurvePolynomial_rename_coefficients (K : Type*) [CommRing K]
    (a : ℕ) (ha : 0 < a) :
    MvPolynomial.map (MvPolynomial.rename (ternaryCoefficientEquivSym a ha)).toRingHom
      (genericCurvePolynomial K a id) = universalTernaryForm K a := by
  classical
  rw [genericCurvePolynomial_eq_sum]
  simp only [map_sum, map_mul, map_prod, map_pow, MvPolynomial.map_C, MvPolynomial.map_X,
    AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, MvPolynomial.rename_X, Option.map_id_fun]
  rw [universalTernaryForm]
  refine Fintype.sum_equiv (ternaryCoefficientEquivSym a ha) _ _ (fun b ↦ ?_)
  rw [ternaryCoefficientEquivSym_exponents]
  rfl

theorem universalTernaryForm_eval_zero (K : Type*) [CommRing K] (a : ℕ) (ha : 0 < a) :
    MvPolynomial.eval (fun _ => 0) (universalTernaryForm K a) = 0 := by
  classical
  simp only [universalTernaryForm, map_sum, map_mul, map_prod, map_pow,
    MvPolynomial.eval_C, MvPolynomial.eval_X]
  refine Finset.sum_eq_zero (fun m _ ↦ ?_)
  let e := (Sym.equivNatSumOfFintype (Fin 3) a m).val
  have he : (∑ i, e i) = a := (Sym.equivNatSumOfFintype (Fin 3) a m).property
  have hex : ∃ i, e i ≠ 0 := by
    by_contra! h
    simp [h] at he
    omega
  obtain ⟨i, hi⟩ := hex
  have hz : (∏ j : Fin 3, (0 : MvPolynomial (Sym (Fin 3) a) K) ^ e j) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ i) (zero_pow hi)
  exact mul_eq_zero_of_right _ hz

set_option maxSynthPendingDepth 8 in
/-- The homogeneous coordinate ring of the generic degree-a plane curve over
its rational coefficient field is a factorial domain. -/
theorem universalTernaryCurve_fractionField (K : Type*) [Field K] (a : ℕ) (ha : 0 < a) :
    let A := MvPolynomial (Sym (Fin 3) a) K
    let f := MvPolynomial.map (algebraMap A (FractionRing A)) (universalTernaryForm K a)
    let Q := MvPolynomial (Fin 3) (FractionRing A) ⧸ Ideal.span {f}
    IsDomain Q ∧ UniqueFactorizationMonoid Q := by
  let e := MvPolynomial.mapEquiv (Fin 3)
    ((MvPolynomial.renameEquiv K (ternaryCoefficientEquivSym a ha)).toRingEquiv)
  have he : e (genericCurvePolynomial K a id) = universalTernaryForm K a :=
    genericCurvePolynomial_rename_coefficients K a ha
  let q := (curveQuotientPresentationEquiv K a id).symm.trans
    (Ideal.quotientEquiv (Ideal.span {genericCurvePolynomial K a id})
      (Ideal.span {universalTernaryForm K a}) e (by
        rw [Ideal.map_span, Set.image_singleton, RingEquiv.coe_toRingHom, he]))
  let hD : IsDomain
      (planeCurveRing (genericTernaryRemainder K a (id : TernaryRemainderIndex a → _)) a) :=
    isDomain_genericTernaryRing K a ha id
  have hU := genericTernaryRing_factorial K a ha (id : TernaryRemainderIndex a → _)
  apply hypersurface_fractionField _ (universalTernaryForm_eval_zero K a ha)
  · exact @MulEquiv.isDomain _ _ _ _ hD q.symm.toMulEquiv
  · exact q.toMulEquiv.uniqueFactorizationMonoid hU

end FrobergFour.Mixed

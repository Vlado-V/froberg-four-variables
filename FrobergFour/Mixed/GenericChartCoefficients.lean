module

public import FrobergFour.Mixed.CoordinateAtOne
public import FrobergFour.Mixed.GenericFibre
public import FrobergFour.Mixed.GenericIncidence
public import Mathlib.Logic.Equiv.Sum

/-! Identify the coefficients of homogeneous forms on the chart `X 0 ≠ 0`
with independent affine coefficients. A homogeneous monomial is recovered
from its affine tail and total degree. The chart therefore retains exactly
one independent constant coefficient per generator. -/

@[expose] public section

noncomputable section

namespace FrobergFourMixed

open MvPolynomial
open FrobergFour.Mixed.GenericIncidence

variable (n : ℕ)

def monomialAtOneTail (t : ℕ) (s : Sym (Fin (n + 1)) t) : Fin n →₀ ℕ :=
  (monomialExponent (n + 1) t s).tail

@[simp] theorem monomialExponent_degree (t : ℕ) (s : Sym (Fin (n + 1)) t) :
    (monomialExponent (n + 1) t s).degree = t :=
  (Sym.equivNatSum (Fin (n + 1)) t s).property

theorem monomialAtOneTail_injective (t : ℕ) :
    Function.Injective (monomialAtOneTail n t) := by
  intro a b h
  apply monomialExponent_injective (n + 1) t
  let e₁ := monomialExponent (n + 1) t a
  let e₂ := monomialExponent (n + 1) t b
  change e₁.tail = e₂.tail at h
  have hd₁ : e₁ 0 + e₁.tail.degree = t := (degree_eq_coordinate_add_tail n e₁).symm.trans
    (monomialExponent_degree n t a)
  have hd₂ : e₂ 0 + e₂.tail.degree = t := (degree_eq_coordinate_add_tail n e₂).symm.trans
    (monomialExponent_degree n t b)
  have h0 : e₁ 0 = e₂ 0 := by rw [h] at hd₁; omega
  change e₁ = e₂
  rw [← Finsupp.cons_tail e₁, ← Finsupp.cons_tail e₂, h0, h]

theorem monomialAtOneTail_degree_le (t : ℕ) (s : Sym (Fin (n + 1)) t) :
    (monomialAtOneTail n t s).degree ≤ t := by
  have h := degree_eq_coordinate_add_tail n (monomialExponent (n + 1) t s)
  rw [monomialExponent_degree] at h
  unfold monomialAtOneTail
  omega

/-- Homogenize an exponent vector by placing the missing degree in the
first coordinate. -/
def monomialOfAtOneTail (t : ℕ) (e : Fin n →₀ ℕ) (h : e.degree ≤ t) :
    Sym (Fin (n + 1)) t :=
  (Sym.equivNatSum (Fin (n + 1)) t).symm ⟨e.cons (t - e.degree), by
    change (e.cons (t - e.degree)).degree = t
    rw [degree_eq_coordinate_add_tail, Finsupp.cons_zero, Finsupp.tail_cons]
    exact Nat.sub_add_cancel h⟩

@[simp] theorem tail_monomialOfAtOneTail (t : ℕ) (e : Fin n →₀ ℕ) (h : e.degree ≤ t) :
    monomialAtOneTail n t (monomialOfAtOneTail n t e h) = e := by
  unfold monomialAtOneTail monomialOfAtOneTail monomialExponent
  rw [Equiv.apply_symm_apply, Finsupp.tail_cons]

/-- The nonconstant affine monomials of total degree at most the given
homogeneous degree. -/
def affineSupport (t : ℕ) : Finset (Fin n →₀ ℕ) :=
  (Finset.univ.image (monomialAtOneTail n t)).erase 0

theorem mem_affineSupport (t : ℕ) (e : Fin n →₀ ℕ) :
    e ∈ affineSupport n t ↔ e ≠ 0 ∧ e.degree ≤ t := by
  rw [affineSupport, Finset.mem_erase, Finset.mem_image]
  constructor
  · rintro ⟨hne, s, _, rfl⟩
    exact ⟨hne, monomialAtOneTail_degree_le n t s⟩
  · rintro ⟨hne, hdeg⟩
    exact ⟨hne, monomialOfAtOneTail n t e hdeg, Finset.mem_univ _,
      tail_monomialOfAtOneTail n t e hdeg⟩

/-- The homogeneous monomial indices split into one affine constant and the
nonconstant affine terms. -/
def monomialAtOneEquiv (t : ℕ) : Sym (Fin (n + 1)) t ≃ Unit ⊕ ↥(affineSupport n t) := by
  classical
  let φ : Unit ⊕ ↥(affineSupport n t) → Sym (Fin (n + 1)) t
    | .inl _ => monomialOfAtOneTail n t 0 (by simp)
    | .inr e => monomialOfAtOneTail n t e.1 ((mem_affineSupport n t e.1).mp e.2).2
  refine (Equiv.ofBijective φ ⟨?_, ?_⟩).symm
  · rintro (u | a) (v | b) h
    · cases u
      cases v
      rfl
    · have he := congrArg (monomialAtOneTail n t) h
      have h0 : (0 : Fin n →₀ ℕ) = b.1 := by simpa [φ] using he
      exact (((mem_affineSupport n t b.1).mp b.2).1 h0.symm).elim
    · have he := congrArg (monomialAtOneTail n t) h
      have h0 : a.1 = (0 : Fin n →₀ ℕ) := by simpa [φ] using he
      exact (((mem_affineSupport n t a.1).mp a.2).1 h0).elim
    · have he := congrArg (monomialAtOneTail n t) h
      exact congrArg Sum.inr (Subtype.ext (by simpa [φ] using he))
  · intro s
    by_cases h : monomialAtOneTail n t s = 0
    · exact ⟨.inl (), monomialAtOneTail_injective n t (by simp [φ, h])⟩
    · let e : affineSupport n t :=
        ⟨monomialAtOneTail n t s,
          (mem_affineSupport n t _).mpr ⟨h, monomialAtOneTail_degree_le n t s⟩⟩
      exact ⟨.inr e, monomialAtOneTail_injective n t (by simp [φ, e])⟩

@[simp] theorem tail_monomialAtOneEquiv_symm_inl (t : ℕ) (u : Unit) :
    monomialAtOneTail n t ((monomialAtOneEquiv n t).symm (.inl u)) = 0 :=
  tail_monomialOfAtOneTail n t 0 (by simp)

@[simp] theorem tail_monomialAtOneEquiv_symm_inr (t : ℕ) (e : affineSupport n t) :
    monomialAtOneTail n t ((monomialAtOneEquiv n t).symm (.inr e)) = e.1 :=
  tail_monomialOfAtOneTail n t e.1 ((mem_affineSupport n t e.1).mp e.2).2

variable {n}

abbrev ChartNonconstantIndex (d : Fin n → ℕ) := Σ i : Fin n, ↥(affineSupport n (d i))

def chartCoefficientIndexEquiv (d : Fin n → ℕ) :
    CoefficientIndex (n + 1) d ≃ Fin n ⊕ ChartNonconstantIndex d :=
  (Equiv.sigmaCongrRight (fun i => monomialAtOneEquiv n (d i))).trans
    ((Equiv.sigmaSumDistrib (fun _ : Fin n => Unit) (fun i => ↥(affineSupport n (d i)))).trans
      (Equiv.sumCongr ((Equiv.sigmaEquivProd (Fin n) Unit).trans (Equiv.prodPUnit (Fin n)))
        (Equiv.refl _)))

@[simp] theorem chartCoefficientIndexEquiv_symm_inl (d : Fin n → ℕ) (i : Fin n) :
    (chartCoefficientIndexEquiv d).symm (.inl i) =
      ⟨i, (monomialAtOneEquiv n (d i)).symm (.inl ())⟩ := rfl

@[simp] theorem chartCoefficientIndexEquiv_symm_inr (d : Fin n → ℕ) (e : ChartNonconstantIndex d) :
    (chartCoefficientIndexEquiv d).symm (.inr e) =
      ⟨e.1, (monomialAtOneEquiv n (d e.1)).symm (.inr e.2)⟩ := rfl

/-- Coefficient field transport for the generic affine chart. -/
def chartCoefficientRingEquiv (d : Fin n → ℕ) :
    MvPolynomial (CoefficientIndex (n + 1) d) ℚ ≃+*
      Coefficients (Fin n) (MvPolynomial (ChartNonconstantIndex d) ℚ) :=
  (MvPolynomial.renameEquiv ℚ (chartCoefficientIndexEquiv d)).toRingEquiv.trans
    (MvPolynomial.sumRingEquiv ℚ (Fin n) (ChartNonconstantIndex d))

def chartCoefficientFieldEquiv (d : Fin n → ℕ) :
    GenericField (n + 1) d ≃+*
      CoefficientField (Fin n) (MvPolynomial (ChartNonconstantIndex d) ℚ) :=
  IsFractionRing.ringEquivOfRingEquiv (chartCoefficientRingEquiv d)

private theorem chartCoefficientRingEquiv_X (d : Fin n → ℕ)
    (j : Fin n ⊕ ChartNonconstantIndex d) :
    chartCoefficientRingEquiv d (X ((chartCoefficientIndexEquiv d).symm j)) =
      Sum.elim X (fun e => C (X e)) j := by
  change MvPolynomial.sumRingEquiv ℚ (Fin n) (ChartNonconstantIndex d)
    (MvPolynomial.rename (chartCoefficientIndexEquiv d)
      (X ((chartCoefficientIndexEquiv d).symm j))) = _
  rw [MvPolynomial.rename_X, Equiv.apply_symm_apply]
  rcases j with i | e
  · exact MvPolynomial.sumRingEquiv_X_inl ℚ (Fin n) (ChartNonconstantIndex d) i
  · exact MvPolynomial.sumRingEquiv_X_inr ℚ (Fin n) (ChartNonconstantIndex d) e

theorem chartCoefficientFieldEquiv_genericCoefficients (d : Fin n → ℕ)
    (j : Fin n ⊕ ChartNonconstantIndex d) :
    chartCoefficientFieldEquiv d
      (genericCoefficients (n + 1) d ((chartCoefficientIndexEquiv d).symm j)) =
        algebraMap (Coefficients (Fin n) (MvPolynomial (ChartNonconstantIndex d) ℚ))
          (CoefficientField (Fin n) (MvPolynomial (ChartNonconstantIndex d) ℚ))
          (Sum.elim X (fun e => C (X e)) j) := by
  rw [chartCoefficientFieldEquiv, genericCoefficients,
    IsFractionRing.ringEquivOfRingEquiv_algebraMap, chartCoefficientRingEquiv_X]

abbrev chartNonconstantParts (d : Fin n → ℕ) :=
  genericPolynomialParts ℚ (fun i : Fin n => affineSupport n (d i))

theorem genericEquation_dehomogenized (d : Fin n → ℕ) (i : Fin n) :
    MvPolynomial.map (chartCoefficientFieldEquiv d).toRingHom
      (coordinateAtOne n (coefficientForms (GenericField (n + 1) d) (n + 1) d
        (genericCoefficients (n + 1) d) i).val) =
      MvPolynomial.map
        (algebraMap (Coefficients (Fin n) (MvPolynomial (ChartNonconstantIndex d) ℚ))
          (CoefficientField (Fin n) (MvPolynomial (ChartNonconstantIndex d) ℚ)))
        (equation (chartNonconstantParts d) i) := by
  classical
  let R := MvPolynomial (ChartNonconstantIndex d) ℚ
  let B := Coefficients (Fin n) R
  let F := CoefficientField (Fin n) R
  let φ := chartCoefficientFieldEquiv d
  let a := algebraMap B F
  let e := monomialAtOneEquiv n (d i)
  let f : Unit ⊕ ↥(affineSupport n (d i)) → MvPolynomial (Fin n) F :=
    Sum.elim (fun _ => C (a (X i))) (fun s => monomial s.1 (a (C (X ⟨i, s⟩))))
  simp only [coefficientForms_val_sum, map_sum, coordinateAtOne_monomial, map_monomial]
  refine (Fintype.sum_equiv e _ f (fun s => ?_)).trans ?_
  · obtain ⟨j, rfl⟩ := e.symm.surjective s
    rw [Equiv.apply_symm_apply]
    change monomial (monomialAtOneTail n (d i) (e.symm j))
      (φ (genericCoefficients (n + 1) d ⟨i, e.symm j⟩)) = f j
    rcases j with u | s
    · cases u
      rw [tail_monomialAtOneEquiv_symm_inl, ← chartCoefficientIndexEquiv_symm_inl,
        chartCoefficientFieldEquiv_genericCoefficients]
      simp [f, a]
      rfl
    · rw [tail_monomialAtOneEquiv_symm_inr, ← chartCoefficientIndexEquiv_symm_inr d ⟨i, s⟩,
        chartCoefficientFieldEquiv_genericCoefficients]
      rfl
  · simp only [Fintype.sum_sum_type, f, Sum.elim_inl, Sum.elim_inr, Finset.sum_const,
      Finset.card_univ, Fintype.card_unit, one_nsmul, equation, map_add, map_C,
      genericPolynomialParts, map_sum, map_monomial, a]
    rfl

/-- The ideal generated by the generic projective equations before taking the chart. -/
abbrev genericPointIdeal (d : Fin n → ℕ) : Ideal (Poly (GenericField (n + 1) d) (n + 1)) :=
  degreeIdeal (GenericField (n + 1) d) (n + 1) d
    (coefficientForms (GenericField (n + 1) d) (n + 1) d (genericCoefficients (n + 1) d))

abbrev genericDehomogeneousIdeal (d : Fin n → ℕ) :
    Ideal (Poly (GenericField (n + 1) d) n) :=
  (genericPointIdeal d).map (coordinateAtOne n).toRingHom

theorem map_genericDehomogeneousIdeal (d : Fin n → ℕ) :
    (genericDehomogeneousIdeal d).map
      (MvPolynomial.mapEquiv (Fin n) (chartCoefficientFieldEquiv d)).toRingHom =
      genericIdeal (chartNonconstantParts d) := by
  simp only [genericDehomogeneousIdeal, genericPointIdeal, degreeIdeal,
    Ideal.map_span, ← Set.range_comp, genericIdeal_eq_span]
  apply congrArg Ideal.span
  apply congrArg Set.range
  funext i
  exact genericEquation_dehomogenized d i

def genericDehomogeneousQuotientEquiv (d : Fin n → ℕ) :
    (Poly (GenericField (n + 1) d) n ⧸ genericDehomogeneousIdeal d) ≃+*
      GenericFibre (chartNonconstantParts d) :=
  Ideal.quotientEquiv _ _ (MvPolynomial.mapEquiv (Fin n) (chartCoefficientFieldEquiv d))
    (map_genericDehomogeneousIdeal d).symm

/-- The actual generic homogeneous point scheme dehomogenizes to the
spectrum of a field in the first coordinate chart. -/
theorem genericDehomogeneousQuotient_isField (d : Fin n → ℕ) (hd : ∀ i, 0 < d i) :
    IsField (Poly (GenericField (n + 1) d) n ⧸ genericDehomogeneousIdeal d) := by
  apply (genericDehomogeneousQuotientEquiv d).toMulEquiv.isField
  apply genericFibre_isField_of_support _ _ d hd
  intro i
  rw [mem_affineSupport, Finsupp.degree_single]
  refine ⟨?_, le_rfl⟩
  intro h0
  have h := congrArg (fun x : Fin n →₀ ℕ => x i) h0
  simpa using (Nat.ne_of_gt (hd i)) (by simpa using h)

end FrobergFourMixed

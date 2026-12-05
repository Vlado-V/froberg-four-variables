module

public import FrobergFour.Mixed.GenericChartCoefficients
public import FrobergFour.Mixed.GenericCoordinateSection
public import FrobergFour.IncidenceTranscendence

/-! At a normalized projective point, each weighted entry is the sum of
its independent pure-power coefficient and a polynomial in the other
coordinates over the field of the remaining coefficients. -/

@[expose] public section

noncomputable section

namespace FrobergFourMixed

open MvPolynomial FrobergFour.Incidence
open scoped BigOperators

variable {I K E : Type*} [Field K] [Field E] [Algebra K E] {n : ℕ}

/-- The monomial label of the pure power in the chosen pivot variable. -/
def pivotPower (p : Fin (n + 1)) (d : ℕ) : Sym (Fin (n + 1)) d :=
  (Sym.equivNatSum (Fin (n + 1)) d).symm ⟨Finsupp.single p d, Finsupp.degree_single p d⟩

@[simp] theorem monomialExponent_pivotPower (p : Fin (n + 1)) (d : ℕ) :
    monomialExponent (n + 1) d (pivotPower p d) = Finsupp.single p d := by
  unfold monomialExponent pivotPower
  rw [Equiv.apply_symm_apply]

abbrev WeightedCoefficientIndex (n : ℕ) (d : I → ℕ) := Σ i : I, Sym (Fin n) (d i)

def pivotCoefficientIndex (d : I → ℕ) (p : Fin (n + 1)) : I ↪ WeightedCoefficientIndex (n + 1) d where
  toFun i := ⟨i, pivotPower p (d i)⟩
  inj' := fun _ _ h => congrArg Sigma.fst h

/-- These are exactly the parameters allowed to occur in the nonconstant
part of each entry on this chart. -/
abbrev PivotCoefficientField (d : I → ℕ) (p : Fin (n + 1))
    (c : WeightedCoefficientIndex (n + 1) d → E) : IntermediateField K E :=
  IntermediateField.adjoin K (c '' (Set.range (pivotCoefficientIndex d p))ᶜ)

abbrev pivotConstants (d : I → ℕ) (p : Fin (n + 1))
    (c : WeightedCoefficientIndex (n + 1) d → E) : I → E := c ∘ pivotCoefficientIndex d p

theorem pivotConstants_algebraicIndependent (d : I → ℕ) (p : Fin (n + 1))
    (c : WeightedCoefficientIndex (n + 1) d → E) (hc : AlgebraicIndependent K c) :
    AlgebraicIndependent (PivotCoefficientField (K := K) d p c) (pivotConstants d p c) := by
  let q := pivotCoefficientIndex d p
  have h := independent_over_disjoint_coefficientField c hc
    (disjoint_compl_left : Disjoint (Set.range q)ᶜ (Set.range q))
  exact h.comp (fun i => (⟨q i, i, rfl⟩ : Set.range q))
    (fun i j h => q.injective (congrArg Subtype.val h))

def weightedEntry (d : I → ℕ) (c : WeightedCoefficientIndex n d → E) (i : I) :
    Poly E n := ∑ s, monomial (monomialExponent n (d i) s) (c ⟨i, s⟩)

theorem weightedEntry_isHomogeneous (d : I → ℕ) (c : WeightedCoefficientIndex n d → E)
    (i : I) : (weightedEntry d c i).IsHomogeneous (d i) := by
  change (∑ s, monomial (monomialExponent n (d i) s) (c ⟨i, s⟩)) ∈
    homogeneousSubmodule (Fin n) E (d i)
  exact Submodule.sum_mem _ (fun s _ =>
    isHomogeneous_monomial _ ((Sym.equivNatSum (Fin n) (d i) s).property))

/-- Restricting the ambient entries to the coordinate plane restricts their
coefficient tuple to the independent hyperplane monomial labels. -/
def coordinateWeightedCoefficientIndex (d : I → ℕ) :
    WeightedCoefficientIndex n d ↪ WeightedCoefficientIndex (n + 1) d where
  toFun im := ⟨im.1, coordinateMonomialIndex n (d im.1) im.2⟩
  inj' := by
    rintro ⟨i, s⟩ ⟨j, t⟩ h
    have hij : i = j := congrArg Sigma.fst h
    subst j
    exact congrArg (Sigma.mk i) ((coordinateMonomialIndex _ _).injective
      (eq_of_heq (Sigma.ext_iff.mp h).2))

theorem coordinateSection_weightedEntry (d : I → ℕ)
    (c : WeightedCoefficientIndex (n + 1) d → E) (i : I) :
    coordinateSection n (weightedEntry d c i) =
      weightedEntry d (c ∘ coordinateWeightedCoefficientIndex d) i := by
  let d₁ : Fin 1 → ℕ := fun _ => d i
  let c₁ : CoefficientIndex (n + 1) d₁ → E := fun s => c ⟨i,s.2⟩
  have h := congrArg Subtype.val (coordinateSectionForms_coefficientForms (n := n) c₁ 0)
  rw [coordinateSectionForms_val, coefficientForms_val_sum, coefficientForms_val_sum] at h
  exact h

theorem aeval_weightedEntry_extend (d : I → ℕ) (c : WeightedCoefficientIndex n d → K)
    (i : I) (z : Fin n → E) :
    aeval z (weightedEntry d c i : Poly K n) =
      aeval z (weightedEntry d ((algebraMap K E) ∘ c) i : Poly E n) := by
  simp [weightedEntry, aeval_monomial]

theorem nonPivotCoefficient_mem (d : I → ℕ) (p : Fin (n + 1))
    (c : WeightedCoefficientIndex (n + 1) d → E) (i : I) (s : Sym (Fin (n + 1)) (d i))
    (hs : s ≠ pivotPower p (d i)) : c ⟨i, s⟩ ∈ PivotCoefficientField (K := K) d p c := by
  apply IntermediateField.subset_adjoin K _
  refine ⟨⟨i, s⟩, ?_, rfl⟩
  rintro ⟨j, hj⟩
  have hij := congrArg Sigma.fst hj
  change j = i at hij
  subst j
  exact hs (Sigma.mk.inj_iff.mp hj).2.eq.symm

/-- Omit the pure pivot power, then set its variable to one in every
remaining monomial. -/
def pivotTail (d : I → ℕ) (p : Fin (n + 1))
    (c : WeightedCoefficientIndex (n + 1) d → E) (i : I) :
    MvPolynomial (Fin n) (PivotCoefficientField (K := K) d p c) := by
  classical
  exact ∑ s ∈ (Finset.univ.erase (pivotPower p (d i))).attach,
    C ⟨c ⟨i, s.val⟩, nonPivotCoefficient_mem d p c i s.val (Finset.mem_erase.mp s.property).1⟩ *
      ∏ j : Fin n, X j ^ monomialExponent (n + 1) (d i) s.val (p.succAbove j)

theorem aeval_weightedEntry_at_pivot (d : I → ℕ) (p : Fin (n + 1))
    (c : WeightedCoefficientIndex (n + 1) d → E) (i : I) (z : Fin (n + 1) → E) (hp : z p = 1) :
    aeval z (weightedEntry d c i) = pivotConstants d p c i +
      aeval (z ∘ p.succAbove) (pivotTail (K := K) d p c i) := by
  classical
  rw [weightedEntry, map_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ (pivotPower p (d i)))]
  have hconst : aeval z (monomial (monomialExponent (n + 1) (d i) (pivotPower p (d i)))
      (c ⟨i, pivotPower p (d i)⟩)) = pivotConstants d p c i := by
    rw [monomialExponent_pivotPower, aeval_monomial, Finsupp.prod_single_index (by simp), hp]
    simp [pivotConstants, pivotCoefficientIndex]
    rfl
  rw [hconst, add_right_inj, pivotTail, map_sum, ← Finset.sum_attach]
  apply Finset.sum_congr rfl
  intro s hs
  rw [aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    Fin.prod_univ_succAbove _ p, hp]
  simp [map_prod, Function.comp_apply]

end FrobergFourMixed

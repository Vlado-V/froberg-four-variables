module

public import FrobergFour.Mixed.Statement
public import Mathlib.Data.Sym.Card
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.RingTheory.Ideal.Operations
import Lean.Elab.Tactic.Omega

/-! The degreewise multiplication map presents the actual homogeneous quotient.
The homogeneous projection argument is adapted from the earlier equal-degree
Fröberg formalization. -/

@[expose] public section

noncomputable section

open scoped BigOperators

namespace FrobergFourMixed

open Module MvPolynomial

variable {K : Type*} [Field K] {n r : ℕ}

instance formsFinite (t : ℕ) : Module.Finite K (Forms K n t) :=
  Module.Finite.of_basis (formsBasis K n t)

theorem finrank_forms (t : ℕ) :
    finrank K (Forms K n t) = (n + t - 1).choose t := by
  rw [Module.finrank_eq_card_basis (formsBasis K n t), Sym.card_sym_eq_choose]
  simp

/-- The degree-\(t\) piece of the polynomial ring shifted by \(d\).
For \(t<d\) it is zero. -/
def Multipliers (K : Type*) [Field K] (n d t : ℕ) : Submodule K (Poly K n) :=
  if d ≤ t then Forms K n (t - d) else ⊥

instance multipliersFinite (d t : ℕ) : Module.Finite K (Multipliers K n d t) := by
  by_cases h : d ≤ t
  · have hS : Multipliers K n d t = Forms K n (t - d) := ite_eq_left h
    rw [hS]
    infer_instance
  · have hS : Multipliers K n d t = ⊥ := ite_eq_right h
    rw [hS]
    infer_instance

theorem finrank_multipliers (d t : ℕ) :
    finrank K (Multipliers K n d t) =
      if d ≤ t then (n + (t - d) - 1).choose (t - d) else 0 := by
  by_cases h : d ≤ t
  · have hS : Multipliers K n d t = Forms K n (t - d) := ite_eq_left h
    rw [hS, ite_eq_left h, finrank_forms]
  · have hS : Multipliers K n d t = ⊥ := ite_eq_right h
    rw [hS, ite_eq_right h, finrank_bot]

/-- Projection onto the complementary multiplier degree. -/
def projectMultiplier (d t : ℕ) (p : Poly K n) : Multipliers K n d t :=
  ⟨if d ≤ t then homogeneousComponent (t - d) p else 0, by
    by_cases h : d ≤ t
    · simpa [Multipliers, h] using homogeneousComponent_mem (t - d) p
    · simp [Multipliers, h]⟩

/-- Homogeneous projection commutes with multiplication after shifting the degree. -/
theorem homogeneousComponent_mul_project {d t : ℕ} (f : Forms K n d) (p : Poly K n) :
    homogeneousComponent t (f.val * p) = f.val * (projectMultiplier d t p).val := by
  change homogeneousComponent t (f.val * p) =
    f.val * (if d ≤ t then homogeneousComponent (t - d) p else 0)
  have hf : f.val.IsHomogeneous d := f.property
  induction p using MvPolynomial.induction_on' with
  | monomial a c =>
      have ha : (monomial a c : Poly K n).IsHomogeneous a.degree :=
        isHomogeneous_monomial c rfl
      rw [homogeneousComponent_of_mem (hf.mul ha), homogeneousComponent_of_mem ha]
      by_cases ht : d ≤ t
      · by_cases h : a.degree = t - d
        · have he : t = d + a.degree := by omega
          simp only [ite_eq_left ht, ite_eq_left he, ite_eq_left h.symm]
        · have hn : t ≠ d + a.degree := by omega
          simp [ht, Ne.symm h, hn]
      · have hn : t ≠ d + a.degree := by omega
        simp [ht, hn]
  | add p q hp hq =>
      by_cases ht : d ≤ t
      · simp only [ite_eq_left ht, mul_add, map_add] at hp hq ⊢
        rw [hp, hq]
      · simp only [ite_eq_right ht, mul_zero, mul_add, map_add] at hp hq ⊢
        simp [hp, hq]

def multiplyForm {d t : ℕ} (f : Forms K n d) :
    Multipliers K n d t →ₗ[K] Forms K n t where
  toFun a := ⟨f.val * a.val, by
    have ha := a.property
    by_cases h : d ≤ t
    · have ha' : a.val.IsHomogeneous (t - d) := by
        simpa [Multipliers, h] using ha
      change (f.val * a.val).IsHomogeneous t
      simpa only [Nat.add_sub_of_le h] using f.property.mul ha'
    · have ha' : a.val = 0 := by simpa [Multipliers, h] using ha
      simp [ha']⟩
  map_add' a b := Subtype.ext (mul_add f.val a.val b.val)
  map_smul' c a := Subtype.ext (mul_smul_comm c f.val a.val)

/-- Multiplication by the generators in the given target degree. -/
def multiplication {d : Fin r → ℕ} (f : (i : Fin r) → Forms K n (d i)) (t : ℕ) :
    ((i : Fin r) → Multipliers K n (d i) t) →ₗ[K] Forms K n t :=
  ∑ i, (multiplyForm (f i)).comp (LinearMap.proj i)

theorem multiplication_val {d : Fin r → ℕ} (f : (i : Fin r) → Forms K n (d i)) (t : ℕ)
    (a : (i : Fin r) → Multipliers K n (d i) t) :
    (multiplication f t a).val = ∑ i, (f i).val * (a i).val := by
  simp [multiplication, multiplyForm]

/-- A degreewise homogeneous ideal element admits homogeneous cofactors of the
different complementary degrees. -/
theorem range_multiplication_eq_ker {d : Fin r → ℕ}
    (f : (i : Fin r) → Forms K n (d i)) (t : ℕ) :
    (multiplication f t).range = (formToRingQuotient K n (degreeIdeal K n d f) t).ker := by
  ext p
  change (∃ a, multiplication f t a = p) ↔
    Ideal.Quotient.mk (degreeIdeal K n d f) p.val = 0
  rw [Ideal.Quotient.eq_zero_iff_mem]
  constructor
  · rintro ⟨a, rfl⟩
    rw [multiplication_val]
    refine Submodule.sum_mem _ (fun i _ => ?_)
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨i, rfl⟩)
  · intro hp
    obtain ⟨c, hc⟩ := Ideal.mem_span_range_iff_exists_fun.mp hp
    refine ⟨fun i => projectMultiplier (d i) t (c i), Subtype.ext ?_⟩
    have hproj := congrArg (homogeneousComponent t) hc
    rw [map_sum, homogeneousComponent_eq_self p.property] at hproj
    rw [multiplication_val]
    simpa only [mul_comm (c _) (f _).val, homogeneousComponent_mul_project] using hproj

theorem hilbertFunction_add_rank {d : Fin r → ℕ}
    (f : (i : Fin r) → Forms K n (d i)) (t : ℕ) :
    hilbertFunction K n (degreeIdeal K n d f) t + finrank K (multiplication f t).range =
      (n + t - 1).choose t := by
  rw [range_multiplication_eq_ker, ← finrank_forms (K := K)]
  exact (formToRingQuotient K n (degreeIdeal K n d f) t).finrank_range_add_finrank_ker

theorem finrank_multiplication_source (d : Fin r → ℕ) (t : ℕ) :
    finrank K ((i : Fin r) → Multipliers K n (d i) t) =
      ∑ i, if d i ≤ t then (n + (t - d i) - 1).choose (t - d i) else 0 := by
  rw [Module.finrank_pi_fintype]
  simp only [finrank_multipliers]

theorem hilbertFunction_eq_zero_iff (I : Ideal (Poly K n)) (t : ℕ) :
    hilbertFunction K n I t = 0 ↔ ∀ p : Forms K n t, p.val ∈ I := by
  let q := formToRingQuotient K n I t
  change finrank K q.range = 0 ↔ _
  rw [Module.finrank_zero_iff]
  constructor
  · intro h p
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    exact congrArg Subtype.val (h.elim ⟨q p, ⟨p, rfl⟩⟩ 0)
  · intro h
    have hq : q = 0 := by
      ext p
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (h p)
    rw [hq, LinearMap.range_zero]
    infer_instance

/-- In the standard grading, vanishing in one degree propagates to every later degree. -/
theorem hilbertFunction_zero_of_le (I : Ideal (Poly K n)) {s t : ℕ} (hst : s ≤ t)
    (h : hilbertFunction K n I s = 0) : hilbertFunction K n I t = 0 := by
  have hs := (hilbertFunction_eq_zero_iff I s).mp h
  apply (hilbertFunction_eq_zero_iff I t).mpr
  intro p
  have hprod : Forms K n s * Forms K n (t - s) = Forms K n t := by
    change homogeneousSubmodule (Fin n) K s * homogeneousSubmodule (Fin n) K (t - s) = _
    calc
      _ = homogeneousSubmodule (Fin n) K 1 ^ s *
          homogeneousSubmodule (Fin n) K 1 ^ (t - s) := by
        simp only [homogeneousSubmodule_one_pow]
      _ = homogeneousSubmodule (Fin n) K 1 ^ t := by
        rw [← pow_add, Nat.add_sub_of_le hst]
      _ = Forms K n t := homogeneousSubmodule_one_pow K t
  have hp : p.val ∈ Forms K n s * Forms K n (t - s) := by
    rw [hprod]
    exact p.property
  refine Submodule.mul_induction_on hp ?_ ?_
  · intro a ha b hb
    exact Ideal.mul_mem_right _ _ (hs ⟨a, ha⟩)
  · intro a b ha hb
    exact I.add_mem ha hb

end FrobergFourMixed

module

public import FrobergFour.Mixed.MonomialCI
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Sym.Card
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! The mixed-degree coordinate-power complete intersection realizes the
predicted Hilbert series in every degree. The variables may have arbitrary
positive powers and any subset of variables may be used. -/

@[expose] public section

noncomputable section

namespace FrobergFourMixed.MonomialCI

open MvPolynomial Module
open scoped BigOperators

variable {n r : ℕ}

abbrev DegreeExponent (n t : ℕ) := {a : Fin n →₀ ℕ // a.degree = t}

instance degreeExponentFintype (n t : ℕ) : Fintype (DegreeExponent n t) :=
  Fintype.ofEquiv (Sym (Fin n) t) (Sym.equivNatSum (Fin n) t)

/-- The degree-`t` monomials surviving bounds on the active coordinates. -/
abbrev BoundedExponents (e : Fin r ↪ Fin n) (d : Fin r → ℕ) (s : Finset (Fin r)) (t : ℕ) :=
  {a : DegreeExponent n t // ∀ i ∈ s, a.val (e i) < d i}

instance boundedExponentsFintype (e : Fin r ↪ Fin n) (d : Fin r → ℕ) (s : Finset (Fin r))
    (t : ℕ) : Fintype (BoundedExponents e d s t) := by
  classical
  unfold BoundedExponents
  infer_instance

def boundedCount (e : Fin r ↪ Fin n) (d : Fin r → ℕ) (s : Finset (Fin r)) (t : ℕ) : ℕ :=
  Fintype.card (BoundedExponents e d s t)

private theorem boundedCount_empty (e : Fin r ↪ Fin n) (d : Fin r → ℕ) (t : ℕ) :
    boundedCount e d ∅ t = (n + t - 1).choose t := by
  let E : BoundedExponents e d ∅ t ≃ DegreeExponent n t :=
    { toFun := Subtype.val
      invFun := fun a => ⟨a, by simp⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let E' : Sym (Fin n) t ≃ DegreeExponent n t := Sym.equivNatSum (Fin n) t
  rw [boundedCount, Fintype.card_congr E, ← Fintype.card_congr E', Sym.card_sym_eq_choose]
  simp

private def shiftedBoundedEquiv (e : Fin r ↪ Fin n) (d : Fin r → ℕ)
    {s : Finset (Fin r)} {j : Fin r} (hj : j ∉ s) {t : ℕ} (hdt : d j ≤ t) :
    BoundedExponents e d s (t - d j) ≃
      {a : BoundedExponents e d s t // d j ≤ a.val.val (e j)} := by
  let f : BoundedExponents e d s (t - d j) →
      {a : BoundedExponents e d s t // d j ≤ a.val.val (e j)} :=
    fun a => ⟨⟨⟨a.val.val + Finsupp.single (e j) (d j), by
      rw [map_add, Finsupp.degree_single, a.val.property]
      omega⟩, by
      intro i hi
      have hne : e j ≠ e i := fun h => hj (e.injective h ▸ hi)
      simpa only [Finsupp.add_apply, Finsupp.single_eq_of_ne' hne, add_zero] using a.property i hi⟩,
      by simp only [Finsupp.add_apply, Finsupp.single_eq_same]; omega⟩
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro a b h
    apply Subtype.ext
    apply Subtype.ext
    exact add_right_cancel (congrArg (fun a => a.val.val.val) h)
  · intro a
    have hs : Finsupp.single (e j) (d j) ≤ a.val.val.val :=
      Finsupp.single_le_iff.mpr a.property
    obtain ⟨b, hb⟩ := le_iff_exists_add.mp hs
    have heq : a.val.val.val = b + Finsupp.single (e j) (d j) := by
      simpa only [add_comm] using hb
    have hdeg : b.degree = t - d j := by
      have h := congrArg Finsupp.degree heq
      rw [a.val.val.property, map_add, Finsupp.degree_single] at h
      omega
    refine ⟨⟨⟨b, hdeg⟩, ?_⟩, Subtype.ext (Subtype.ext (Subtype.ext heq.symm))⟩
    intro i hi
    have hne : e j ≠ e i := fun h => hj (e.injective h ▸ hi)
    have h := congrArg (fun a : Fin n →₀ ℕ => a (e i)) heq
    simp only [Finsupp.add_apply, Finsupp.single_eq_of_ne' hne, add_zero] at h
    rw [← h]
    exact a.val.property i hi

/-- Adding one coordinate bound excludes the monomials divisible by that power. -/
theorem boundedCount_insert (e : Fin r ↪ Fin n) (d : Fin r → ℕ) {s : Finset (Fin r)}
    {j : Fin r} (hj : j ∉ s) (t : ℕ) :
    boundedCount e d (insert j s) t +
      (if d j ≤ t then boundedCount e d s (t - d j) else 0) = boundedCount e d s t := by
  classical
  let E : BoundedExponents e d (insert j s) t ≃
      {a : BoundedExponents e d s t // a.val.val (e j) < d j} :=
    { toFun := fun a => ⟨⟨a.val, fun i hi => a.property i (Finset.mem_insert_of_mem hi)⟩,
        a.property _ (Finset.mem_insert_self _ _)⟩
      invFun := fun a => ⟨a.val.val, by
        intro i hi
        rcases Finset.mem_insert.mp hi with rfl | hi
        · exact a.property
        · exact a.val.property i hi⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hsum : Fintype.card {a : BoundedExponents e d s t // a.val.val (e j) < d j} +
      Fintype.card {a : BoundedExponents e d s t // d j ≤ a.val.val (e j)} = boundedCount e d s t := by
    have hc := Fintype.card_subtype_compl (fun a : BoundedExponents e d s t => a.val.val (e j) < d j)
    have hle := Fintype.card_subtype_le (fun a : BoundedExponents e d s t => a.val.val (e j) < d j)
    simp only [not_lt] at hc
    unfold boundedCount
    omega
  rw [show boundedCount e d (insert j s) t = _ from Fintype.card_congr E]
  by_cases hdt : d j ≤ t
  · rw [ite_eq_left hdt,
      show boundedCount e d s (t - d j) = _ from Fintype.card_congr (shiftedBoundedEquiv e d hj hdt)]
    exact hsum
  · let : IsEmpty {a : BoundedExponents e d s t // d j ≤ a.val.val (e j)} := ⟨fun a => by
      have h := Finsupp.le_degree (e j) a.val.val.val
      rw [a.val.val.property] at h
      have ha := a.property
      omega⟩
    have hz : Fintype.card {a : BoundedExponents e d s t // d j ≤ a.val.val (e j)} = 0 :=
      Fintype.card_eq_zero
    rw [ite_eq_right hdt, ← hsum, hz]

/-- The signed series for the active equations. -/
def partialPrediction (n : ℕ) (d : Fin r → ℕ) (s : Finset (Fin r)) : PowerSeries ℤ :=
  (∏ i ∈ s, (1 - PowerSeries.X ^ d i)) * (PowerSeries.invOneSubPow ℤ n).val

theorem coeff_partialPrediction (hn : 0 < n) (e : Fin r ↪ Fin n) (d : Fin r → ℕ)
    (s : Finset (Fin r)) (t : ℕ) :
    PowerSeries.coeff t (partialPrediction n d s) = (boundedCount e d s t : ℤ) := by
  classical
  induction s using Finset.induction_on generalizing t with
  | empty =>
    rw [boundedCount_empty, partialPrediction, Finset.prod_empty, one_mul,
      PowerSeries.invOneSubPow_val_eq_mk_sub_one_add_choose_of_pos ℤ n hn, PowerSeries.coeff_mk]
    have h : n + t - 1 = t + (n - 1) := by omega
    rw [Nat.choose_symm_of_eq_add h]
    congr 2
    omega
  | @insert j s hj ih =>
    have hins : partialPrediction n d (insert j s) = partialPrediction n d s -
        partialPrediction n d s * PowerSeries.X ^ d j := by
      simp only [partialPrediction, Finset.prod_insert hj]
      ring
    rw [hins, map_sub, PowerSeries.coeff_mul_X_pow', ih]
    have hc := boundedCount_insert e d hj t
    by_cases hdt : d j ≤ t
    · rw [ite_eq_left hdt, ih]
      rw [ite_eq_left hdt] at hc
      omega
    · rw [ite_eq_right hdt, sub_zero]
      rw [ite_eq_right hdt, add_zero] at hc
      exact_mod_cast hc.symm

private theorem boundedCount_pos_of_le {e : Fin r ↪ Fin n} {d : Fin r → ℕ} {s : Finset (Fin r)}
    {t u : ℕ} (ht : 0 < boundedCount e d s t) (hu : u ≤ t) : 0 < boundedCount e d s u := by
  obtain ⟨a⟩ := Fintype.card_pos_iff.mp ht
  have hut : u ≤ a.val.val.degree := by rw [a.val.property]; exact hu
  obtain ⟨b, hba, hdeg⟩ := Finsupp.exists_le_degree_eq a.val.val u hut
  exact Fintype.card_pos_iff.mpr ⟨⟨⟨b, hdeg⟩, fun i hi => (hba (e i)).trans_lt (a.property i hi)⟩⟩

variable (K : Type*) [Field K]

def partialIdeal (e : Fin r ↪ Fin n) (d : Fin r → ℕ) (s : Finset (Fin r)) : Ideal (Poly K n) :=
  Ideal.span ((fun i => (X (e i) : Poly K n) ^ d i) '' (s : Set (Fin r)))

private theorem mem_partialIdeal (e : Fin r ↪ Fin n) (d : Fin r → ℕ) (s : Finset (Fin r))
    {p : Poly K n} : p ∈ partialIdeal K e d s ↔ ∀ a ∈ p.support, ∃ i ∈ s, d i ≤ a (e i) := by
  classical
  have he : ((fun a : Fin n →₀ ℕ => monomial a (1 : K)) ''
      ((fun i => Finsupp.single (e i) (d i)) '' (s : Set (Fin r)))) =
      ((fun i => (X (e i) : Poly K n) ^ d i) '' (s : Set (Fin r))) := by
    rw [Set.image_image]
    simp only [X_pow_eq_monomial]
  rw [partialIdeal, ← he, mem_ideal_span_monomial_image]
  constructor
  · intro h a ha
    obtain ⟨_, ⟨i, hi, rfl⟩, hia⟩ := h a ha
    exact ⟨i, hi, Finsupp.single_le_iff.mp hia⟩
  · intro h a ha
    obtain ⟨i, hi, hia⟩ := h a ha
    exact ⟨Finsupp.single (e i) (d i), ⟨i, hi, rfl⟩, Finsupp.single_le_iff.mpr hia⟩

private def boundedCoefficients (e : Fin r ↪ Fin n) (d : Fin r → ℕ) (s : Finset (Fin r))
    (t : ℕ) : Forms K n t →ₗ[K] (BoundedExponents e d s t → K) where
  toFun p a := p.val.coeff a.val.val
  map_add' _ _ := by ext a; simp
  map_smul' _ _ := by ext a; simp

theorem hilbertFunction_partialIdeal_eq_count (e : Fin r ↪ Fin n) (d : Fin r → ℕ)
    (s : Finset (Fin r)) (t : ℕ) :
    hilbertFunction K n (partialIdeal K e d s) t = boundedCount e d s t := by
  classical
  let C := boundedCoefficients K e d s t
  have hC : Function.Surjective C := by
    intro c
    let p : Forms K n t := ⟨∑ a : BoundedExponents e d s t, monomial a.val.val (c a),
      MvPolynomial.IsHomogeneous.sum _ _ t (fun a _ => isHomogeneous_monomial _ a.val.property)⟩
    refine ⟨p, ?_⟩
    ext a
    change (∑ b : BoundedExponents e d s t, monomial b.val.val (c b)).coeff a.val.val = c a
    have hinj : Function.Injective (fun a : BoundedExponents e d s t => a.val.val) :=
      fun _ _ h => Subtype.ext (Subtype.ext h)
    simp [coeff_monomial, hinj.eq_iff]
  have hker : LinearMap.ker C = LinearMap.ker (formToRingQuotient K n (partialIdeal K e d s) t) := by
    ext p
    rw [LinearMap.mem_ker, LinearMap.mem_ker]
    change C p = 0 ↔ Ideal.Quotient.mk (partialIdeal K e d s) p.val = 0
    rw [Ideal.Quotient.eq_zero_iff_mem, mem_partialIdeal]
    constructor
    · intro h a ha
      by_contra! hbad
      have hdeg : a.degree = t := by
        simpa only [Finsupp.degree_apply] using (p.property.degree_eq_sum_deg_support ha).symm
      let b : BoundedExponents e d s t := ⟨⟨a, hdeg⟩, hbad⟩
      exact (mem_support_iff.mp ha) (congrFun h b)
    · intro h
      ext a
      change p.val.coeff a.val.val = 0
      by_contra hn
      obtain ⟨i, hi, hd⟩ := h a.val.val (mem_support_iff.mpr hn)
      exact (not_lt_of_ge hd) (a.property i hi)
  let : Module.Finite K (Forms K n t) := Module.Finite.of_basis (formsBasis K n t)
  have h₁ := C.finrank_range_add_finrank_ker
  have h₂ := (formToRingQuotient K n (partialIdeal K e d s) t).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hC, finrank_top, Module.finrank_fintype_fun_eq_card, hker] at h₁
  change boundedCount e d s t + _ = _ at h₁
  change hilbertFunction K n (partialIdeal K e d s) t + _ = _ at h₂
  omega

/-- The mixed coordinate powers as a tuple of homogeneous polynomials. -/
def coordinatePowerTuple (e : Fin r ↪ Fin n) (d : Fin r → ℕ) (i : Fin r) : Forms K n (d i) :=
  ⟨X (e i) ^ d i, isHomogeneous_X_pow (e i) (d i)⟩

theorem degreeIdeal_coordinatePowerTuple (e : Fin r ↪ Fin n) (d : Fin r → ℕ) :
    degreeIdeal K n d (coordinatePowerTuple K e d) = partialIdeal K e d Finset.univ := by
  simp [degreeIdeal, coordinatePowerTuple, partialIdeal]

/-- The actual coordinate-power quotient has the untruncated signed coefficient. -/
theorem coordinatePower_hilbertFunction_coefficient (hn : 0 < n) (e : Fin r ↪ Fin n)
    (d : Fin r → ℕ) (t : ℕ) :
    (hilbertFunction K n (degreeIdeal K n d (coordinatePowerTuple K e d)) t : ℤ) =
      predictionCoefficient n d t := by
  rw [degreeIdeal_coordinatePowerTuple, hilbertFunction_partialIdeal_eq_count]
  exact (coeff_partialPrediction hn e d Finset.univ t).symm

/-- The coordinate-power quotient has the predicted Hilbert function in every degree. -/
theorem coordinatePower_hilbertFunction (hn : 0 < n) (e : Fin r ↪ Fin n) (d : Fin r → ℕ)
    (t : ℕ) : hilbertFunction K n (degreeIdeal K n d (coordinatePowerTuple K e d)) t =
      predictedHilbertFunction n d t := by
  classical
  have hcoeff (u : ℕ) : predictionCoefficient n d u = (boundedCount e d Finset.univ u : ℤ) :=
    coeff_partialPrediction hn e d Finset.univ u
  rw [degreeIdeal_coordinatePowerTuple, hilbertFunction_partialIdeal_eq_count]
  unfold predictedHilbertFunction positiveTruncation
  by_cases ht : 0 < boundedCount e d Finset.univ t
  · rw [ite_eq_left, hcoeff, Int.toNat_natCast]
    intro u hu
    rw [hcoeff]
    exact_mod_cast boundedCount_pos_of_le ht (by simpa using hu)
  · rw [ite_eq_right]
    · omega
    · intro h
      have hf := h t (Finset.mem_range.mpr (Nat.lt_succ_self _))
      rw [hcoeff] at hf
      omega

@[simp]
theorem degreeIdeal_coordinatePowerTuple_refl (d : Fin n → ℕ) :
    degreeIdeal K n d (coordinatePowerTuple K (Function.Embedding.refl _) d) = ideal K d := rfl

theorem hilbertFunction_eq_predictionCoefficient (hn : 0 < n) (d : Fin n → ℕ) (t : ℕ) :
    (hilbertFunction K n (ideal K d) t : ℤ) = predictionCoefficient n d t :=
  coordinatePower_hilbertFunction_coefficient K hn (Function.Embedding.refl _) d t

theorem hilbertFunction_eq_predictedHilbertFunction (hn : 0 < n) (d : Fin n → ℕ) (t : ℕ) :
    hilbertFunction K n (ideal K d) t = predictedHilbertFunction n d t :=
  coordinatePower_hilbertFunction K hn (Function.Embedding.refl _) d t

end FrobergFourMixed.MonomialCI

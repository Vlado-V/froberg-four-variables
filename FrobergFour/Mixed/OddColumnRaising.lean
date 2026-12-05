module

public import FrobergFour.Mixed.CoordinateSection
public import FrobergFour.Mixed.FourPowerSpan
public import FrobergFour.Mixed.Multiplication
import Mathlib.Tactic

/-! The homogeneous hyperplane lifting step used to raise the degrees of one
or two columns of a Pfaffian ideal in the odd part of Lemma B.3. -/

@[expose] public section

noncomputable section

namespace FrobergFourMixed.OddColumnRaising

open MvPolynomial Finset
open scoped BigOperators

variable {K I : Type*} [Field K] [DecidableEq I] {n : ℕ}

def unchangedIdeal (G : I → Poly K n) (raised : Finset I) : Ideal (Poly K n) :=
  Ideal.span (Set.range (fun i : {i // i ∉ raised} => G i.val))

def raiseSelected (L : Poly K n) (G : I → Poly K n) (raised : Finset I) (i : I) :
    Poly K n :=
  if i ∈ raised then L * G i else G i

theorem raiseSelected_isHomogeneous (L : Forms K n 1) (d : I → ℕ) (G : I → Poly K n)
    (hG : ∀ i, (G i).IsHomogeneous (d i)) (raised : Finset I) (i : I) :
    (raiseSelected L.val G raised i).IsHomogeneous (if i ∈ raised then d i + 1 else d i) := by
  by_cases h : i ∈ raised
  · simp only [raiseSelected, ite_eq_left h]
    simpa only [Nat.add_comm] using L.property.mul (hG i)
  · simpa only [raiseSelected, ite_eq_right h] using hG i

attribute [local instance] MvPolynomial.gradedAlgebra

omit [DecidableEq I] in
theorem unchangedIdeal_isHomogeneous (G : I → Poly K n) (raised : Finset I)
    (d : I → ℕ) (hG : ∀ i, (G i).IsHomogeneous (d i)) :
    (unchangedIdeal G raised).IsHomogeneous (homogeneousSubmodule (Fin n) K) := by
  apply Ideal.homogeneous_span
  rintro u ⟨i, rfl⟩
  exact ⟨d i.val, hG i.val⟩

/-- If the unchanged columns fill the hyperplane section and the preceding
degree is generated, raising the selected columns preserves generation in
the next degree. The colon hypothesis is multiplication by the actual plane
equation on the quotient by the ideal. -/
theorem raiseSelected_generates_next [Fintype I] (J : Ideal (Poly K n))
    (L : Forms K n 1) (d : I → ℕ) (G : I → Poly K n) (hG : ∀ i, (G i).IsHomogeneous (d i))
    (hGJ : ∀ i, G i ∈ J) (raised : Finset I) (v : ℕ)
    (hcolon : ∀ p : Poly K n, L.val * p ∈ J → p ∈ J)
    (hold : ∀ g : Forms K n v, g.val ∈ J → g.val ∈ Ideal.span (Set.range G))
    (hplane : ∀ f : Forms K n (v + 1), f.val ∈ J →
      f.val ∈ Ideal.span {L.val} ⊔ unchangedIdeal G raised) :
    ∀ f : Forms K n (v + 1), f.val ∈ J →
      f.val ∈ Ideal.span (Set.range (raiseSelected L.val G raised)) := by
  let J' := Ideal.span (Set.range (raiseSelected L.val G raised))
  have hfixJ : unchangedIdeal G raised ≤ J := by
    apply Ideal.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact hGJ i.val
  have hfixJ' : unchangedIdeal G raised ≤ J' := by
    apply Ideal.span_le.mpr
    rintro _ ⟨i, rfl⟩
    apply Ideal.subset_span
    refine ⟨i.val, ?_⟩
    exact ite_eq_right i.property
  have hJ' (i : I) : L.val * G i ∈ J' := by
    have hi : raiseSelected L.val G raised i ∈ J' := Ideal.subset_span ⟨i, rfl⟩
    by_cases h : i ∈ raised
    · simpa only [raiseSelected, ite_eq_left h] using hi
    · exact J'.mul_mem_left L.val (by simpa only [raiseSelected, ite_eq_right h] using hi)
  intro f hf
  obtain ⟨u, hu, w, hw, huw⟩ := Submodule.mem_sup.mp (hplane f hf)
  obtain ⟨g, hg⟩ := Ideal.mem_span_singleton.mp hu
  rw [hg] at huw
  have hwu : homogeneousComponent (v + 1) w ∈ unchangedIdeal G raised :=
    homogeneousComponent_mem_of_mem (unchangedIdeal_isHomogeneous G raised d hG) hw _
  let g' : Forms K n v := ⟨homogeneousComponent v g, homogeneousComponent_mem _ _⟩
  have heq : L.val * g'.val + homogeneousComponent (v + 1) w = f.val := by
    have h := congrArg (homogeneousComponent (v + 1)) huw
    rw [map_add, homogeneousComponent_eq_self f.property,
      homogeneousComponent_mul_project L] at h
    simpa [g', projectMultiplier] using h
  have hgJ : g'.val ∈ J := by
    apply hcolon
    have he : L.val * g'.val = f.val - homogeneousComponent (v + 1) w :=
      eq_sub_of_add_eq heq
    rw [he]
    exact J.sub_mem hf (hfixJ hwu)
  obtain ⟨c, hc⟩ := Ideal.mem_span_range_iff_exists_fun.mp (hold g' hgJ)
  have hLg : L.val * g'.val ∈ J' := by
    rw [← hc, Finset.mul_sum]
    apply J'.sum_mem
    intro i _
    rw [mul_left_comm]
    exact J'.mul_mem_left (c i) (hJ' i)
  rw [← heq]
  exact J'.add_mem hLg (hfixJ' hwu)

omit [DecidableEq I] in
/-- If four unchanged columns restrict to nonzero scalar multiples of the
four binary quadratic powers, the Lefschetz degree bound fills the entire
plane in that degree. -/
theorem coordinateSection_unchanged_four_powers [CharZero K]
    (G : I → Poly K 4) (raised : Finset I) (j : Fin 4 → I)
    (hj : ∀ i, j i ∉ raised) (e : Fin 4 → ℕ) (he : ∀ i, 1 ≤ e i)
    (c : Fin 4 → K) (hc : ∀ i, c i ≠ 0)
    (himage : ∀ i, coordinateSection 3 (G (j i)) =
      C (c i) * FourPowerSpan.binaryQuadraticDirections K i ^ e i)
    (t : ℕ) (hbound : (∑ i, e i) ≤ 2 * t + 2) :
    ∀ f : Forms K 4 t, f.val ∈ Ideal.span {X 0} ⊔ unchangedIdeal G raised := by
  let φ := (coordinateSection (K := K) 3).toRingHom
  let I' := unchangedIdeal G raised
  have hmap : Ideal.span (Set.range (fun i => FourPowerSpan.binaryQuadraticDirections K i ^ e i))
      ≤ I'.map φ := by
    apply Ideal.span_le.mpr
    rintro _ ⟨i, rfl⟩
    have hm : φ (G (j i)) ∈ I'.map φ :=
      Ideal.mem_map_of_mem φ (Ideal.subset_span ⟨⟨j i, hj i⟩, rfl⟩)
    change coordinateSection 3 (G (j i)) ∈ I'.map φ at hm
    rw [himage i] at hm
    have hann := (I'.map φ).mul_mem_left (C (c i)⁻¹) hm
    rwa [← mul_assoc, ← C_mul, inv_mul_cancel₀ (hc i), C_1, one_mul] at hann
  intro f
  let f' := coordinateSectionForms 3 t f
  have hf := FourPowerSpan.binary_quadratic_four_powers_span K e t he hbound f'
  have hh : f.val ∈ (I'.map φ).comap φ := hmap hf
  have hsurj : Function.Surjective φ := coordinateSection_surjective 3
  rw [Ideal.comap_map_of_surjective φ hsurj, ← RingHom.ker_eq_comap_bot,
    coordinateSection_ker, sup_comm] at hh
  exact hh

end FrobergFourMixed.OddColumnRaising

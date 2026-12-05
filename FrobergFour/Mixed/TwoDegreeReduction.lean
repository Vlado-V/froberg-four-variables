module

public import FrobergFour.Mixed.Multiplication
public import FrobergFour.Mixed.CoordinateSection
public import FrobergFour.Mixed.PredictionCutoff
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Homology.HomologySequence
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring

/-! The prefix-homology and hyperplane reductions underlying Proposition 2.1.
Internal degrees are integers so that negative pieces and degree shifts have
their usual meanings. -/

public section

open LinearMap Module
open scoped BigOperators

namespace FrobergFourMixed

section Exactness

variable {K A B C : Type*} [Field K]
  [AddCommGroup A] [Module K A]
  [AddCommGroup B] [Module K B]
  [AddCommGroup C] [Module K C]

/-- The dimension bound at the middle term of an exact sequence. -/
theorem finrank_le_of_exact [FiniteDimensional K A] [FiniteDimensional K B]
    [FiniteDimensional K C] (f : A →ₗ[K] B) (g : B →ₗ[K] C)
    (hex : Function.Exact f g) :
    finrank K B ≤ finrank K A + finrank K C := by
  have eq := g.finrank_range_add_finrank_ker
  rw [hex.linearMap_ker_eq] at eq
  have h₁ := f.finrank_range_le
  have h₂ := Submodule.finrank_le g.range
  omega

/-- An injective third map in a four-term exact segment makes the first map
surjective. This is the relevant part of the prefix homology sequence. -/
theorem surjective_of_exact_of_injective {D : Type*} [AddCommGroup D] [Module K D]
    (f : A →ₗ[K] B) (g : B →ₗ[K] C) (h : C →ₗ[K] D)
    (hfg : Function.Exact f g) (hgh : Function.Exact g h)
    (hinj : Function.Injective h) :
    Function.Surjective f := by
  intro b
  apply (hfg b).mp
  apply hinj
  simpa using (hgh (g b)).mpr ⟨b, rfl⟩

/-- Cycles modulo the submodule of incoming boundaries. -/
abbrev LinearHomology (incoming : A →ₗ[K] B) (outgoing : B →ₗ[K] C) :=
  outgoing.ker ⧸ incoming.range.comap outgoing.ker.subtype

/-- Splitting a chain term into boundaries, homology, and the range of its
outgoing differential gives the rank identity used in the Euler sum. -/
theorem finrank_homology_add_boundary_ranks [FiniteDimensional K B]
    (incoming : A →ₗ[K] B) (outgoing : B →ₗ[K] C)
    (hcomplex : outgoing.comp incoming = 0) :
    finrank K (LinearHomology incoming outgoing) +
      finrank K incoming.range + finrank K outgoing.range = finrank K B := by
  have hsub := LinearMap.range_le_ker_iff.mpr hcomplex
  have hbd := (Submodule.comapSubtypeEquivOfLe hsub).finrank_eq
  rw [← hbd]
  change finrank K (outgoing.ker ⧸ incoming.range.comap outgoing.ker.subtype) +
    finrank K (incoming.range.comap outgoing.ker.subtype) + finrank K outgoing.range = _
  rw [Submodule.finrank_quotient_add_finrank, add_comm]
  exact outgoing.finrank_range_add_finrank_ker

end Exactness

section FirstHomology

noncomputable section

variable {K : Type*} [Field K] {n r : ℕ} {d : Fin r → ℕ}

/-- The second Koszul term is indexed by the increasing pairs of generators. -/
abbrev KoszulPair (r : ℕ) := {p : Fin r × Fin r // p.1 < p.2}

private def multiplyShifted (s e t : ℕ) {a : ℕ} (f : Forms K n a) (hs : s = e + a) :
    Multipliers K n s t →ₗ[K] Multipliers K n e t where
  toFun x := ⟨f.val * x.val, by
    by_cases h : s ≤ t
    · have he : e ≤ t := by omega
      have hx : x.val.IsHomogeneous (t - s) := by
        simpa [Multipliers, h] using x.property
      have hd : a + (t - s) = t - e := by omega
      simpa only [Multipliers, ite_eq_left he, MvPolynomial.mem_homogeneousSubmodule, hd] using
        f.property.mul hx
    · have hx : x.val = 0 := by simpa [Multipliers, h] using x.property
      simpa only [hx, mul_zero] using (Multipliers K n e t).zero_mem⟩
  map_add' x y := Subtype.ext (mul_add _ _ _)
  map_smul' c x := Subtype.ext (mul_smul_comm _ _ _)

private def pairBoundary (f : (i : Fin r) → Forms K n (d i)) (p : KoszulPair r) (t : ℕ) :
    Multipliers K n (d p.val.1 + d p.val.2) t →ₗ[K]
      ((i : Fin r) → Multipliers K n (d i) t) :=
  LinearMap.pi fun i =>
    (if h : i = p.val.1 then multiplyShifted _ _ t (f p.val.2) (by rw [h]) else 0) -
      (if h : i = p.val.2 then multiplyShifted _ _ t (f p.val.1) (by rw [h, add_comm]) else 0)

private theorem pairBoundary_val (f : (i : Fin r) → Forms K n (d i))
    (p : KoszulPair r) (t : ℕ) (a : Multipliers K n (d p.val.1 + d p.val.2) t) (i : Fin r) :
    (pairBoundary f p t a i).val =
      (if i = p.val.1 then (f p.val.2).val * a.val else 0) -
        (if i = p.val.2 then (f p.val.1).val * a.val else 0) := by
  simp only [pairBoundary, LinearMap.pi_apply, LinearMap.sub_apply, Submodule.coe_sub]
  by_cases h₁ : i = p.val.1 <;> by_cases h₂ : i = p.val.2 <;>
    simp [h₁, h₂, multiplyShifted, ne_of_lt p.property, ne_of_gt p.property]

private theorem multiplication_pairBoundary (f : (i : Fin r) → Forms K n (d i))
    (p : KoszulPair r) (t : ℕ) (a : Multipliers K n (d p.val.1 + d p.val.2) t) :
    multiplication f t (pairBoundary f p t a) = 0 := by
  apply Subtype.ext
  rw [multiplication_val]
  simp only [pairBoundary_val, ZeroMemClass.coe_zero, mul_sub, mul_ite, mul_zero,
    Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  ring

/-- The incoming Koszul differential of the mixed list in internal degree `t`. -/
def koszulBoundary (f : (i : Fin r) → Forms K n (d i)) (t : ℕ) :
    ((p : KoszulPair r) → Multipliers K n (d p.val.1 + d p.val.2) t) →ₗ[K]
      ((i : Fin r) → Multipliers K n (d i) t) :=
  ∑ p, (pairBoundary f p t).comp (LinearMap.proj p)

theorem koszulBoundary_val (f : (i : Fin r) → Forms K n (d i)) (t : ℕ)
    (a : (p : KoszulPair r) → Multipliers K n (d p.val.1 + d p.val.2) t) (i : Fin r) :
    (koszulBoundary f t a i).val = ∑ p : KoszulPair r,
      ((if i = p.val.1 then (f p.val.2).val * (a p).val else 0) -
        (if i = p.val.2 then (f p.val.1).val * (a p).val else 0)) := by
  simp only [koszulBoundary, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply,
    Finset.sum_apply, Submodule.coe_sum, pairBoundary_val]

theorem multiplication_comp_koszulBoundary_zero
    (f : (i : Fin r) → Forms K n (d i)) (t : ℕ) :
    (multiplication f t).comp (koszulBoundary f t) = 0 := by
  ext a
  simp only [LinearMap.comp_apply, koszulBoundary, LinearMap.sum_apply, LinearMap.proj_apply,
    map_sum, multiplication_pairBoundary, Finset.sum_const_zero, LinearMap.zero_apply]

/-- Actual first homology of the degree-`t` Koszul strand of the generators. -/
abbrev FirstKoszulHomology (f : (i : Fin r) → Forms K n (d i)) (t : ℕ) :=
  LinearHomology (koszulBoundary f t) (multiplication f t)

theorem finrank_firstKoszulHomology_add_boundary_ranks
    (f : (i : Fin r) → Forms K n (d i)) (t : ℕ) :
    finrank K (FirstKoszulHomology f t) +
      finrank K (koszulBoundary f t).range +
      finrank K (multiplication f t).range =
      ∑ i, if d i ≤ t then (n + (t - d i) - 1).choose (t - d i) else 0 := by
  rw [← finrank_multiplication_source (K := K) d t]
  exact finrank_homology_add_boundary_ranks (koszulBoundary f t) (multiplication f t)
    (multiplication_comp_koszulBoundary_zero f t)

theorem firstKoszulHomology_finrank_zero_iff_exact
    (f : (i : Fin r) → Forms K n (d i)) (t : ℕ) :
    finrank K (FirstKoszulHomology f t) = 0 ↔
      Function.Exact (koszulBoundary f t) (multiplication f t) := by
  have hle := LinearMap.range_le_ker_iff.mpr (multiplication_comp_koszulBoundary_zero f t)
  have heq := finrank_homology_add_boundary_ranks _ _ (multiplication_comp_koszulBoundary_zero f t)
  change finrank K (FirstKoszulHomology f t) + _ + _ = _ at heq
  rw [← (multiplication f t).finrank_range_add_finrank_ker] at heq
  rw [LinearMap.exact_iff]
  constructor
  · intro hzero
    exact (Submodule.eq_of_le_of_finrank_le hle (by omega)).symm
  · intro h
    have hdim : finrank K (multiplication f t).ker = finrank K (koszulBoundary f t).range := by
      rw [h]
    omega

/-- If no pair can contribute at degree `t`, there are no Koszul
boundaries in the multiplication kernel. -/
theorem koszulBoundary_eq_zero_of_no_pairs
    (f : (i : Fin r) → Forms K n (d i)) (t : ℕ)
    (hpairs : ∀ i j : Fin r, i < j → t < d i + d j) :
    koszulBoundary f t = 0 := by
  apply LinearMap.ext
  intro a
  simp only [koszulBoundary, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply,
    LinearMap.zero_apply]
  refine Finset.sum_eq_zero fun p _ => ?_
  have hnot : ¬ d p.val.1 + d p.val.2 ≤ t := not_le.mpr (hpairs _ _ p.property)
  have ha : a p = 0 := by
    apply Subtype.ext
    simpa [Multipliers, hnot] using (a p).property
  simp [ha]

theorem finrank_firstKoszulHomology_eq_ker_of_no_pairs
    (f : (i : Fin r) → Forms K n (d i)) (t : ℕ)
    (hpairs : ∀ i j : Fin r, i < j → t < d i + d j) :
    finrank K (FirstKoszulHomology f t) = finrank K (multiplication f t).ker := by
  have heq := finrank_homology_add_boundary_ranks _ _ (multiplication_comp_koszulBoundary_zero f t)
  rw [← (multiplication f t).finrank_range_add_finrank_ker] at heq
  have hzero : finrank K (koszulBoundary f t).range = 0 := by
    rw [koszulBoundary_eq_zero_of_no_pairs f t hpairs, LinearMap.range_zero, finrank_bot]
  change finrank K (FirstKoszulHomology f t) + _ + _ = _ at heq
  omega

end

end FirstHomology

section HomologySequence

open CategoryTheory HomologicalComplex

variable {K : Type*} [Field K]
  {S : ShortComplex (ChainComplex (ModuleCat K) ℕ)}

/-- At the middle complex, the homology dimension is bounded by the sum of
the dimensions of the two ends of the short exact sequence. -/
theorem homology_finrank_middle_le (hS : S.ShortExact) (q : ℕ)
    [FiniteDimensional K (S.X₁.homology q)]
    [FiniteDimensional K (S.X₂.homology q)]
    [FiniteDimensional K (S.X₃.homology q)] :
    finrank K (S.X₂.homology q) ≤
      finrank K (S.X₁.homology q) + finrank K (S.X₃.homology q) := by
  exact finrank_le_of_exact (homologyMap S.f q).hom (homologyMap S.g q).hom
    (LinearMap.exact_iff.mpr (hS.homology_exact₂ q).moduleCat_range_eq_ker.symm)

/-- The bound at the differential on homology that lowers the
homological degree. -/
theorem homology_finrank_quotient_le (hS : S.ShortExact) (q : ℕ)
    [FiniteDimensional K (S.X₂.homology (q + 1))]
    [FiniteDimensional K (S.X₃.homology (q + 1))]
    [FiniteDimensional K (S.X₁.homology q)] :
    finrank K (S.X₃.homology (q + 1)) ≤
      finrank K (S.X₂.homology (q + 1)) + finrank K (S.X₁.homology q) := by
  exact finrank_le_of_exact (homologyMap S.g (q + 1)).hom (hS.δ (q + 1) q rfl).hom
    (LinearMap.exact_iff.mpr (hS.homology_exact₃ (q + 1) q rfl).moduleCat_range_eq_ker.symm)

/-- The bound at the subcomplex term immediately after a connecting map. -/
theorem homology_finrank_subcomplex_le (hS : S.ShortExact) (q : ℕ)
    [FiniteDimensional K (S.X₁.homology q)]
    [FiniteDimensional K (S.X₂.homology q)]
    [FiniteDimensional K (S.X₃.homology (q + 1))] :
    finrank K (S.X₁.homology q) ≤
      finrank K (S.X₂.homology q) + finrank K (S.X₃.homology (q + 1)) := by
  have h := finrank_le_of_exact (hS.δ (q + 1) q rfl).hom (homologyMap S.f q).hom
    (LinearMap.exact_iff.mpr (hS.homology_exact₁ (q + 1) q rfl).moduleCat_range_eq_ker.symm)
  exact h.trans_eq (Nat.add_comm _ _)

/-- Injectivity of the connecting homomorphism makes the map out of the
subcomplex surjective in the degree above it. -/
theorem homology_finrank_middle_le_of_injective_connecting
    (hS : S.ShortExact) (q : ℕ)
    [FiniteDimensional K (S.X₁.homology (q + 1))]
    [FiniteDimensional K (S.X₂.homology (q + 1))]
    (hinj : Function.Injective (hS.δ (q + 1) q rfl).hom) :
    finrank K (S.X₂.homology (q + 1)) ≤ finrank K (S.X₁.homology (q + 1)) := by
  have hsurj := surjective_of_exact_of_injective
    (homologyMap S.f (q + 1)).hom (homologyMap S.g (q + 1)).hom (hS.δ (q + 1) q rfl).hom
    (LinearMap.exact_iff.mpr (hS.homology_exact₂ (q + 1)).moduleCat_range_eq_ker.symm)
    (LinearMap.exact_iff.mpr (hS.homology_exact₃ (q + 1) q rfl).moduleCat_range_eq_ker.symm)
    hinj
  exact LinearMap.finrank_le_finrank_of_surjective hsurj

end HomologySequence

section Prefix

/-- Vanishing below the first zero of each prefix quotient, and vanishing of
higher restricted homology up to the endpoint. The first-degree bound comes
from exactness and injective multiplication on the preceding quotient. -/
theorem prefix_homology_vanishing
    (H : ℕ → ℕ → ℤ → ℕ) (d : ℕ → ℤ) (before : ℕ → ℤ → Prop) (E : ℤ)
    (hd : ∀ i, 0 ≤ d i)
    (hbase : ∀ q v, 0 < q → H 0 q v = 0)
    (hbefore : ∀ i v, before (i + 1) v → before i v)
    (hshift : ∀ i v, v ≤ E → before i (v - d i))
    (hfirst : ∀ i v, before (i + 1) v → H (i + 1) 1 v ≤ H i 1 v)
    (hhigher : ∀ i q v, 2 ≤ q →
      H (i + 1) q v ≤ H i q v + H i (q - 1) (v - d i)) :
    (∀ i v, before i v → H i 1 v = 0) ∧
      (∀ i q v, 2 ≤ q → v ≤ E → H i q v = 0) := by
  have first : ∀ i v, before i v → H i 1 v = 0 := by
    intro i
    induction i with
    | zero => exact fun v _ => hbase 1 v (by decide)
    | succ i ih =>
      intro v hv
      exact Nat.eq_zero_of_le_zero ((hfirst i v hv).trans_eq (ih v (hbefore i v hv)))
  refine ⟨first, ?_⟩
  intro i
  induction i with
  | zero => exact fun q v hq _ => hbase q v (by omega)
  | succ i ih =>
    intro q v hq hv
    have hprev := ih q v hq hv
    have hshifted : H i (q - 1) (v - d i) = 0 := by
      by_cases hq' : q = 2
      · subst q
        exact first i (v - d i) (hshift i v hv)
      · exact ih (q - 1) (v - d i) (by omega) (by have := hd i; omega)
    simpa [hprev, hshifted] using hhigher i q v hq

/-- The hyperplane long exact sequence transports restricted vanishing to
higher homology over the original ring. -/
theorem higher_homology_vanishing
    (H Hplane : ℕ → ℤ → ℕ) (E : ℕ)
    (hnegative : ∀ q v, v < 0 → H q v = 0)
    (hplane : ∀ q (v : ℤ), 2 ≤ q → v ≤ E → Hplane q v = 0)
    (hstep : ∀ q v, 2 ≤ q → H q v ≤ H q (v - 1) + Hplane q v) :
    ∀ q (v : ℤ), 2 ≤ q → v ≤ E → H q v = 0 := by
  intro q v hq hv
  by_cases hn : v < 0
  · exact hnegative q v hn
  · have e : (v.toNat : ℤ) = v := Int.toNat_of_nonneg (by omega)
    rw [← e] at hv ⊢
    clear e hn
    generalize v.toNat = j at hv ⊢
    induction j with
    | zero =>
      have hs := hstep q 0 hq
      rw [hnegative q (0 - 1) (by decide), hplane q 0 hq hv, Nat.zero_add] at hs
      exact Nat.eq_zero_of_le_zero hs
    | succ j ih =>
      have hs := hstep q (j + 1 : ℤ) hq
      have hprev : H q (j : ℤ) = 0 := ih (by omega)
      have hcur : Hplane q (j + 1 : ℤ) = 0 := hplane q _ hq (by exact_mod_cast hv)
      simpa [hprev, hcur] using hs

/-- Restricted second homology vanishes in the range where the first
homology cannot decrease under multiplication by the hyperplane. -/
theorem first_homology_monotone
    (H Hplane : ℕ → ℤ → ℕ) (E : ℕ)
    (hplane : ∀ v : ℤ, v ≤ E → Hplane 2 v = 0)
    (hstep : ∀ v : ℤ, H 1 (v - 1) ≤ H 1 v + Hplane 2 v) :
    ∀ u v : ℕ, u ≤ v → v ≤ E → H 1 u ≤ H 1 v := by
  intro u v huv hv
  induction v, huv using Nat.le_induction with
  | base => exact le_rfl
  | succ v hle ih =>
    have hd := hstep (v + 1)
    have hz := hplane (v + 1) (by exact_mod_cast hv)
    rw [hz, Nat.add_zero, add_sub_cancel_right] at hd
    exact (ih (by omega)).trans (by exact_mod_cast hd)

end Prefix

section Euler

/-- Monomial count in a homogeneous component, with negative components
interpreted as zero. -/
@[expose] def gradedDimension (n : ℕ) (v : ℤ) : ℕ :=
  if 0 ≤ v then (n - 1 + v.toNat).choose (n - 1) else 0

theorem finrank_multipliers_eq_gradedDimension (K : Type*) [Field K]
    {n : ℕ} (hn : 0 < n) (e v : ℕ) :
    finrank K (Multipliers K n e v) = gradedDimension n ((v : ℤ) - e) := by
  rw [finrank_multipliers, gradedDimension]
  by_cases h : e ≤ v
  · have hi : 0 ≤ (v : ℤ) - e := by omega
    rw [ite_eq_left h, ite_eq_left hi, Int.toNat_sub]
    rw [Nat.choose_symm_of_eq_add (a := v - e) (b := n - 1) (by omega)]
    congr 1
    omega
  · rw [ite_eq_right h, ite_eq_right (by omega)]

/-- Dimension of the Koszul term in homological degree `q` and
internal degree `v`, summed over the generator subsets of size `q`. -/
@[expose] def koszulStrandDimension (n : ℕ) {r : ℕ} (d : Fin r → ℕ)
    (q : ℕ) (v : ℤ) : ℕ :=
  ∑ s ∈ (Finset.univ : Finset (Fin r)).powersetCard q,
    gradedDimension n (v - (∑ i ∈ s, d i : ℕ))

/-- The homogeneous Koszul term as a tuple of polynomial cofactors. -/
abbrev KoszulStrand (K : Type*) [Field K] (n : ℕ) {r : ℕ}
    (d : Fin r → ℕ) (q v : ℕ) :=
  (s : (Finset.univ : Finset (Fin r)).powersetCard q) →
    Multipliers K n (∑ i ∈ s.val, d i) v

section KoszulDifferential

noncomputable section

open MvPolynomial

abbrev KoszulIndex (r q : ℕ) := ↥((Finset.univ : Finset (Fin r)).powersetCard q)

private def koszulInsert {r q : ℕ} (s : KoszulIndex r q) (i : Fin r)
    (hi : i ∉ s.val) : KoszulIndex r (q + 1) :=
  ⟨insert i s.val, Finset.mem_powersetCard.mpr
    ⟨Finset.subset_univ _, by
      rw [Finset.card_insert_of_notMem hi, (Finset.mem_powersetCard.mp s.property).2]⟩⟩

@[expose] def koszulSign (K : Type*) [Field K] {r : ℕ}
    (s : Finset (Fin r)) (i : Fin r) : K :=
  (-1 : K) ^ (s.filter (· < i)).card

variable {K : Type*} [Field K] {n r : ℕ} {d : Fin r → ℕ}

/-- The actual signed Koszul differential in internal degree `v`.
It multiplies the cofactor indexed by each enlarged subset by the generator
at the inserted index, with the sign of that insertion. -/
def koszulDifferential (f : (i : Fin r) → Forms K n (d i)) (q v : ℕ) :
    KoszulStrand K n d (q + 1) v →ₗ[K] KoszulStrand K n d q v :=
  LinearMap.pi fun s =>
    ∑ i, if hi : i ∉ s.val then
      koszulSign K s.val i •
        (multiplyShifted (∑ j ∈ (koszulInsert s i hi).val, d j) (∑ j ∈ s.val, d j) v (f i)
          (by simp [koszulInsert, Finset.sum_insert hi, add_comm])).comp
          (LinearMap.proj (koszulInsert s i hi))
      else 0

@[expose] def strandValue {q v : ℕ} (a : KoszulStrand K n d q v)
    (s : Finset (Fin r)) : Poly K n :=
  if hs : s ∈ (Finset.univ : Finset (Fin r)).powersetCard q then (a ⟨s, hs⟩).val else 0

theorem strandValue_eq {q v : ℕ} (a : KoszulStrand K n d q v)
    (s : KoszulIndex r q) : strandValue a s.val = (a s).val := by
  simp [strandValue, s.property]

theorem strandValue_differential
    (f : (i : Fin r) → Forms K n (d i)) (q v : ℕ)
    (a : KoszulStrand K n d (q + 1) v) (s : Finset (Fin r)) :
    strandValue (koszulDifferential f q v a) s =
      ∑ i : Fin r, if i ∉ s then
        C (koszulSign K s i) * (f i).val * strandValue a (insert i s) else 0 := by
  by_cases hs : s ∈ (Finset.univ : Finset (Fin r)).powersetCard q
  · rw [strandValue, dite_eq_left hs]
    simp only [koszulDifferential, LinearMap.pi_apply, LinearMap.sum_apply, Submodule.coe_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : i ∉ s
    · rw [dite_eq_left hi, ite_eq_left hi]
      have hins : insert i s ∈ (Finset.univ : Finset (Fin r)).powersetCard (q + 1) :=
        (koszulInsert ⟨s, hs⟩ i hi).property
      rw [strandValue, dite_eq_left hins]
      simp [koszulInsert, multiplyShifted, smul_eq_C_mul, mul_assoc]
      exact Or.inl rfl
    · simp [hi]
  · rw [strandValue, dite_eq_right hs]
    symm
    refine Finset.sum_eq_zero fun i _ => ?_
    by_cases hi : i ∉ s
    · have hs' : s.card ≠ q := by simpa [Finset.mem_powersetCard] using hs
      have hins : insert i s ∉ (Finset.univ : Finset (Fin r)).powersetCard (q + 1) := by
        simp only [Finset.mem_powersetCard, Finset.subset_univ, true_and,
          Finset.card_insert_of_notMem hi, Nat.add_right_cancel_iff]
        exact hs'
      simp [strandValue, hi, hins]
    · simp [hi]

private theorem koszulSign_insert_antisymmetric (s : Finset (Fin r)) (i j : Fin r)
    (hi : i ∉ s) (hj : j ∉ s) (hij : i ≠ j) :
    koszulSign K s i * koszulSign K (insert i s) j =
      -(koszulSign K s j * koszulSign K (insert j s) i) := by
  have hinsertion (a b : Fin r) (ha : a ∉ s) :
      koszulSign K (insert a s) b = if a < b then -koszulSign K s b else koszulSign K s b := by
    unfold koszulSign
    rw [Finset.filter_insert]
    by_cases hab : a < b
    · have hfil : a ∉ s.filter (· < b) := fun hm => ha (Finset.mem_filter.mp hm).1
      rw [ite_eq_left hab, Finset.card_insert_of_notMem hfil, pow_succ, mul_neg_one,
        ite_eq_left hab]
    · rw [ite_eq_right hab, ite_eq_right hab]
  rw [hinsertion i j hi, hinsertion j i hj]
  rcases lt_or_gt_of_ne hij with h | h
  · rw [ite_eq_left h, ite_eq_right (not_lt_of_ge h.le)]
    ring
  · rw [ite_eq_right (not_lt_of_ge h.le), ite_eq_left h]
    ring

/-- The successive signed Koszul differentials compose to zero. -/
theorem koszulDifferential_comp_zero [CharZero K]
    (f : (i : Fin r) → Forms K n (d i)) (q v : ℕ) :
    (koszulDifferential f q v).comp (koszulDifferential f (q + 1) v) = 0 := by
  apply LinearMap.ext
  intro a
  funext s
  apply Subtype.ext
  change (koszulDifferential f q v (koszulDifferential f (q + 1) v a) s).val = 0
  rw [← strandValue_eq _ s, strandValue_differential]
  let g (i j : Fin r) : Poly K n :=
    if i ∉ s.val then
      if j ∉ insert i s.val then
        C (koszulSign K s.val i) * (f i).val *
          (C (koszulSign K (insert i s.val) j) * (f j).val *
            strandValue a (insert j (insert i s.val))) else 0
    else 0
  have hg (i j : Fin r) : g i j = -g j i := by
    by_cases hi : i ∉ s.val
    · by_cases hj : j ∉ s.val
      · by_cases hij : i = j
        · subst j
          simp [g]
        · have hij₁ : j ∉ insert i s.val := by simp [Ne.symm hij, hj]
          have hij₂ : i ∉ insert j s.val := by simp [hij, hi]
          have hsg := congrArg (C (σ := Fin n)) (koszulSign_insert_antisymmetric (K := K)
            s.val i j hi hj hij)
          simp only [map_mul, map_neg] at hsg
          simp only [g, ite_eq_left hi, ite_eq_left hj, ite_eq_left hij₁, ite_eq_left hij₂]
          rw [Finset.insert_comm j i s.val]
          linear_combination ((f i).val * (f j).val *
            strandValue a (insert i (insert j s.val))) * hsg
      · have hj' : j ∈ s.val := by simpa using hj
        simp [g, hi, hj']
    · have hi' : i ∈ s.val := by simpa using hi
      simp [g, hi']
  have hg_sum : (∑ i, ∑ j, g i j) = 0 := by
    have hneg : (∑ i, ∑ j, g i j) = -(∑ i, ∑ j, g i j) := by
      calc
        _ = ∑ j, ∑ i, g i j := Finset.sum_comm
        _ = _ := by
          simp only [← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl (fun i _ => hg i j)
    have htwo : (2 : Poly K n) * (∑ i, ∑ j, g i j) = 0 := by
      rw [two_mul]
      exact add_eq_zero_iff_eq_neg.mpr hneg
    exact (mul_eq_zero.mp htwo).resolve_left (by exact two_ne_zero)
  convert hg_sum using 1
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : i ∉ s.val
  · rw [ite_eq_left hi, strandValue_differential, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : j ∉ insert i s.val
    · simp only [g, ite_eq_left hi, ite_eq_left hj]
    · simp only [g, ite_eq_left hi, ite_eq_right hj, mul_zero]
  · simp [g, hi]

/-- The weighted Koszul strand as a chain complex of coefficient modules. -/
@[expose] def koszulComplex [CharZero K]
    (f : (i : Fin r) → Forms K n (d i)) (v : ℕ) :
    ChainComplex (ModuleCat K) ℕ :=
  ChainComplex.of (fun q => ModuleCat.of K (KoszulStrand K n d q v))
    (fun q => ModuleCat.ofHom (koszulDifferential f q v))
    (fun q => ModuleCat.hom_ext (koszulDifferential_comp_zero f q v))

theorem koszulComplex_d [CharZero K]
    (f : (i : Fin r) → Forms K n (d i)) (v q : ℕ) :
    (koszulComplex f v).d (q + 1) q = ModuleCat.ofHom (koszulDifferential f q v) := by
  unfold koszulComplex
  exact ChainComplex.of_d (V := ModuleCat K)
    (fun j => ModuleCat.of K (KoszulStrand K n d j v))
    (fun j => ModuleCat.ofHom (koszulDifferential f j v)) q

private def emptyKoszulIndex (r : ℕ) : KoszulIndex r 0 :=
  ⟨∅, by simp [Finset.powersetCard_zero]⟩

@[instance_reducible] private def emptyKoszulUnique (r : ℕ) : Unique (KoszulIndex r 0) where
  default := emptyKoszulIndex r
  uniq s := Subtype.ext (Finset.card_eq_zero.mp (Finset.mem_powersetCard.mp s.property).2)

private def singletonKoszulIndex {r : ℕ} (i : Fin r) : KoszulIndex r 1 :=
  ⟨{i}, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, Finset.card_singleton i⟩⟩

private def singletonKoszulEquiv (r : ℕ) : Fin r ≃ KoszulIndex r 1 :=
  Equiv.ofBijective singletonKoszulIndex
    ⟨fun _ _ h => Finset.singleton_injective (congrArg Subtype.val h), fun s => by
      obtain ⟨i, hi⟩ := Finset.card_eq_one.mp (Finset.mem_powersetCard.mp s.property).2
      exact ⟨i, Subtype.ext hi.symm⟩⟩

/-- The zeroth Koszul term is the unshifted homogeneous piece. -/
def koszulStrandZeroEquiv (d : Fin r → ℕ) (v : ℕ) :
    KoszulStrand K n d 0 v ≃ₗ[K] Forms K n v := by
  letI : Unique (KoszulIndex r 0) := emptyKoszulUnique r
  exact (LinearEquiv.piUnique K (fun s : KoszulIndex r 0 =>
    ↥(Multipliers K n (∑ i ∈ s.val, d i) v))).trans
      (LinearEquiv.ofEq _ _ (by
        change Multipliers K n (∑ i ∈ (∅ : Finset (Fin r)), d i) v = Forms K n v
        simp [Multipliers]))

/-- The first Koszul term consists of the degreewise generator cofactors. -/
def koszulStrandOneEquiv (d : Fin r → ℕ) (v : ℕ) :
    KoszulStrand K n d 1 v ≃ₗ[K] ((i : Fin r) → Multipliers K n (d i) v) :=
  (LinearEquiv.piCongrLeft' K (fun s : KoszulIndex r 1 =>
    ↥(Multipliers K n (∑ i ∈ s.val, d i) v)) (singletonKoszulEquiv r).symm).trans
      (LinearEquiv.piCongrRight fun i => LinearEquiv.ofEq _ _ (by
        change Multipliers K n (∑ j ∈ ({i} : Finset (Fin r)), d j) v = _
        simp))

theorem koszulStrandOneEquiv_apply_val {v : ℕ} (a : KoszulStrand K n d 1 v) (i : Fin r) :
    (koszulStrandOneEquiv d v a i).val = strandValue a {i} := by
  change (a (singletonKoszulIndex i)).val = strandValue a (singletonKoszulIndex i).val
  exact (strandValue_eq a (singletonKoszulIndex i)).symm

/-- With the standard identifications of the first two terms, the first
Koszul differential is multiplication by the given forms. -/
theorem koszulDifferential_zero_eq_multiplication
    (f : (i : Fin r) → Forms K n (d i)) (v : ℕ) (a : KoszulStrand K n d 1 v) :
    koszulStrandZeroEquiv d v (koszulDifferential f 0 v a) =
      multiplication f v (koszulStrandOneEquiv d v a) := by
  apply Subtype.ext
  rw [multiplication_val]
  change (koszulDifferential f 0 v a (emptyKoszulIndex r)).val =
    ∑ i, (f i).val * (a (singletonKoszulIndex i)).val
  rw [← strandValue_eq _ (emptyKoszulIndex r), strandValue_differential]
  simp only [emptyKoszulIndex, Finset.notMem_empty, Finset.filter_empty, koszulSign,
    Finset.card_empty, pow_zero, map_one, one_mul]
  exact Finset.sum_congr rfl fun i _ => by
    change (f i).val * strandValue a (singletonKoszulIndex i).val = _
    rw [strandValue_eq]

end

end KoszulDifferential

section CoordinateRestriction

noncomputable section

open MvPolynomial

variable {K : Type*} [Field K] {n : ℕ}

/-- The restriction map on a shifted homogeneous polynomial component. -/
def restrictMultiplier (e v : ℕ) :
    Multipliers K (n + 1) e v →ₗ[K] Multipliers K n e v where
  toFun p := ⟨coordinateSection n p.val, by
    by_cases hev : e ≤ v
    · have hp : p.val.IsHomogeneous (v - e) := by
        simpa [Multipliers, hev] using p.property
      simpa [Multipliers, hev] using coordinateSection_isHomogeneous n hp
    · have hp : p.val = 0 := by simpa [Multipliers, hev] using p.property
      simp [hp, Multipliers, hev]⟩
  map_add' a b := Subtype.ext (map_add (coordinateSection n) a.val b.val)
  map_smul' c a := Subtype.ext (map_smul (coordinateSection n).toLinearMap c a.val)

theorem restrictMultiplier_surjective (e v : ℕ) :
    Function.Surjective (restrictMultiplier (K := K) (n := n) e v) := by
  intro p
  refine ⟨⟨rename Fin.succ p.val, ?_⟩, Subtype.ext (coordinateSection_rename n p.val)⟩
  by_cases hev : e ≤ v
  · have hp : p.val.IsHomogeneous (v - e) := by simpa [Multipliers, hev] using p.property
    simpa [Multipliers, hev] using (hp.rename_isHomogeneous (f := Fin.succ))
  · have hp : p.val = 0 := by simpa [Multipliers, hev] using p.property
    simp [hp, Multipliers, hev]

/-- Multiplication by (X_0) on the shifted homogeneous components. -/
def coordinateMultiply (e v : ℕ) :
    Multipliers K (n + 1) e v →ₗ[K] Multipliers K (n + 1) e (v + 1) where
  toFun p := ⟨X 0 * p.val, by
    by_cases hev : e ≤ v
    · have hp : p.val.IsHomogeneous (v - e) := by simpa [Multipliers, hev] using p.property
      have hevv : e ≤ v + 1 := by omega
      have hdeg : 1 + (v - e) = v + 1 - e := by omega
      simpa only [Multipliers, ite_eq_left hevv, mem_homogeneousSubmodule, hdeg] using
        (isHomogeneous_X K (0 : Fin (n + 1))).mul hp
    · have hp : p.val = 0 := by simpa [Multipliers, hev] using p.property
      simp [hp]⟩
  map_add' a b := Subtype.ext (mul_add _ _ _)
  map_smul' c a := Subtype.ext (mul_smul_comm _ _ _)

theorem coordinateMultiply_injective (e v : ℕ) :
    Function.Injective (coordinateMultiply (K := K) (n := n) e v) := by
  intro a b hab
  exact Subtype.ext (mul_left_cancel₀ (X_ne_zero _) (congrArg Subtype.val hab))

private theorem projectMultiplier_X_mul (e v : ℕ) (p : Poly K (n + 1)) :
    projectMultiplier e (v + 1) (X 0 * p) = coordinateMultiply e v (projectMultiplier e v p) := by
  apply Subtype.ext
  change (if e ≤ v + 1 then homogeneousComponent (v + 1 - e) (X 0 * p) else 0) =
    X 0 * (if e ≤ v then homogeneousComponent (v - e) p else 0)
  by_cases h : e ≤ v + 1
  · rw [ite_eq_left h, show (X 0 : Poly K (n + 1)) =
      (⟨X 0, isHomogeneous_X K 0⟩ : Forms K (n + 1) 1).val from rfl,
      homogeneousComponent_mul_project]
    change X 0 * (if 1 ≤ v + 1 - e then homogeneousComponent (v + 1 - e - 1) p else 0) = _
    have hle : (1 ≤ v + 1 - e) ↔ e ≤ v := by omega
    have heq : v + 1 - e - 1 = v - e := by omega
    by_cases hv : e ≤ v
    · rw [ite_eq_left (hle.mpr hv), ite_eq_left hv, heq]
    · rw [ite_eq_right (mt hle.mp hv), ite_eq_right hv]
  · simp [h, show ¬ e ≤ v by omega]

theorem coordinateMultiply_restrictMultiplier_exact (e v : ℕ) :
    Function.Exact (coordinateMultiply (K := K) (n := n) e v) (restrictMultiplier e (v + 1)) := by
  intro p
  constructor
  · intro hp
    obtain ⟨q, hq⟩ := (coordinateSection_eq_zero_iff n).mp (congrArg Subtype.val hp)
    refine ⟨projectMultiplier e v q, ?_⟩
    rw [← projectMultiplier_X_mul, ← hq]
    apply Subtype.ext
    change (if e ≤ v + 1 then homogeneousComponent (v + 1 - e) p.val else 0) = p.val
    by_cases he : e ≤ v + 1
    · have hhom : p.val.IsHomogeneous (v + 1 - e) := by simpa [Multipliers, he] using p.property
      rw [ite_eq_left he, homogeneousComponent_eq_self hhom]
    · simpa [Multipliers, he, eq_comm] using p.property
  · rintro ⟨q, rfl⟩
    apply Subtype.ext
    change coordinateSection n (X 0 * q.val) = 0
    simp

end

end CoordinateRestriction

section HyperplaneComplex

noncomputable section

open MvPolynomial CategoryTheory HomologicalComplex

variable {K : Type*} [Field K] {n r : ℕ} {d : Fin r → ℕ}

private def coordinateMultiplyStrand (d : Fin r → ℕ) (q v : ℕ) :
    KoszulStrand K (n + 1) d q v →ₗ[K] KoszulStrand K (n + 1) d q (v + 1) :=
  LinearMap.pi fun s => (coordinateMultiply (∑ i ∈ s.val, d i) v).comp (LinearMap.proj s)

private def restrictStrand (d : Fin r → ℕ) (q v : ℕ) :
    KoszulStrand K (n + 1) d q v →ₗ[K] KoszulStrand K n d q v :=
  LinearMap.pi fun s => (restrictMultiplier (∑ i ∈ s.val, d i) v).comp (LinearMap.proj s)

private theorem coordinateMultiplyStrand_val {q v : ℕ} (a : KoszulStrand K (n + 1) d q v)
    (s : Finset (Fin r)) :
    strandValue (coordinateMultiplyStrand d q v a) s = X 0 * strandValue a s := by
  by_cases hs : s ∈ (Finset.univ : Finset (Fin r)).powersetCard q
  · simp only [strandValue, dite_eq_left hs]
    rfl
  · simp only [strandValue, dite_eq_right hs, mul_zero]

private theorem restrictStrand_val {q v : ℕ} (a : KoszulStrand K (n + 1) d q v)
    (s : Finset (Fin r)) :
    strandValue (restrictStrand (n := n) d q v a) s = coordinateSection n (strandValue a s) := by
  by_cases hs : s ∈ (Finset.univ : Finset (Fin r)).powersetCard q
  · simp only [strandValue, dite_eq_left hs]
    rfl
  · simp only [strandValue, dite_eq_right hs, map_zero]

private theorem coordinateMultiplyStrand_injective (q v : ℕ) :
    Function.Injective (coordinateMultiplyStrand (K := K) (n := n) d q v) := by
  intro a a' h
  funext s
  exact coordinateMultiply_injective _ _ (congrFun h s)

private theorem restrictStrand_surjective (q v : ℕ) :
    Function.Surjective (restrictStrand (K := K) (n := n) d q v) := by
  intro b
  choose a ha using fun (s : KoszulIndex r q) => restrictMultiplier_surjective (∑ i ∈ s.val, d i) v (b s)
  exact ⟨a, funext ha⟩

private theorem coordinateMultiplyStrand_restrictStrand_exact (q v : ℕ) :
    Function.Exact (coordinateMultiplyStrand (K := K) (n := n) d q v)
      (restrictStrand d q (v + 1)) := by
  intro a
  constructor
  · intro h
    choose b hb using fun (s : KoszulIndex r q) =>
      (coordinateMultiply_restrictMultiplier_exact (∑ i ∈ s.val, d i) v (a s)).mp (congrFun h s)
    exact ⟨b, funext hb⟩
  · rintro ⟨b, rfl⟩
    funext s
    exact (coordinateMultiply_restrictMultiplier_exact (∑ i ∈ s.val, d i) v _).mpr ⟨b s, rfl⟩

/-- Multiplication by the removed coordinate is a chain map on the Koszul strand. -/
def koszulCoordinateMultiply [CharZero K]
    (f : (i : Fin r) → Forms K (n + 1) (d i)) (v : ℕ) :
    koszulComplex f v ⟶ koszulComplex f (v + 1) :=
  ChainComplex.ofHom (fun q => ModuleCat.ofHom (coordinateMultiplyStrand d q v)) (fun q => by
    rw [koszulComplex_d, koszulComplex_d]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    change KoszulStrand K (n + 1) d (q + 1) v at a
    funext s
    apply Subtype.ext
    change (koszulDifferential f q (v + 1) (coordinateMultiplyStrand d (q + 1) v a) s).val =
      (coordinateMultiplyStrand d q v (koszulDifferential f q v a) s).val
    rw [← strandValue_eq _ s, ← strandValue_eq _ s, coordinateMultiplyStrand_val,
      strandValue_differential, strandValue_differential, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : i ∉ s.val
    · rw [ite_eq_left hi, ite_eq_left hi, coordinateMultiplyStrand_val]
      ring
    · simp only [ite_eq_right hi, mul_zero])

/-- The generators restricted as homogeneous forms in one fewer variable. -/
@[expose] def restrictedForms (f : (i : Fin r) → Forms K (n + 1) (d i)) (i : Fin r) : Forms K n (d i) :=
  coordinateSectionForms n (d i) (f i)

/-- Hyperplane restriction is a chain map on each Koszul strand. -/
def koszulRestrict [CharZero K]
    (f : (i : Fin r) → Forms K (n + 1) (d i)) (v : ℕ) :
    koszulComplex f v ⟶ koszulComplex (restrictedForms f) v :=
  ChainComplex.ofHom (fun q => ModuleCat.ofHom (restrictStrand d q v)) (fun q => by
    rw [koszulComplex_d, koszulComplex_d]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    change KoszulStrand K (n + 1) d (q + 1) v at a
    funext s
    apply Subtype.ext
    change (koszulDifferential (restrictedForms f) q v (restrictStrand d (q + 1) v a) s).val =
      (restrictStrand d q v (koszulDifferential f q v a) s).val
    rw [← strandValue_eq _ s, ← strandValue_eq _ s, restrictStrand_val,
      strandValue_differential, strandValue_differential, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : i ∉ s.val
    · rw [ite_eq_left hi, ite_eq_left hi, restrictStrand_val, map_mul, map_mul]
      simp only [restrictedForms, coordinateSectionForms_val, algHom_C, MvPolynomial.algebraMap_eq]
    · simp only [ite_eq_right hi, map_zero])

/-- The degree-`v+1` Koszul strand sits in the coordinate-section short exact
sequence with the degree-`v` original strand and degree-`v+1` restriction. -/
def koszulHyperplaneSequence [CharZero K]
    (f : (i : Fin r) → Forms K (n + 1) (d i)) (v : ℕ) :
    ShortComplex (ChainComplex (ModuleCat K) ℕ) :=
  ShortComplex.mk (koszulCoordinateMultiply f v) (koszulRestrict f (v + 1)) (by
    ext q a
    exact (coordinateMultiplyStrand_restrictStrand_exact (K := K) (n := n)
      (d := d) q v _).mpr ⟨a, rfl⟩)

theorem koszulHyperplaneSequence_shortExact [CharZero K]
    (f : (i : Fin r) → Forms K (n + 1) (d i)) (v : ℕ) :
    (koszulHyperplaneSequence f v).ShortExact := by
  apply HomologicalComplex.shortExact_of_degreewise_shortExact
  intro q
  apply ModuleCat.shortComplex_shortExact
  · exact coordinateMultiplyStrand_restrictStrand_exact (K := K) (n := n) (d := d) q v
  · exact coordinateMultiplyStrand_injective (K := K) (n := n) (d := d) q v
  · exact restrictStrand_surjective (K := K) (n := n) (d := d) q (v + 1)

end

end HyperplaneComplex

section KoszulHomology

noncomputable section

open CategoryTheory HomologicalComplex

variable {K : Type*} [Field K] {n r : ℕ} {d : Fin r → ℕ}

private theorem moduleCatToCycles_range_eq (S : ShortComplex (ModuleCat K)) :
    S.moduleCatToCycles.range = S.f.hom.range.comap S.g.hom.ker.subtype := by
  ext x
  change (∃ y, S.moduleCatToCycles y = x) ↔ ∃ y, S.f.hom y = x.val
  constructor
  · rintro ⟨y, hy⟩
    exact ⟨y, congrArg Subtype.val hy⟩
  · rintro ⟨y, hy⟩
    exact ⟨y, Subtype.ext hy⟩

private theorem moduleCat_homology_finrank_identity (S : ShortComplex (ModuleCat K))
    [FiniteDimensional K S.X₂] :
    finrank K S.homology + finrank K S.f.hom.range + finrank K S.g.hom.range =
      finrank K S.X₂ := by
  have hdim := S.moduleCatHomologyIso.toLinearEquiv.finrank_eq
  change finrank K S.homology = finrank K (S.g.hom.ker ⧸ S.moduleCatToCycles.range) at hdim
  have hquot := congrArg (fun W : Submodule K S.g.hom.ker => finrank K (S.g.hom.ker ⧸ W))
    (moduleCatToCycles_range_eq S)
  have hcomplex : S.g.hom.comp S.f.hom = 0 := ModuleCat.hom_ext_iff.mp S.zero
  have h := finrank_homology_add_boundary_ranks _ _ hcomplex
  change finrank K (S.g.hom.ker ⧸ S.f.hom.range.comap S.g.hom.ker.subtype) + _ + _ = _ at h
  rw [hdim, hquot]
  exact h

instance koszulComplex_term_finite [CharZero K]
    (f : (i : Fin r) → Forms K n (d i)) (v q : ℕ) :
    FiniteDimensional K ((koszulComplex f v).X q) := by
  change Module.Finite K (KoszulStrand K n d q v)
  infer_instance

instance koszulComplex_homology_finite [CharZero K]
    (f : (i : Fin r) → Forms K n (d i)) (v q : ℕ) :
    FiniteDimensional K ((koszulComplex f v).homology q) := by
  let S := (koszulComplex f v).sc q
  change Module.Finite K S.homology
  have inst : Module.Finite K S.X₂ := koszulComplex_term_finite f v q
  let e : S.homology ≃ₗ[K] S.g.hom.ker ⧸ S.moduleCatToCycles.range :=
    S.moduleCatHomologyIso.toLinearEquiv
  exact Module.Finite.of_surjective e.symm.toLinearMap e.symm.surjective

/-- The rank of the outgoing differential of the actual Koszul term. -/
def koszulBoundaryRank [CharZero K]
    (f : (i : Fin r) → Forms K n (d i)) (v q : ℕ) : ℕ :=
  finrank K ((koszulComplex f v).dFrom q).hom.range

theorem koszulComplex_homology_rank_identity [CharZero K]
    (f : (i : Fin r) → Forms K n (d i)) (v q : ℕ) :
    finrank K (KoszulStrand K n d q v) =
      finrank K ((koszulComplex f v).homology q) +
        koszulBoundaryRank f v q + koszulBoundaryRank f v (q + 1) := by
  let C := koszulComplex f v
  let S := C.sc q
  have inst : FiniteDimensional K S.X₂ := koszulComplex_term_finite f v q
  have hs := moduleCat_homology_finrank_identity S
  change finrank K (C.homology q) + finrank K (C.dTo q).hom.range +
    koszulBoundaryRank f v q = finrank K (KoszulStrand K n d q v) at hs
  have hdim : finrank K (C.dTo q).hom.range = koszulBoundaryRank f v (q + 1) := by
    change finrank K (C.d ((ComplexShape.down ℕ).prev q) q).hom.range =
      finrank K (C.d (q + 1) ((ComplexShape.down ℕ).next (q + 1))).hom.range
    rw [ChainComplex.prev ℕ q, ChainComplex.next_nat_succ q]
  rw [hdim] at hs
  exact hs.symm.trans (by ac_rfl)

theorem koszulBoundaryRank_zero [CharZero K]
    (f : (i : Fin r) → Forms K n (d i)) (v : ℕ) :
    koszulBoundaryRank f v 0 = 0 := by
  unfold koszulBoundaryRank
  rw [(koszulComplex f v).dFrom_eq_zero (by simp [ChainComplex.next_nat_zero])]
  simp

theorem koszulBoundaryRank_succ [CharZero K]
    (f : (i : Fin r) → Forms K n (d i)) (v q : ℕ) :
    koszulBoundaryRank f v (q + 1) = finrank K (koszulDifferential f q v).range := by
  change finrank K ((koszulComplex f v).d (q + 1) ((ComplexShape.down ℕ).next (q + 1))).hom.range = _
  rw [ChainComplex.next_nat_succ, koszulComplex_d]
  rfl

theorem koszulHomology_finrank_zero_iff_exact [CharZero K]
    (f : (i : Fin r) → Forms K n (d i)) (v q : ℕ) :
    finrank K ((koszulComplex f v).homology (q + 1)) = 0 ↔
      Function.Exact (koszulDifferential f (q + 1) v) (koszulDifferential f q v) := by
  have hle := LinearMap.range_le_ker_iff.mpr (koszulDifferential_comp_zero f q v)
  have h := koszulComplex_homology_rank_identity f v (q + 1)
  rw [koszulBoundaryRank_succ, koszulBoundaryRank_succ,
    ← (koszulDifferential f q v).finrank_range_add_finrank_ker] at h
  rw [LinearMap.exact_iff]
  constructor
  · intro hz
    exact (Submodule.eq_of_le_of_finrank_le hle (by omega)).symm
  · intro he
    rw [he] at h
    omega

theorem koszulStrand_finrank_zero_above [CharZero K] (d : Fin r → ℕ) (v q : ℕ)
    (hq : r < q) : finrank K (KoszulStrand K n d q v) = 0 := by
  classical
  have he : (Finset.univ : Finset (Fin r)).powersetCard q = ∅ := by
    rw [Finset.powersetCard_eq_empty, Finset.card_univ, Fintype.card_fin]
    exact hq
  let _ : IsEmpty (KoszulIndex r q) := ⟨fun s => by simpa [he] using s.property⟩
  rw [Module.finrank_pi_fintype]
  simp

theorem koszulBoundaryRank_zero_above [CharZero K]
    (f : (i : Fin r) → Forms K n (d i)) (v q : ℕ) (hq : r < q) :
    koszulBoundaryRank f v q = 0 := by
  have hz := koszulStrand_finrank_zero_above (K := K) (n := n) d v q hq
  have h := koszulComplex_homology_rank_identity f v q
  omega

theorem koszulHomology_degree_zero_eq_hilbert [CharZero K]
    (f : (i : Fin r) → Forms K n (d i)) (v : ℕ) :
    finrank K ((koszulComplex f v).homology 0) =
      hilbertFunction K n (degreeIdeal K n d f) v := by
  let e₀ := koszulStrandZeroEquiv (K := K) (n := n) d v
  let e₁ := koszulStrandOneEquiv (K := K) (n := n) d v
  let a₁ := koszulDifferential f 0 v
  let m := multiplication f v
  have heq : e₀.toLinearMap.comp a₁ = m.comp e₁.toLinearMap := by
    apply LinearMap.ext
    exact koszulDifferential_zero_eq_multiplication f v
  have hmap : a₁.range.map e₀.toLinearMap = m.range := by
    rw [← LinearMap.range_comp, heq, LinearMap.range_comp,
      LinearMap.range_eq_top.mpr e₁.surjective, Submodule.map_top]
  have hmaprank := (Submodule.equivMapOfInjective e₀.toLinearMap
    e₀.injective a₁.range).finrank_eq
  rw [hmap] at hmaprank
  have hrank : koszulBoundaryRank f v 1 = finrank K m.range := by
    change finrank K ((koszulComplex f v).d 1 ((ComplexShape.down ℕ).next 1)).hom.range =
      finrank K m.range
    rw [show (ComplexShape.down ℕ).next 1 = 0 from ChainComplex.next_nat_succ 0,
      show 1 = 0 + 1 from rfl, koszulComplex_d]
    exact hmaprank
  have h := koszulComplex_homology_rank_identity f v 0
  rw [e₀.finrank_eq, koszulBoundaryRank_zero, hrank] at h
  have h₀ := hilbertFunction_add_rank f v
  rw [← finrank_forms (K := K)] at h₀
  change _ + finrank K m.range = _ at h₀
  omega

end

end KoszulHomology

section PrependGenerator

noncomputable section

open MvPolynomial

variable {K : Type*} [Field K] {n r : ℕ} {d : Fin r → ℕ} {e : ℕ}

/-- Put the new generator first, so its inclusion contributes the usual
minus sign in the quotient of the Koszul prefix complexes. -/
def prependForms (g : Forms K n e) (f : (i : Fin r) → Forms K n (d i)) :
    (i : Fin (r + 1)) → Forms K n ((Fin.cons e d : Fin (r + 1) → ℕ) i) :=
  Fin.cases (motive := fun i => Forms K n ((Fin.cons e d : Fin (r + 1) → ℕ) i)) g f

@[simp] theorem prependForms_zero (g : Forms K n e) (f : (i : Fin r) → Forms K n (d i)) :
    prependForms g f 0 = g := by
  unfold prependForms
  exact Fin.cases_zero

@[simp] theorem prependForms_succ (g : Forms K n e) (f : (i : Fin r) → Forms K n (d i)) (i : Fin r) :
    prependForms g f i.succ = f i := by
  unfold prependForms
  exact Fin.cases_succ i

private def liftSet (s : Finset (Fin r)) : Finset (Fin (r + 1)) := s.map (Fin.succEmb r)

@[simp] private theorem zero_notMem_liftSet (s : Finset (Fin r)) : (0 : Fin (r + 1)) ∉ liftSet s := by
  simp [liftSet, Finset.mem_map]

@[simp] private theorem succ_mem_liftSet (s : Finset (Fin r)) (i : Fin r) :
    i.succ ∈ liftSet s ↔ i ∈ s := Finset.mem_map' (Fin.succEmb r)

@[simp] private theorem liftSet_card (s : Finset (Fin r)) : (liftSet s).card = s.card :=
  Finset.card_map _

private theorem liftSet_insert (s : Finset (Fin r)) (i : Fin r) :
    liftSet (insert i s) = insert i.succ (liftSet s) := Finset.map_insert _ _ _

private def tailSet (s : Finset (Fin (r + 1))) : Finset (Fin r) :=
  s.preimage Fin.succ (Fin.succEmb r).injective.injOn

@[simp] private theorem mem_tailSet (s : Finset (Fin (r + 1))) (i : Fin r) :
    i ∈ tailSet s ↔ i.succ ∈ s := Finset.mem_preimage

private theorem liftSet_tailSet_of_notMem (s : Finset (Fin (r + 1))) (hs : 0 ∉ s) :
    liftSet (tailSet s) = s := by
  apply Finset.ext
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [hs]
  · simp

private theorem insert_zero_liftSet_tailSet_of_mem (s : Finset (Fin (r + 1))) (hs : 0 ∈ s) :
    insert 0 (liftSet (tailSet s)) = s := by
  apply Finset.ext
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [hs]
  · simp

private theorem prependDegree_sum_liftSet (s : Finset (Fin r)) :
    (∑ i ∈ liftSet s, Fin.cons e d i) = ∑ i ∈ s, d i := by
  simp [liftSet, Finset.sum_map, Fin.cons_succ]

private theorem prependDegree_sum_insert_zero (s : Finset (Fin r)) :
    (∑ i ∈ insert 0 (liftSet s), Fin.cons e d i) = e + ∑ i ∈ s, d i := by
  rw [Finset.sum_insert (zero_notMem_liftSet s), Fin.cons_zero, prependDegree_sum_liftSet]

private theorem multipliers_shift_eq (m e v : ℕ) (he : e ≤ v) :
    Multipliers K n (e + m) v = Multipliers K n m (v - e) := by
  by_cases hm : m ≤ v - e
  · have hs : e + m ≤ v := by omega
    have hdeg : v - (e + m) = v - e - m := by omega
    simp only [Multipliers, ite_eq_left hs, ite_eq_left hm, hdeg]
  · have hs : ¬ e + m ≤ v := by omega
    simp only [Multipliers, ite_eq_right hs, ite_eq_right hm]

@[simp] private theorem koszulSign_liftSet_zero (s : Finset (Fin r)) :
    koszulSign K (liftSet s) (0 : Fin (r + 1)) = 1 := by
  simp [koszulSign]

@[simp] private theorem koszulSign_liftSet_succ (s : Finset (Fin r)) (i : Fin r) :
    koszulSign K (liftSet s) i.succ = koszulSign K s i := by
  unfold koszulSign liftSet
  simp [Finset.filter_map, Function.comp_def]

@[simp] private theorem koszulSign_insert_zero_succ (s : Finset (Fin r)) (i : Fin r) :
    koszulSign K (insert 0 (liftSet s)) i.succ = -koszulSign K s i := by
  rw [← koszulSign_liftSet_succ (K := K) s i]
  unfold koszulSign
  have hnot : (0 : Fin (r + 1)) ∉ (liftSet s).filter (· < i.succ) :=
    fun hh => zero_notMem_liftSet s (Finset.mem_filter.mp hh).1
  rw [Finset.filter_insert, ite_eq_left (Fin.succ_pos i), Finset.card_insert_of_notMem hnot,
    pow_succ, mul_neg_one]

private theorem strandValue_prepend_differential_absent
    (g : Forms K n e) (f : (i : Fin r) → Forms K n (d i))
    (q v : ℕ) (a : KoszulStrand K n (Fin.cons e d) (q + 1) v) (s : Finset (Fin r)) :
    strandValue (koszulDifferential (prependForms g f) q v a) (liftSet s) =
      g.val * strandValue a (insert 0 (liftSet s)) +
        ∑ i : Fin r, if i ∉ s then
          C (koszulSign K s i) * (f i).val * strandValue a (liftSet (insert i s)) else 0 := by
  rw [strandValue_differential, Fin.sum_univ_succ]
  simp only [zero_notMem_liftSet, not_false_eq_true, ite_true, koszulSign_liftSet_zero, map_one, one_mul,
    prependForms_zero, succ_mem_liftSet, prependForms_succ, koszulSign_liftSet_succ, liftSet_insert]

private theorem strandValue_prepend_differential_present
    (g : Forms K n e) (f : (i : Fin r) → Forms K n (d i))
    (q v : ℕ) (a : KoszulStrand K n (Fin.cons e d) (q + 1) v) (s : Finset (Fin r)) :
    strandValue (koszulDifferential (prependForms g f) q v a) (insert 0 (liftSet s)) =
      -(∑ i : Fin r, if i ∉ s then C (koszulSign K s i) * (f i).val *
          strandValue a (insert 0 (liftSet (insert i s))) else 0) := by
  rw [strandValue_differential, Fin.sum_univ_succ]
  simp only [Finset.mem_insert_self, not_true_eq_false, ite_false, zero_add, Finset.mem_insert,
    Fin.succ_ne_zero, false_or, succ_mem_liftSet, prependForms_succ, koszulSign_insert_zero_succ,
    map_neg, neg_mul, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : i ∉ s
  · rw [ite_eq_left hi, ite_eq_left hi, liftSet_insert, Finset.insert_comm]
  · simp [hi]

@[simp] private theorem tailSet_liftSet (s : Finset (Fin r)) : tailSet (liftSet s) = s := by
  apply Finset.ext
  intro i
  simp

@[simp] private theorem tailSet_insert_zero_liftSet (s : Finset (Fin r)) :
    tailSet (insert 0 (liftSet s)) = s := by
  apply Finset.ext
  intro i
  simp

private theorem liftSet_mem_powersetCard_iff (s : Finset (Fin r)) (q : ℕ) :
    liftSet s ∈ (Finset.univ : Finset (Fin (r + 1))).powersetCard q ↔
      s ∈ (Finset.univ : Finset (Fin r)).powersetCard q := by
  simp [Finset.mem_powersetCard]

private theorem insert_zero_liftSet_mem_powersetCard_iff (s : Finset (Fin r)) (q : ℕ) :
    insert 0 (liftSet s) ∈ (Finset.univ : Finset (Fin (r + 1))).powersetCard (q + 1) ↔
      s ∈ (Finset.univ : Finset (Fin r)).powersetCard q := by
  simp [Finset.mem_powersetCard, Finset.card_insert_of_notMem (zero_notMem_liftSet s)]

private def absentPart {q v : ℕ} (a : KoszulStrand K n (Fin.cons e d) q v) :
    KoszulStrand K n d q v :=
  fun s => ⟨(a ⟨liftSet s.val, (liftSet_mem_powersetCard_iff s.val q).mpr s.property⟩).val, by
    have h := (a ⟨liftSet s.val, (liftSet_mem_powersetCard_iff s.val q).mpr s.property⟩).property
    set z : Poly K n := (a ⟨liftSet s.val, (liftSet_mem_powersetCard_iff s.val q).mpr s.property⟩).val
    change z ∈ Multipliers K n (∑ i ∈ liftSet s.val, (Fin.cons e d : Fin (r + 1) → ℕ) i) v at h
    rwa [prependDegree_sum_liftSet] at h⟩

private def presentPart {q v : ℕ} (he : e ≤ v)
    (a : KoszulStrand K n (Fin.cons e d) (q + 1) v) : KoszulStrand K n d q (v - e) :=
  fun s => ⟨(a ⟨insert 0 (liftSet s.val),
    (insert_zero_liftSet_mem_powersetCard_iff s.val q).mpr s.property⟩).val, by
    have h := (a ⟨insert 0 (liftSet s.val),
      (insert_zero_liftSet_mem_powersetCard_iff s.val q).mpr s.property⟩).property
    set z : Poly K n := (a ⟨insert 0 (liftSet s.val),
      (insert_zero_liftSet_mem_powersetCard_iff s.val q).mpr s.property⟩).val
    change z ∈ Multipliers K n (∑ i ∈ insert 0 (liftSet s.val), (Fin.cons e d : Fin (r + 1) → ℕ) i) v at h
    rwa [prependDegree_sum_insert_zero, multipliers_shift_eq _ _ _ he] at h⟩

private theorem absentPart_val {q v : ℕ} (a : KoszulStrand K n (Fin.cons e d) q v)
    (s : Finset (Fin r)) :
    strandValue (absentPart a) s = strandValue a (liftSet s) := by
  by_cases h : s ∈ (Finset.univ : Finset (Fin r)).powersetCard q
  · rw [strandValue, dite_eq_left h, strandValue,
      dite_eq_left ((liftSet_mem_powersetCard_iff s q).mpr h)]
    rfl
  · simp only [strandValue, liftSet_mem_powersetCard_iff, dite_eq_right h]

private theorem presentPart_val {q v : ℕ} (he : e ≤ v)
    (a : KoszulStrand K n (Fin.cons e d) (q + 1) v) (s : Finset (Fin r)) :
    strandValue (presentPart he a) s = strandValue a (insert 0 (liftSet s)) := by
  by_cases h : s ∈ (Finset.univ : Finset (Fin r)).powersetCard q
  · rw [strandValue, dite_eq_left h, strandValue,
      dite_eq_left ((insert_zero_liftSet_mem_powersetCard_iff s q).mpr h)]
    rfl
  · simp only [strandValue, insert_zero_liftSet_mem_powersetCard_iff, dite_eq_right h]

private def combineParts {q v : ℕ}
    (a : KoszulStrand K n d (q + 1) v) (b : KoszulStrand K n d q (v - e)) :
    KoszulStrand K n (Fin.cons e d) (q + 1) v := fun s => by
  by_cases h0 : 0 ∈ s.val
  · by_cases he : e ≤ v
    · have hset := insert_zero_liftSet_tailSet_of_mem s.val h0
      have hmem : tailSet s.val ∈ (Finset.univ : Finset (Fin r)).powersetCard q := by
        rw [← insert_zero_liftSet_mem_powersetCard_iff, hset]
        exact s.property
      refine ⟨(b ⟨tailSet s.val, hmem⟩).val, ?_⟩
      set z : Poly K n := (b ⟨tailSet s.val, hmem⟩).val
      rw [← hset, prependDegree_sum_insert_zero, multipliers_shift_eq _ _ _ he]
      exact (b ⟨tailSet s.val, hmem⟩).property
    · exact 0
  · have hset := liftSet_tailSet_of_notMem s.val h0
    have hmem : tailSet s.val ∈ (Finset.univ : Finset (Fin r)).powersetCard (q + 1) := by
      rw [← liftSet_mem_powersetCard_iff, hset]
      exact s.property
    refine ⟨(a ⟨tailSet s.val, hmem⟩).val, ?_⟩
    set z : Poly K n := (a ⟨tailSet s.val, hmem⟩).val
    rw [← hset, prependDegree_sum_liftSet]
    exact (a ⟨tailSet s.val, hmem⟩).property

private theorem combineParts_absent {q v : ℕ}
    (a : KoszulStrand K n d (q + 1) v) (b : KoszulStrand K n d q (v - e)) (s : Finset (Fin r)) :
    strandValue (combineParts (e := e) a b) (liftSet s) = strandValue a s := by
  by_cases h : s ∈ (Finset.univ : Finset (Fin r)).powersetCard (q + 1)
  · rw [strandValue, dite_eq_left ((liftSet_mem_powersetCard_iff s (q + 1)).mpr h),
      strandValue, dite_eq_left h]
    rw [combineParts, dite_eq_right (zero_notMem_liftSet s)]
    have hel : tailSet (liftSet s) = s := tailSet_liftSet s
    refine congrArg (fun z : KoszulIndex r (q + 1) => (a z).val) (Subtype.ext ?_)
    exact hel
  · simp only [strandValue, liftSet_mem_powersetCard_iff, dite_eq_right h]

private theorem combineParts_present {q v : ℕ}
    (a : KoszulStrand K n d (q + 1) v) (b : KoszulStrand K n d q (v - e)) (s : Finset (Fin r)) :
    strandValue (combineParts (e := e) a b) (insert 0 (liftSet s)) = if e ≤ v then strandValue b s else 0 := by
  by_cases h : s ∈ (Finset.univ : Finset (Fin r)).powersetCard q
  · rw [strandValue, dite_eq_left ((insert_zero_liftSet_mem_powersetCard_iff s q).mpr h)]
    by_cases he : e ≤ v
    · rw [ite_eq_left he, strandValue, dite_eq_left h]
      rw [combineParts, dite_eq_left (Finset.mem_insert_self 0 (liftSet s)), dite_eq_left he]
      refine congrArg (fun z : KoszulIndex r q => (b z).val) (Subtype.ext ?_)
      exact tailSet_insert_zero_liftSet s
    · simp [combineParts, he]
  · simp only [strandValue, insert_zero_liftSet_mem_powersetCard_iff, dite_eq_right h, ite_self]

private theorem strandValue_eq_zero_present_of_lt {q v : ℕ} (hv : v < e)
    (a : KoszulStrand K n (Fin.cons e d) (q + 1) v) (s : Finset (Fin r)) :
    strandValue a (insert 0 (liftSet s)) = 0 := by
  by_cases h : insert 0 (liftSet s) ∈ (Finset.univ : Finset (Fin (r + 1))).powersetCard (q + 1)
  · rw [strandValue, dite_eq_left h]
    have ha := (a ⟨insert 0 (liftSet s), h⟩).property
    set z : Poly K n := (a ⟨insert 0 (liftSet s), h⟩).val
    change z ∈ Multipliers K n (∑ i ∈ insert 0 (liftSet s), (Fin.cons e d : Fin (r + 1) → ℕ) i) v at ha
    rw [prependDegree_sum_insert_zero] at ha
    have hle : ¬ e + ∑ i ∈ s, d i ≤ v := by omega
    simpa [Multipliers, hle] using ha
  · simp [strandValue, h]

private theorem prependStrand_eq_of_parts {q v : ℕ}
    {a b : KoszulStrand K n (Fin.cons e d) q v}
    (habs : ∀ s, strandValue a (liftSet s) = strandValue b (liftSet s))
    (hprs : ∀ s, strandValue a (insert 0 (liftSet s)) = strandValue b (insert 0 (liftSet s))) :
    a = b := by
  funext s
  apply Subtype.ext
  rw [← strandValue_eq a s, ← strandValue_eq b s]
  by_cases h0 : 0 ∈ s.val
  · rw [← insert_zero_liftSet_tailSet_of_mem s.val h0]
    exact hprs _
  · rw [← liftSet_tailSet_of_notMem s.val h0]
    exact habs _

@[simp] private theorem strandValue_zero {q v : ℕ} (s : Finset (Fin r)) :
    strandValue (0 : KoszulStrand K n d q v) s = 0 := by
  unfold strandValue
  split_ifs <;> rfl

@[simp] private theorem strandValue_sub {q v : ℕ} (a b : KoszulStrand K n d q v)
    (s : Finset (Fin r)) : strandValue (a - b) s = strandValue a s - strandValue b s := by
  unfold strandValue
  split_ifs <;> simp

@[simp] private theorem strandValue_neg {q v : ℕ} (a : KoszulStrand K n d q v)
    (s : Finset (Fin r)) : strandValue (-a) s = -strandValue a s := by
  unfold strandValue
  split_ifs <;> simp

private theorem prepend_cycle_in_absent_part_is_boundary
    (g : Forms K n e) (f : (i : Fin r) → Forms K n (d i)) (q v : ℕ)
    (hOld : Function.Exact (koszulDifferential f (q + 2) v) (koszulDifferential f (q + 1) v))
    (a : KoszulStrand K n (Fin.cons e d) (q + 2) v)
    (ha : koszulDifferential (prependForms g f) (q + 1) v a = 0)
    (hpres : ∀ s, strandValue a (insert 0 (liftSet s)) = 0) :
    ∃ b, koszulDifferential (prependForms g f) (q + 2) v b = a := by
  let x := absentPart a
  have hx : koszulDifferential f (q + 1) v x = 0 := by
    funext s
    apply Subtype.ext
    change (koszulDifferential f (q + 1) v x s).val = 0
    rw [← strandValue_eq _ s, strandValue_differential]
    simp only [x, absentPart_val]
    have h := congrArg (fun z => strandValue z (liftSet s.val)) ha
    rw [strandValue_prepend_differential_absent, hpres, mul_zero, zero_add, strandValue_zero] at h
    exact h
  obtain ⟨b, hb⟩ := (hOld x).mp hx
  refine ⟨combineParts (e := e) b 0, ?_⟩
  apply prependStrand_eq_of_parts
  · intro s
    rw [strandValue_prepend_differential_absent, combineParts_present, strandValue_zero,
      ite_self, mul_zero, zero_add]
    simp only [combineParts_absent]
    rw [← strandValue_differential, hb]
    exact absentPart_val a s
  · intro s
    rw [strandValue_prepend_differential_present, hpres]
    simp [combineParts_present]

/-- Appending an equation preserves higher exactness provided the two
preceding Koszul strands are exact at the relevant adjacent terms. The
degree-shifted test is required only if the cofactor degree is nonnegative. -/
theorem koszulPrepend_higher_exact [CharZero K]
    (g : Forms K n e) (f : (i : Fin r) → Forms K n (d i)) (q v : ℕ)
    (hOld : Function.Exact (koszulDifferential f (q + 2) v) (koszulDifferential f (q + 1) v))
    (hShift : e ≤ v → Function.Exact (koszulDifferential f (q + 1) (v - e))
      (koszulDifferential f q (v - e))) :
    Function.Exact (koszulDifferential (prependForms g f) (q + 2) v)
      (koszulDifferential (prependForms g f) (q + 1) v) := by
  rw [LinearMap.exact_iff]
  refine le_antisymm ?_ (LinearMap.range_le_ker_iff.mpr (koszulDifferential_comp_zero _ _ _))
  intro a ha
  change koszulDifferential (prependForms g f) (q + 1) v a = 0 at ha
  by_cases he : e ≤ v
  · let x := presentPart (q := q + 1) he a
    have hx : koszulDifferential f q (v - e) x = 0 := by
      funext s
      apply Subtype.ext
      change (koszulDifferential f q (v - e) x s).val = 0
      rw [← strandValue_eq _ s, strandValue_differential]
      simp only [x, presentPart_val]
      have h := congrArg (fun z => strandValue z (insert 0 (liftSet s.val))) ha
      rw [strandValue_prepend_differential_present, strandValue_zero] at h
      exact neg_eq_zero.mp h
    obtain ⟨b, hb⟩ := (hShift he (-x)).mp (by rw [map_neg, hx, neg_zero])
    let bp := combineParts (e := e) (q := q + 2) 0 b
    let y := koszulDifferential (prependForms g f) (q + 2) v bp
    have hy (s : Finset (Fin r)) :
        strandValue y (insert 0 (liftSet s)) = strandValue a (insert 0 (liftSet s)) := by
      unfold y bp
      rw [strandValue_prepend_differential_present]
      simp only [combineParts_present, ite_eq_left he]
      rw [← strandValue_differential, hb, strandValue_neg, neg_neg]
      exact presentPart_val he a s
    have hp (s : Finset (Fin r)) : strandValue (a - y) (insert 0 (liftSet s)) = 0 := by
      rw [strandValue_sub, hy, sub_self]
    have hc : koszulDifferential (prependForms g f) (q + 1) v (a - y) = 0 := by
      rw [map_sub, ha]
      unfold y
      have h := LinearMap.congr_fun (koszulDifferential_comp_zero (prependForms g f) (q + 1) v) bp
      change koszulDifferential (prependForms g f) (q + 1) v
        (koszulDifferential (prependForms g f) (q + 2) v bp) = 0 at h
      rw [h, sub_zero]
    obtain ⟨c, hc'⟩ := prepend_cycle_in_absent_part_is_boundary g f q v hOld (a - y) hc hp
    exact ⟨c + bp, by rw [map_add, hc']; exact sub_add_cancel a y⟩
  · exact prepend_cycle_in_absent_part_is_boundary g f q v hOld a ha
      (strandValue_eq_zero_present_of_lt (lt_of_not_ge he) a)

theorem koszulPrepend_higher_finrank_zero [CharZero K]
    (g : Forms K n e) (f : (i : Fin r) → Forms K n (d i)) (q v : ℕ)
    (hOld : finrank K ((koszulComplex f v).homology (q + 2)) = 0)
    (hShift : e ≤ v → finrank K ((koszulComplex f (v - e)).homology (q + 1)) = 0) :
    finrank K ((koszulComplex (prependForms g f) v).homology (q + 2)) = 0 :=
  (koszulHomology_finrank_zero_iff_exact _ _ (q + 1)).mpr
    (koszulPrepend_higher_exact g f q v ((koszulHomology_finrank_zero_iff_exact _ _ _).mp hOld)
      (fun he => (koszulHomology_finrank_zero_iff_exact _ _ _).mp (hShift he)))

end

end PrependGenerator

theorem finrank_koszulStrand (K : Type*) [Field K] {n : ℕ} (hn : 0 < n)
    {r : ℕ} (d : Fin r → ℕ) (q v : ℕ) :
    finrank K (KoszulStrand K n d q v) = koszulStrandDimension n d q v := by
  classical
  rw [Module.finrank_pi_fintype, koszulStrandDimension]
  simp_rw [finrank_multipliers_eq_gradedDimension K hn]
  exact Finset.sum_attach ((Finset.univ : Finset (Fin r)).powersetCard q)
    (fun s => gradedDimension n ((v : ℤ) - (∑ i ∈ s, d i : ℕ)))

theorem coefficient_mul_degree_factors {ι : Type*} [Fintype ι]
    (d : ι → ℕ) (B : PowerSeries ℤ) (v : ℕ) :
    PowerSeries.coeff v ((∏ i, (1 - PowerSeries.X ^ d i)) * B) =
      ∑ s ∈ (Finset.univ : Finset ι).powerset,
        (-1 : ℤ) ^ s.card *
          (if (∑ i ∈ s, d i) ≤ v then PowerSeries.coeff (v - ∑ i ∈ s, d i) B else 0) := by
  classical
  rw [Finset.prod_sub, Finset.sum_mul, map_sum]
  simp only [Finset.prod_const_one, mul_one, Finset.prod_pow_eq_pow_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [mul_assoc, ← show PowerSeries.C ((-1 : ℤ) ^ s.card) = (-1 : PowerSeries ℤ) ^ s.card by simp,
    PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul']

private theorem large_subset_degree_of_no_pairs {ι : Type*} [LinearOrder ι]
    (d : ι → ℕ) (v : ℕ)
    (hpairs : ∀ i j : ι, i < j → v < d i + d j) {s : Finset ι} (hs : 1 < s.card) :
    v < ∑ i ∈ s, d i := by
  obtain ⟨i, j, hi, hj, hij⟩ := Finset.one_lt_card_iff.mp hs
  have hpair : v < d i + d j := by
    rcases lt_or_gt_of_ne hij with h | h
    · exact hpairs i j h
    · simpa only [add_comm] using hpairs j i h
  exact hpair.trans_le <| calc
    d i + d j = ∑ k ∈ ({i, j} : Finset ι), d k := by simp [hij]
    _ ≤ ∑ k ∈ s, d k := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · simpa [Finset.insert_subset_iff] using And.intro hi hj
      · exact fun _ _ _ => Nat.zero_le _

/-- If no pair weight is small enough, the coefficient only sees the
unshifted series and its single-generator shifts. -/
theorem coefficient_mul_degree_factors_of_no_pairs {ι : Type*} [Fintype ι] [LinearOrder ι]
    (d : ι → ℕ) (B : PowerSeries ℤ) (v : ℕ)
    (hpairs : ∀ i j : ι, i < j → v < d i + d j) :
    PowerSeries.coeff v ((∏ i, (1 - PowerSeries.X ^ d i)) * B) =
      PowerSeries.coeff v B -
        ∑ i, if d i ≤ v then PowerSeries.coeff (v - d i) B else 0 := by
  cases isEmpty_or_nonempty ι with
  | inl h => let _ := h; simp
  | inr h =>
    let _ := h
    have hr : 0 < Fintype.card ι := Fintype.card_pos
    rw [coefficient_mul_degree_factors, Finset.sum_powerset, Finset.card_univ]
    rw [← Finset.sum_subset (Finset.range_mono (a := 2) (b := Fintype.card ι + 1) (by omega))]
    · simp [Finset.sum_range_succ, Finset.powersetCard_zero, Finset.powersetCard_one,
        Finset.sum_map, sub_eq_add_neg]
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ => by split_ifs <;> simp
    · intro q hq hq'
      refine Finset.sum_eq_zero fun s hs => ?_
      have hs' : 1 < s.card := by
        rw [(Finset.mem_powersetCard.mp hs).2]
        rw [Finset.mem_range] at hq'
        omega
      rw [ite_eq_right (not_le.mpr (large_subset_degree_of_no_pairs d v hpairs hs')), mul_zero]

/-- Generators all of degree at least `v` leave the tested coefficient
unchanged except for the contribution from degree-`v` generators. -/
theorem coefficient_mul_degree_factors_of_high_degrees {ι : Type*} [Fintype ι] [LinearOrder ι]
    (d : ι → ℕ) (B : PowerSeries ℤ) (v : ℕ)
    (hdeg : ∀ i, v ≤ d i) (hpos : ∀ i, 0 < d i) :
    PowerSeries.coeff v ((∏ i, (1 - PowerSeries.X ^ d i)) * B) =
      PowerSeries.coeff v B -
        (Fintype.card {i // d i = v} : ℤ) * PowerSeries.coeff 0 B := by
  rw [coefficient_mul_degree_factors_of_no_pairs d B v (by
    intro i j _
    have := hdeg i
    have := hpos j
    omega)]
  have hterm (i : ι) : (if d i ≤ v then PowerSeries.coeff (v - d i) B else 0) =
      if d i = v then PowerSeries.coeff 0 B else 0 := by
    by_cases he : d i = v
    · simp [he]
    · have hn : ¬ d i ≤ v := by have := hdeg i; omega
      simp [he, hn]
  simp_rw [hterm]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, Fintype.card_subtype]

/-- The signed coefficient is the alternating dimension of the Koszul
terms in its internal degree. -/
theorem predictionCoefficient_eq_alternating_koszul (n : ℕ) (hn : 0 < n)
    {r : ℕ} (d : Fin r → ℕ) (v : ℕ) :
    predictionCoefficient n d v =
      ∑ q ∈ Finset.range (r + 1), (-1 : ℤ) ^ q * (koszulStrandDimension n d q v : ℤ) := by
  classical
  unfold predictionCoefficient predictionSeries
  rw [coefficient_mul_degree_factors, Finset.sum_powerset, Finset.card_univ, Fintype.card_fin]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [koszulStrandDimension, Nat.cast_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  rw [(Finset.mem_powersetCard.mp hs).2]
  congr 1
  by_cases h : (∑ i ∈ s, d i) ≤ v
  · have hi : 0 ≤ (v : ℤ) - (∑ i ∈ s, d i : ℕ) := by omega
    rw [ite_eq_left h, PowerSeries.invOneSubPow_val_eq_mk_sub_one_add_choose_of_pos ℤ n hn,
      PowerSeries.coeff_mk, gradedDimension, ite_eq_left hi, Int.toNat_sub]
  · rw [ite_eq_right h, gradedDimension, ite_eq_right (by omega), Nat.cast_zero]

/-- In the absence of pairs, rank-nullity gives the signed coefficient
plus the actual first homology for the quotient dimension. -/
theorem hilbertFunction_eq_signed_add_homology_of_no_pairs
    {K : Type*} [Field K] {n r : ℕ} (hn : 0 < n) {d : Fin r → ℕ}
    (f : (i : Fin r) → Forms K n (d i)) (v : ℕ)
    (hpairs : ∀ i j : Fin r, i < j → v < d i + d j) :
    (hilbertFunction K n (degreeIdeal K n d f) v : ℤ) =
      predictionCoefficient n d v + (finrank K (FirstKoszulHomology f v) : ℤ) := by
  have hshift (e : ℕ) :
      (if e ≤ v then PowerSeries.coeff (v - e) (PowerSeries.invOneSubPow ℤ n).val else 0) =
        (finrank K (Multipliers K n e v) : ℤ) := by
    rw [finrank_multipliers_eq_gradedDimension K hn]
    by_cases h : e ≤ v
    · have hi : 0 ≤ (v : ℤ) - e := by omega
      rw [ite_eq_left h, PowerSeries.invOneSubPow_val_eq_mk_sub_one_add_choose_of_pos ℤ n hn,
        PowerSeries.coeff_mk, gradedDimension, ite_eq_left hi, Int.toNat_sub]
    · rw [ite_eq_right h, gradedDimension, ite_eq_right (by omega), Nat.cast_zero]
  have hforms : Multipliers K n 0 v = Forms K n v := by simp [Multipliers]
  have hformsRank := congrArg (fun W : Submodule K (Poly K n) => finrank K W) hforms
  have hf : PowerSeries.coeff v (PowerSeries.invOneSubPow ℤ n).val =
      (finrank K (Forms K n v) : ℤ) := by
    simpa only [Nat.zero_le, ite_eq_left, Nat.sub_zero, hformsRank] using hshift 0
  unfold predictionCoefficient predictionSeries
  rw [coefficient_mul_degree_factors_of_no_pairs d _ v hpairs, hf]
  simp_rw [hshift]
  rw [← Nat.cast_sum, ← Module.finrank_pi_fintype]
  have hh := hilbertFunction_add_rank f v
  rw [← finrank_forms (K := K)] at hh
  have hm := (multiplication f v).finrank_range_add_finrank_ker
  rw [← finrank_firstKoszulHomology_eq_ker_of_no_pairs f v hpairs] at hm
  omega

/-- Maximal rank suffices for the predicted coefficient's nonnegative part
at any degree with no eligible generator pair. -/
theorem hilbertFunction_eq_toNat_of_maximal_rank_of_no_pairs
    {K : Type*} [Field K] {n r : ℕ} (hn : 0 < n) {d : Fin r → ℕ}
    (f : (i : Fin r) → Forms K n (d i)) (v : ℕ)
    (hpairs : ∀ i j : Fin r, i < j → v < d i + d j)
    (hmax : Function.Injective (multiplication f v) ∨ Function.Surjective (multiplication f v)) :
    hilbertFunction K n (degreeIdeal K n d f) v = (predictionCoefficient n d v).toNat := by
  have hdim := hilbertFunction_eq_signed_add_homology_of_no_pairs hn f v hpairs
  rcases hmax with hinj | hsur
  · have hz : finrank K (FirstKoszulHomology f v) = 0 := by
      rw [finrank_firstKoszulHomology_eq_ker_of_no_pairs f v hpairs,
        LinearMap.ker_eq_bot.mpr hinj, finrank_bot]
    omega
  · have hq := hilbertFunction_add_rank f v
    rw [LinearMap.range_eq_top.mpr hsur, finrank_top, finrank_forms] at hq
    omega

/-- Finite Euler characteristic written in terms of dimensions of homology
and differential ranges, with the boundary ranks kept explicit. -/
theorem alternating_sum_dims (C H R : ℕ → ℕ) (n : ℕ)
    (h : ∀ q < n, C q = H q + R q + R (q + 1)) :
    (∑ q ∈ Finset.range n, (-1 : ℤ) ^ q * (C q : ℤ)) =
      (∑ q ∈ Finset.range n, (-1 : ℤ) ^ q * (H q : ℤ)) +
        (R 0 : ℤ) - (-1 : ℤ) ^ n * (R n : ℤ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, ih (fun q hq => h q (by omega)),
      h n (by omega), Nat.cast_add, Nat.cast_add, pow_succ]
    ring

/-- When all higher homology vanishes, the signed Hilbert coefficient is
degree-zero homology minus degree-one homology. -/
theorem predictionCoefficient_eq_homology_difference
    (n : ℕ) (hn : 0 < n) {r : ℕ} (hr : 1 ≤ r) (d : Fin r → ℕ) (v : ℕ)
    (H R : ℕ → ℕ) (hR0 : R 0 = 0) (hRtop : R (r + 1) = 0)
    (hdim : ∀ q ≤ r, koszulStrandDimension n d q v = H q + R q + R (q + 1))
    (hvanish : ∀ q, 2 ≤ q → q ≤ r → H q = 0) :
    predictionCoefficient n d v = (H 0 : ℤ) - (H 1 : ℤ) := by
  rw [predictionCoefficient_eq_alternating_koszul n hn,
    alternating_sum_dims _ H R (r + 1) (fun q hq => hdim q (by omega)), hR0, hRtop]
  simp only [Nat.cast_zero, add_zero, mul_zero, sub_zero]
  rw [← Finset.sum_subset (Finset.range_mono (a := 2) (b := r + 1) (by omega))]
  · simp [Finset.sum_range_succ, sub_eq_add_neg]
  · intro q hqr hq2
    rw [Finset.mem_range] at hqr hq2
    rw [hvanish q (by omega) (by omega), Nat.cast_zero, mul_zero]

/-- The actual Euler formula through any degree where higher homology vanishes. -/
theorem hilbertFunction_eq_signed_add_koszulHomology {K : Type*} [Field K] [CharZero K]
    {n r : ℕ} (hn : 0 < n) (hr : 0 < r) {d : Fin r → ℕ}
    (f : (i : Fin r) → Forms K n (d i)) (v : ℕ)
    (hvanish : ∀ q, 2 ≤ q → q ≤ r → finrank K ((koszulComplex f v).homology q) = 0) :
    (hilbertFunction K n (degreeIdeal K n d f) v : ℤ) = predictionCoefficient n d v +
        (finrank K ((koszulComplex f v).homology 1) : ℤ) := by
  have hc := predictionCoefficient_eq_homology_difference n hn hr d v
    (fun q => finrank K ((koszulComplex f v).homology q)) (koszulBoundaryRank f v)
    (koszulBoundaryRank_zero f v) (koszulBoundaryRank_zero_above f v (r + 1) (by omega))
    (fun q _ => (finrank_koszulStrand K hn d q v).symm.trans
      (koszulComplex_homology_rank_identity f v q)) hvanish
  rw [koszulHomology_degree_zero_eq_hilbert] at hc
  omega

/-- The restricted prefix argument of Proposition 2.1. The shifted
cofactor grades lie below the first zero of the smaller quotient, and the
prefix Hilbert formula gives the signed coefficient before that zero. -/
theorem koszulHomology_vanishing_of_prefix_hilbert {K : Type*} [Field K] [CharZero K]
    {n r : ℕ} (hn : 0 < n) {d : Fin r → ℕ} (f : (i : Fin r) → Forms K n (d i))
    (E : ℕ)
    (hHilbert : ∀ (m : ℕ) (ι : Fin m ↪ Fin r) (v : ℕ), v ≤ E →
      0 < hilbertFunction K n (degreeIdeal K n (d ∘ ι) (fun i => f (ι i))) v →
      (hilbertFunction K n (degreeIdeal K n (d ∘ ι) (fun i => f (ι i))) v : ℤ) =
        predictionCoefficient n (d ∘ ι) v)
    (hshift : ∀ (m : ℕ) (ι : Fin m ↪ Fin r) (j : Fin r), j ∉ Set.range ι →
      ∀ v ≤ E, d j ≤ v →
        0 < hilbertFunction K n (degreeIdeal K n (d ∘ ι) (fun i => f (ι i))) (v - d j)) :
    (∀ v ≤ E, ∀ q, 2 ≤ q → finrank K ((koszulComplex f v).homology q) = 0) ∧
      (∀ v ≤ E, 0 < hilbertFunction K n (degreeIdeal K n d f) v →
        finrank K ((koszulComplex f v).homology 1) = 0) := by
  revert f
  induction d using Fin.consInduction with
  | elim0 =>
    intro f _ _
    have hz (v q : ℕ) (hq : 0 < q) : finrank K ((koszulComplex f v).homology q) = 0 := by
      have h := koszulComplex_homology_rank_identity f v q
      rw [koszulStrand_finrank_zero_above _ _ _ hq] at h
      omega
    exact ⟨fun v _ q hq => hz v q (by omega), fun v _ _ => hz v 1 (by omega)⟩
  | @cons r e d ih =>
    intro f hHilbert hshift
    let g : Forms K n e := f 0
    let old : (i : Fin r) → Forms K n (d i) := fun i => f i.succ
    have hprepend : prependForms g old = f := by
      funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · exact prependForms_zero g old
      · exact prependForms_succ g old j
    obtain ⟨hOldHigh, hOldOne⟩ := ih old
      (fun m ι v hv hp => hHilbert m (ι.trans (Fin.succEmb r)) v hv hp)
      (fun m ι j hj v hv he => hshift m (ι.trans (Fin.succEmb r)) j.succ
        (by
          rintro ⟨i, hi⟩
          exact hj ⟨i, (Fin.succEmb r).injective hi⟩) v hv he)
    have hHigher : ∀ v ≤ E, ∀ q, 2 ≤ q → finrank K ((koszulComplex f v).homology q) = 0 := by
      intro v hv q hq
      obtain ⟨a, rfl⟩ : ∃ a, q = a + 2 := ⟨q - 2, by omega⟩
      rw [← hprepend]
      apply koszulPrepend_higher_finrank_zero g old a v (hOldHigh v hv (a + 2) (by omega))
      intro he
      by_cases h : a = 0
      · subst a
        have hp : 0 < hilbertFunction K n (degreeIdeal K n d old) (v - e) := by
          exact hshift r (Fin.succEmb r) 0 (by simp) v hv he
        exact hOldOne (v - e) (le_trans (Nat.sub_le _ _) hv) hp
      · exact hOldHigh (v - e) (le_trans (Nat.sub_le _ _) hv) (a + 1) (by omega)
    refine ⟨hHigher, ?_⟩
    intro v hv hp
    have hcoeff := hHilbert (r + 1) (Function.Embedding.refl _) v hv hp
    have heuler := hilbertFunction_eq_signed_add_koszulHomology hn (Nat.succ_pos r) f v
      (fun q hq _ => hHigher v hv q hq)
    change (hilbertFunction K n (degreeIdeal K n (Fin.cons e d) f) v : ℤ) =
      predictionCoefficient n (Fin.cons e d) v at hcoeff
    omega

/-- Adding a generator multiplies the signed series by its expected factor. -/
theorem predictionCoefficient_cons (n : ℕ) {r : ℕ} (e : ℕ)
    (d : Fin r → ℕ) (v : ℕ) :
    predictionCoefficient n (Fin.cons e d) v =
      predictionCoefficient n d v - if e ≤ v then predictionCoefficient n d (v - e) else 0 := by
  unfold predictionCoefficient predictionSeries
  rw [Fin.prod_univ_succ, Fin.cons_zero]
  simp only [Fin.cons_succ]
  rw [mul_assoc, sub_mul, one_mul, map_sub, PowerSeries.coeff_X_pow_mul']

theorem predictionCoefficient_zero (n : ℕ) (hn : 0 < n) {r : ℕ}
    (d : Fin r → ℕ) (hd : ∀ i, 0 < d i) :
    predictionCoefficient n d 0 = 1 := by
  unfold predictionCoefficient predictionSeries
  rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul, map_prod]
  have hfactor (i : Fin r) : PowerSeries.constantCoeff (R := ℤ)
      (1 - PowerSeries.X ^ d i) = 1 := by
    rw [map_sub, map_one, map_pow, PowerSeries.constantCoeff_X, zero_pow (hd i).ne', sub_zero]
  simp only [hfactor, Finset.prod_const_one, one_mul]
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply,
    PowerSeries.invOneSubPow_val_eq_mk_sub_one_add_choose_of_pos ℤ n hn, PowerSeries.coeff_mk]
  simp

/-- A single generator of the tested degree decreases the signed count by
one, while a generator of larger degree has no effect in that degree. -/
theorem predictionCoefficient_cons_of_le (n : ℕ) (hn : 0 < n) {r : ℕ}
    (d : Fin r → ℕ) (hd : ∀ i, 0 < d i) {e v : ℕ} (h : v ≤ e) :
    predictionCoefficient n (Fin.cons e d) v =
      predictionCoefficient n d v - if e = v then 1 else 0 := by
  rw [predictionCoefficient_cons]
  by_cases he : e = v
  · subst e
    rw [ite_eq_left le_rfl, Nat.sub_self, predictionCoefficient_zero n hn d hd, ite_eq_left rfl]
  · rw [ite_eq_right he, ite_eq_right (by omega)]

private theorem predictionSeries_partition_degrees (n : ℕ) {r l : ℕ}
    (d : Fin r → ℕ) (t : ℕ) (e : Fin l ≃ {i : Fin r // d i < t}) :
    predictionSeries n d =
      (∏ i : {i : Fin r // ¬ d i < t}, (1 - PowerSeries.X ^ d i.val)) *
        predictionSeries n (fun j => d (e j).val) := by
  unfold predictionSeries
  rw [← Fintype.prod_subtype_mul_prod_subtype (fun i => d i < t)]
  have hprod : (∏ j : Fin l, (1 - PowerSeries.X ^ d (e j).val : PowerSeries ℤ)) =
      ∏ i : {i : Fin r // d i < t}, (1 - PowerSeries.X ^ d i.val) :=
    Fintype.prod_equiv e _ _ (fun _ => rfl)
  rw [hprod, mul_assoc]
  exact mul_left_comm _ _ _

/-- The signed coefficient below a tested degree is unaffected by discarding
forms of at least that degree. At the tested degree each removed form of
exactly that degree contributes minus one. -/
theorem predictionCoefficient_prune_high_degrees (n : ℕ) (hn : 0 < n)
    {r l : ℕ} (d : Fin r → ℕ) (hd : ∀ i, 0 < d i) (t : ℕ)
    (e : Fin l ≃ {i : Fin r // d i < t}) {v : ℕ} (hvt : v ≤ t) :
    predictionCoefficient n d v =
      predictionCoefficient n (fun j => d (e j).val) v -
        if v = t then (Fintype.card {i : Fin r // d i = t} : ℤ) else 0 := by
  let high := {i : Fin r // ¬ d i < t}
  let highD (i : high) := d i.val
  change PowerSeries.coeff v (predictionSeries n d) = _
  rw [predictionSeries_partition_degrees n d t e]
  rw [coefficient_mul_degree_factors_of_high_degrees highD _ v
    (fun i : high => hvt.trans (Nat.le_of_not_lt i.property)) (fun i : high => hd i.val)]
  have hzero := predictionCoefficient_zero n hn (fun j => d (e j).val) (fun j => hd (e j).val)
  change PowerSeries.coeff 0 (predictionSeries n (fun j => d (e j).val)) = 1 at hzero
  rw [hzero, mul_one]
  by_cases hv : v = t
  · subst v
    rw [ite_eq_left rfl]
    have ec : {i : high // highD i = t} ≃ {i : Fin r // d i = t} :=
      { toFun := fun i => ⟨i.val.val, i.property⟩
        invFun := fun i =>
          ⟨⟨i.val, fun h => (lt_irrefl t) (by simpa only [i.property] using h)⟩, i.property⟩
        left_inv := fun i => Subtype.ext (Subtype.ext rfl)
        right_inv := fun i => Subtype.ext rfl }
    rw [Fintype.card_congr ec]
    rfl
  · let _ : IsEmpty {i : high // highD i = v} :=
      ⟨fun i => hv (by
        have hi := Nat.le_of_not_lt i.val.property
        have he : d i.val.val = v := i.property
        omega)⟩
    rw [ite_eq_right hv, Fintype.card_of_isEmpty, Nat.cast_zero]
    rfl

theorem firstNonpositive_pos {n r : ℕ} (hr : n ≤ r) (hn : 0 < n)
    (d : Fin r → ℕ) (hd : ∀ i, 0 < d i) : 0 < firstNonpositive hr d := by
  have hT := firstNonpositive_spec hr d
  by_contra! h
  have hzero : firstNonpositive hr d = 0 := by omega
  rw [hzero, predictionCoefficient_zero n hn d hd] at hT
  omega

end Euler

section Cutoff

theorem hilbertFunction_degree_zero {K : Type*} [Field K] {n r : ℕ}
    {d : Fin r → ℕ} (f : (i : Fin r) → Forms K n (d i)) (hd : ∀ i, 0 < d i) :
    hilbertFunction K n (degreeIdeal K n d f) 0 = 1 := by
  have hsrc := finrank_multiplication_source (K := K) (n := n) d 0
  simp only [Nat.le_zero, (show ∀ i, d i ≠ 0 from fun i => (hd i).ne'), ite_false,
    Finset.sum_const_zero] at hsrc
  have hrank := (multiplication f 0).finrank_range_le
  rw [hsrc] at hrank
  have hdim := hilbertFunction_add_rank f 0
  simp only [Nat.add_zero, Nat.choose_zero_right] at hdim
  omega

/-- The two tests give the entire positive truncation once the preceding
Euler and hyperplane conclusions have been established. -/
theorem positiveTruncation_of_two_tests
    (A H : ℕ → ℕ) (F : ℕ → ℤ) (E T : ℕ)
    (hE : A E = 0) (hbeforeE : ∀ v < E, 0 < A v)
    (hafterE : ∀ v, E ≤ v → A v = 0)
    (hT : F T ≤ 0) (hbeforeT : ∀ v < T, 0 < F v)
    (heuler : ∀ v ≤ E, (A v : ℤ) = F v + (H v : ℤ))
    (hmono : ∀ u v, u ≤ v → v ≤ E → H u ≤ H v)
    (hupper : (A (T - 1) : ℤ) ≤ F (T - 1))
    (htestzero : A T = 0) :
    ∀ v, A v = positiveTruncation F v := by
  classical
  have hTE : T ≤ E := by
    by_contra! hlt
    have h := heuler E le_rfl
    rw [hE, Nat.cast_zero] at h
    have hf := hbeforeT E hlt
    have hh : 0 ≤ (H E : ℤ) := Int.natCast_nonneg _
    omega
  have hET : E ≤ T := by
    by_contra! hlt
    have h := hbeforeE T hlt
    omega
  have heq : E = T := le_antisymm hET hTE
  have htop : H (T - 1) = 0 := by
    have h := heuler (T - 1) (by omega)
    omega
  intro v
  by_cases hv : v < T
  · have hz : H v = 0 := by
      have h := hmono v (T - 1) (by omega) (by omega)
      omega
    have hpre : ∀ q ∈ Finset.range (v + 1), 0 < F q := by
      intro q hq
      exact hbeforeT q (by rw [Finset.mem_range] at hq; omega)
    rw [positiveTruncation, ite_eq_left hpre]
    have h := heuler v (by omega)
    rw [hz, Nat.cast_zero, add_zero] at h
    rw [← h]
    simp
  · have hpre : ¬ (∀ q ∈ Finset.range (v + 1), 0 < F q) := by
      intro h
      have h' := h T (Finset.mem_range.mpr (by omega))
      omega
    rw [hafterE v (by omega), positiveTruncation, ite_eq_right hpre]

/-- Two tests for an actual homogeneous quotient, with the first zero
found from the zero test and vanishing propagated in the quotient itself. -/
theorem hilbertFunction_of_two_tests {K : Type*} [Field K] {n r : ℕ}
    (I : Ideal (Poly K n)) (d : Fin r → ℕ) (hr : n ≤ r) (H : ℕ → ℕ)
    (hupper : (hilbertFunction K n I (firstNonpositive hr d - 1) : ℤ) ≤
      predictionCoefficient n d (firstNonpositive hr d - 1))
    (htestzero : hilbertFunction K n I (firstNonpositive hr d) = 0)
    (heuler : ∀ v, (∀ u < v, 0 < hilbertFunction K n I u) →
      (hilbertFunction K n I v : ℤ) = predictionCoefficient n d v + (H v : ℤ))
    (hmono : ∀ u v, u ≤ v → (∀ w < v, 0 < hilbertFunction K n I w) → H u ≤ H v) :
    ∀ v, hilbertFunction K n I v = predictedHilbertFunction n d v := by
  let T := firstNonpositive hr d
  let hex : ∃ v, hilbertFunction K n I v = 0 := ⟨T, htestzero⟩
  let E := Nat.find hex
  have hE : hilbertFunction K n I E = 0 := Nat.find_spec hex
  have hbeforeE : ∀ v < E, 0 < hilbertFunction K n I v := by
    intro v hv
    exact Nat.pos_of_ne_zero (Nat.find_min hex hv)
  refine positiveTruncation_of_two_tests _ H _ E T hE hbeforeE
    (fun v hv => hilbertFunction_zero_of_le I hv hE) (firstNonpositive_spec hr d)
    (fun _ hv => predictionCoefficient_pos_of_lt_firstNonpositive hr d hv)
    ?_ ?_ hupper htestzero
  · exact fun v hv => heuler v (fun u hu => hbeforeE u (hu.trans_le hv))
  · exact fun u v huv hv => hmono u v huv (fun w hw => hbeforeE w (hw.trans_le hv))

private theorem koszulHomology_degree_zero_internal_eq_zero {K : Type*}
    [Field K] [CharZero K] {n r : ℕ} {d : Fin r → ℕ}
    (f : (i : Fin r) → Forms K n (d i)) (hd : ∀ i, 0 < d i)
    (q : ℕ) (hq : 0 < q) : finrank K ((koszulComplex f 0).homology q) = 0 := by
  have hz : finrank K (KoszulStrand K n d q 0) = 0 := by
    rw [Module.finrank_pi_fintype]
    refine Finset.sum_eq_zero fun s _ => ?_
    change finrank K (Multipliers K n (∑ i ∈ s.val, d i) 0) = 0
    have hs : s.val.Nonempty := by
      rw [← Finset.card_pos, (Finset.mem_powersetCard.mp s.property).2]
      exact hq
    obtain ⟨i, hi⟩ := hs
    have hle : d i ≤ ∑ j ∈ s.val, d j := Finset.single_le_sum (fun j _ => Nat.zero_le (d j)) hi
    have hpos := (hd i).trans_le hle
    rw [finrank_multipliers, ite_eq_right (by omega)]
  have h := koszulComplex_homology_rank_identity f 0 q
  omega

/-- Higher homology of the original strands vanishes as long as the
restricted higher homology continues to vanish. -/
theorem koszulHomology_higher_vanishing_of_coordinate_section
    {K : Type*} [Field K] [CharZero K] {n r : ℕ} {d : Fin r → ℕ}
    (f : (i : Fin r) → Forms K (n + 1) (d i)) (hd : ∀ i, 0 < d i)
    (hplane : ∀ v, (∀ u < v, 0 < hilbertFunction K (n + 1) (degreeIdeal K (n + 1) d f) u) →
      ∀ q, 2 ≤ q → finrank K ((koszulComplex (restrictedForms f) v).homology q) = 0)
    (v : ℕ) (hv : ∀ u < v, 0 < hilbertFunction K (n + 1) (degreeIdeal K (n + 1) d f) u)
    (q : ℕ) (hq : 2 ≤ q) :
    finrank K ((koszulComplex f v).homology q) = 0 := by
  induction v with
  | zero => exact koszulHomology_degree_zero_internal_eq_zero f hd q (by omega)
  | succ v ih =>
    have h := @homology_finrank_middle_le K _ (koszulHyperplaneSequence f v)
      (koszulHyperplaneSequence_shortExact f v) q (koszulComplex_homology_finite f v q)
      (koszulComplex_homology_finite f (v + 1) q)
      (koszulComplex_homology_finite (restrictedForms f) (v + 1) q)
    change finrank K ((koszulComplex f (v + 1)).homology q) ≤
      finrank K ((koszulComplex f v).homology q) +
        finrank K ((koszulComplex (restrictedForms f) (v + 1)).homology q) at h
    rw [ih (fun u hu => hv u (by omega)), hplane (v + 1) hv q hq, Nat.zero_add] at h
    exact Nat.eq_zero_of_le_zero h

/-- Proposition 2.1's coordinate-section deduction. Once the restricted
higher homology vanishes up to the first zero of the original quotient,
the two tests determine every coefficient of its Hilbert series. -/
theorem hilbertFunction_of_coordinate_section_two_tests
    {K : Type*} [Field K] [CharZero K] {n r : ℕ} {d : Fin r → ℕ}
    (f : (i : Fin r) → Forms K (n + 1) (d i)) (hd : ∀ i, 0 < d i) (hr : n + 1 ≤ r)
    (hplane : ∀ v, (∀ u < v, 0 < hilbertFunction K (n + 1) (degreeIdeal K (n + 1) d f) u) →
      ∀ q, 2 ≤ q → finrank K ((koszulComplex (restrictedForms f) v).homology q) = 0)
    (hupper : (hilbertFunction K (n + 1) (degreeIdeal K (n + 1) d f)
        (firstNonpositive hr d - 1) : ℤ) ≤
      predictionCoefficient (n + 1) d (firstNonpositive hr d - 1))
    (hzero : hilbertFunction K (n + 1) (degreeIdeal K (n + 1) d f) (firstNonpositive hr d) = 0) :
    ∀ v, hilbertFunction K (n + 1) (degreeIdeal K (n + 1) d f) v =
      predictedHilbertFunction (n + 1) d v := by
  let I := degreeIdeal K (n + 1) d f
  let H (q v : ℕ) := finrank K ((koszulComplex f v).homology q)
  let P (q v : ℕ) := finrank K ((koszulComplex (restrictedForms f) v).homology q)
  have hsub (q v : ℕ) : H q v ≤ H q (v + 1) + P (q + 1) (v + 1) := by
    exact @homology_finrank_subcomplex_le K _ (koszulHyperplaneSequence f v)
      (koszulHyperplaneSequence_shortExact f v) q (koszulComplex_homology_finite f v q)
      (koszulComplex_homology_finite f (v + 1) q)
      (koszulComplex_homology_finite (restrictedForms f) (v + 1) (q + 1))
  have hH (v : ℕ) (hv : ∀ u < v, 0 < hilbertFunction K (n + 1) I u)
      (q : ℕ) (hq : 2 ≤ q) : H q v = 0 :=
    koszulHomology_higher_vanishing_of_coordinate_section f hd hplane v hv q hq
  refine hilbertFunction_of_two_tests I d hr (H 1) hupper hzero ?_ ?_
  · intro v hv
    exact hilbertFunction_eq_signed_add_koszulHomology (by omega) (by omega)
      f v (fun q hq _ => hH v hv q hq)
  · intro u v huv hv
    induction v, huv using Nat.le_induction with
    | base => exact le_rfl
    | succ v hv' ih =>
      have hp : P 2 (v + 1) = 0 := hplane _ hv 2 (by omega)
      have hs := hsub 1 v
      change H 1 v ≤ H 1 (v + 1) + P 2 (v + 1) at hs
      have hle := ih (fun w hw => hv w (by omega))
      omega

end Cutoff

end FrobergFourMixed

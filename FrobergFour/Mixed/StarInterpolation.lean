module

public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.Data.Finset.Card
public import Mathlib.Algebra.Polynomial.Eval.Degree
public import Mathlib.Algebra.Polynomial.BigOperators
public import FrobergFour.Mixed.Statement
public import Mathlib.Data.Sym.Card
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! Polynomial interpolation at the prescribed intersections of hyperplanes in
Appendix B. A node is indexed by the hyperplanes that contain it. -/

@[expose] public section

noncomputable section

namespace FrobergFourMixed.StarInterpolation

open Finset MvPolynomial
open scoped BigOperators

variable {K I J σ : Type*} [Field K] [DecidableEq I]

def separator (L : I → MvPolynomial σ K) (S N : Finset I) : MvPolynomial σ K :=
  ∏ i ∈ S \ N, L i

theorem separator_isHomogeneous (L : I → MvPolynomial σ K) (S N : Finset I)
    (hL : ∀ i, (L i).IsHomogeneous 1) (hN : N ⊆ S) :
    (separator L S N).IsHomogeneous (S.card - N.card) := by
  unfold separator
  have hsum : (∑ _i ∈ S \ N, (1 : ℕ)) = S.card - N.card := by
    simp [card_sdiff_of_subset hN]
  have hp := IsHomogeneous.prod (S \ N) L (fun _ => 1) (fun i _ => hL i)
  rw [hsum] at hp
  exact hp

theorem eval_separator_ne_zero (L : I → MvPolynomial σ K) (S N : Finset I) (x : σ → K)
    (hN : ∀ i ∈ S, eval x (L i) = 0 ↔ i ∈ N) : eval x (separator L S N) ≠ 0 := by
  rw [separator, map_prod, prod_ne_zero_iff]
  intro i hi hzero
  exact (mem_sdiff.mp hi).2 ((hN i (mem_sdiff.mp hi).1).mp hzero)

theorem eval_separator_other (L : I → MvPolynomial σ K) (S N N' : Finset I) (x : σ → K)
    (hN' : N' ⊆ S) (hcard : N'.card = N.card) (hne : N ≠ N')
    (hx : ∀ i ∈ S, eval x (L i) = 0 ↔ i ∈ N') :
    eval x (separator L S N) = 0 := by
  have hsub : ¬N' ⊆ N := fun h => hne (eq_of_subset_of_card_le h hcard.ge).symm
  obtain ⟨i, hi, hin⟩ := not_subset.mp hsub
  rw [separator, map_prod]
  exact prod_eq_zero (mem_sdiff.mpr ⟨hN' hi, hin⟩) ((hx i (hN' hi)).mpr hi)

variable [Fintype J]

/-- An explicit homogeneous interpolant in the degree given by the number of
remaining hyperplanes minus the number incident with each node. -/
def interpolant (L : I → MvPolynomial σ K) (S : Finset I) (N : J → Finset I)
    (x : J → σ → K) (values : J → K) : MvPolynomial σ K :=
  ∑ j, C (values j / eval (x j) (separator L S (N j))) * separator L S (N j)

theorem interpolant_isHomogeneous (L : I → MvPolynomial σ K) (S : Finset I)
    (N : J → Finset I) (x : J → σ → K) (values : J → K) (v : ℕ)
    (hL : ∀ i, (L i).IsHomogeneous 1) (hN : ∀ j, N j ⊆ S) (hcard : ∀ j, (N j).card = v) :
    (interpolant L S N x values).IsHomogeneous (S.card - v) := by
  apply IsHomogeneous.sum
  intro j _
  rw [← hcard j]
  exact (separator_isHomogeneous L S (N j) hL (hN j)).C_mul _

theorem eval_interpolant (L : I → MvPolynomial σ K) (S : Finset I)
    (N : J → Finset I) (x : J → σ → K) (values : J → K) (v : ℕ)
    (hN : ∀ j, N j ⊆ S) (hcard : ∀ j, (N j).card = v) (hNinj : Function.Injective N)
    (hx : ∀ j i, i ∈ S → (eval (x j) (L i) = 0 ↔ i ∈ N j)) (j : J) :
    eval (x j) (interpolant L S N x values) = values j := by
  classical
  rw [interpolant, map_sum, sum_eq_single j]
  · rw [map_mul, eval_C, div_mul_cancel₀]
    exact eval_separator_ne_zero L S (N j) (x j) (hx j)
  · intro j' _ hne
    rw [map_mul, eval_separator_other L S (N j') (N j) (x j)
      (hN j) ((hcard j).trans (hcard j').symm) (hNinj.ne hne) (hx j), mul_zero]
  · simp

/-- The explicit interpolant is zero when there are too few remaining
hyperplanes for any prescribed intersection. -/
theorem interpolant_eq_zero_of_card_lt (L : I → MvPolynomial σ K) (S : Finset I)
    (N : J → Finset I) (x : J → σ → K) (values : J → K) (v : ℕ)
    (hN : ∀ j, N j ⊆ S) (hcard : ∀ j, (N j).card = v) (h : S.card < v) :
    interpolant L S N x values = 0 := by
  apply sum_eq_zero
  intro j _
  have hle := card_le_card (hN j)
  rw [hcard j] at hle
  exact False.elim ((not_le_of_gt h) hle)

/-- The linear form obtained by evaluating a coefficient vector as a
univariate polynomial at the given parameter. -/
def evaluationForm (v : ℕ) (t : K) : MvPolynomial (Fin (v + 1)) K :=
  ∑ j : Fin (v + 1), C (t ^ j.val) * X j

theorem evaluationForm_isHomogeneous (v : ℕ) (t : K) :
    (evaluationForm v t).IsHomogeneous 1 := by
  apply IsHomogeneous.sum
  intro j _
  exact (isHomogeneous_X K j).C_mul _

def nodePolynomial (a : I → K) (N : Finset I) : Polynomial K :=
  ∏ i ∈ N, (Polynomial.X - Polynomial.C (a i))

omit [DecidableEq I] in
theorem nodePolynomial_natDegree (a : I → K) (N : Finset I) :
    (nodePolynomial a N).natDegree = N.card := by
  rw [nodePolynomial, Polynomial.natDegree_prod_of_monic]
  · simp
  · intro i _
    exact Polynomial.monic_X_sub_C _

/-- A nonzero coefficient vector representing the node for a set of distinct
parameters. Its coordinates are those of a product of linear factors. -/
def nodeVector (v : ℕ) (a : I → K) (N : Finset I) : Fin (v + 1) → K :=
  fun j => (nodePolynomial a N).coeff j.val

omit [DecidableEq I] in
theorem nodeVector_last (v : ℕ) (a : I → K) (N : Finset I) (hcard : N.card = v) :
    nodeVector v a N (Fin.last v) = 1 := by
  have hm : (nodePolynomial a N).Monic := by
    apply Polynomial.monic_prod_of_monic
    intro i _
    exact Polynomial.monic_X_sub_C _
  have hdeg := (nodePolynomial_natDegree a N).trans hcard
  rw [nodeVector, Fin.val_last, ← hdeg]
  exact hm.leadingCoeff

omit [DecidableEq I] in
theorem eval_evaluationForm_nodeVector (v : ℕ) (a : I → K) (N : Finset I)
    (hcard : N.card = v) (t : K) :
    eval (nodeVector v a N) (evaluationForm v t) = ∏ i ∈ N, (t - a i) := by
  have hdeg : (nodePolynomial a N).natDegree < v + 1 := by
    rw [nodePolynomial_natDegree, hcard]
    exact Nat.lt_succ_self _
  rw [evaluationForm, map_sum]
  simp only [map_mul, eval_C, eval_X, nodeVector]
  simp_rw [mul_comm (t ^ _)]
  rw [Fin.sum_univ_eq_sum_range (fun j => (nodePolynomial a N).coeff j * t ^ j),
    ← Polynomial.eval_eq_sum_range' hdeg]
  change Polynomial.evalRingHom t (nodePolynomial a N) = _
  simp only [nodePolynomial, map_prod, map_sub, Polynomial.coe_evalRingHom,
    Polynomial.eval_X, Polynomial.eval_C]

/-- Distinct parameters give a configuration with exactly the specified
hyperplanes passing through each node. -/
theorem eval_evaluationForm_eq_zero_iff (v : ℕ) (a : I → K)
    (ha : Function.Injective a) (N : Finset I) (hcard : N.card = v) (i : I) :
    eval (nodeVector v a N) (evaluationForm v (a i)) = 0 ↔ i ∈ N := by
  rw [eval_evaluationForm_nodeVector v a N hcard]
  constructor
  · intro hzero
    by_contra hnot
    apply (prod_ne_zero_iff.mpr ?_) hzero
    intro j hj
    exact sub_ne_zero.mpr (ha.ne (ne_of_mem_of_not_mem hj hnot).symm)
  · intro hi
    exact prod_eq_zero hi (sub_self _)

/-- Evaluation of one graded piece at every node supported on the selected
hyperplanes. -/
def evaluateForms (v : ℕ) (a : I → K) (S : Finset I) :
    Forms K (v + 1) (S.card - v) →ₗ[K] (S.powersetCard v → K) :=
  LinearMap.pi (fun N => (MvPolynomial.aeval (nodeVector v a N.1)).toLinearMap.comp
    (Forms K (v + 1) (S.card - v)).subtype)

theorem evaluateForms_surjective (v : ℕ) (a : I → K) (S : Finset I)
    (ha : Function.Injective a) : Function.Surjective (evaluateForms v a S) := by
  intro values
  let L (i : I) := evaluationForm v (a i)
  let N (j : S.powersetCard v) := j.val
  let x (j : S.powersetCard v) := nodeVector v a (N j)
  have hN (j : S.powersetCard v) : N j ⊆ S := (mem_powersetCard.mp j.2).1
  have hcard (j : S.powersetCard v) : (N j).card = v := (mem_powersetCard.mp j.2).2
  refine ⟨⟨interpolant L S N x values, ?_⟩, ?_⟩
  · exact interpolant_isHomogeneous L S N x values v
      (fun i => evaluationForm_isHomogeneous v (a i)) hN hcard
  · funext j
    change eval (x j) (interpolant L S N x values) = values j
    exact eval_interpolant L S N x values v hN hcard Subtype.val_injective
      (fun j i _ => eval_evaluationForm_eq_zero_iff v a ha (N j) (hcard j) i) j

/-- When nodes exist, evaluation identifies the homogeneous piece with all
the node values. This also gives the uniqueness needed for prescribed plane
outputs in the even alternating specialization. -/
def evaluateFormsEquiv (v : ℕ) (a : I → K) (S : Finset I)
    (hv : v ≤ S.card) (ha : Function.Injective a) :
    Forms K (v + 1) (S.card - v) ≃ₗ[K] (S.powersetCard v → K) := by
  letI : Module.Finite K (Forms K (v + 1) (S.card - v)) :=
    Module.Finite.of_basis (formsBasis K (v + 1) (S.card - v))
  have hdim : Module.finrank K (Forms K (v + 1) (S.card - v)) =
      Module.finrank K (S.powersetCard v → K) := by
    rw [Module.finrank_eq_card_basis (formsBasis K (v + 1) (S.card - v)),
      Sym.card_sym_eq_choose, Module.finrank_fintype_fun_eq_card, Fintype.card_coe,
      card_powersetCard, Fintype.card_fin]
    rw [show v + 1 + (S.card - v) - 1 = S.card by omega, Nat.choose_symm hv]
  have hsurj := evaluateForms_surjective v a S ha
  exact LinearEquiv.ofBijective (evaluateForms v a S)
    ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mpr hsurj, hsurj⟩

/-- Simultaneous cofactor interpolation for columns that vanish on prescribed
hyperplanes. A column needs independent cofactor values only at the nodes
where it survives. Surjectivity at each node then gives simultaneous outputs. -/
theorem cofactor_interpolation {C : Type*} [Fintype C] {V : J → Type*}
    [∀ j, AddCommGroup (V j)] [∀ j, Module K (V j)]
    (L : I → MvPolynomial σ K) (S : Finset I) (N : J → Finset I)
    (x : J → σ → K) (v : ℕ) (excluded : C → Finset I) (col : (j : J) → C → V j)
    (hL : ∀ i, (L i).IsHomogeneous 1) (hcard : ∀ j, (N j).card = v)
    (hNinj : Function.Injective N)
    (hx : ∀ j i, i ∈ S → (eval (x j) (L i) = 0 ↔ i ∈ N j))
    (hzero : ∀ j c, ¬N j ⊆ S \ excluded c → col j c = 0)
    (hspan : ∀ j (w : V j), ∃ a : C → K, (∑ c, a c • col j c) = w)
    (values : (j : J) → V j) :
    ∃ f : C → MvPolynomial σ K,
      (∀ c, (f c).IsHomogeneous ((S \ excluded c).card - v)) ∧
      (∀ c, (S \ excluded c).card < v → f c = 0) ∧
      ∀ j, (∑ c, eval (x j) (f c) • col j c) = values j := by
  classical
  choose a ha using fun j => hspan j (values j)
  let Surviving (c : C) := {j : J // N j ⊆ S \ excluded c}
  let f (c : C) : MvPolynomial σ K :=
    interpolant L (S \ excluded c) (fun j : Surviving c => N j.1)
      (fun j => x j.1) (fun j => a j.1 c)
  refine ⟨f, ?_, ?_, ?_⟩
  · intro c
    exact interpolant_isHomogeneous L (S \ excluded c) (fun j : Surviving c => N j.1)
      (fun j => x j.1) (fun j => a j.1 c) v hL (fun j => j.2) (fun j => hcard j.1)
  · intro c hc
    exact interpolant_eq_zero_of_card_lt L (S \ excluded c) (fun j : Surviving c => N j.1)
      (fun j => x j.1) (fun j => a j.1 c) v (fun j => j.2) (fun j => hcard j.1) hc
  · intro j
    rw [← ha j]
    apply sum_congr rfl
    intro c _
    by_cases h : N j ⊆ S \ excluded c
    · have heval : eval (x j) (f c) = a j c :=
        eval_interpolant L (S \ excluded c) (fun j' : Surviving c => N j'.1)
          (fun j' => x j'.1) (fun j' => a j'.1 c) v (fun j' => j'.2)
          (fun j' => hcard j'.1) (hNinj.comp Subtype.val_injective)
          (fun j' i hi => hx j'.1 i (mem_sdiff.mp hi).1) ⟨j, h⟩
      rw [heval]
    · rw [hzero j c h, smul_zero, smul_zero]

end FrobergFourMixed.StarInterpolation

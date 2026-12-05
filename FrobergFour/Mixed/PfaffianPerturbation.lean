module

public import FrobergFour.Mixed.KoszulPairBridge
public import FrobergFour.Mixed.PfaffianResidueRank

/-! The point-evaluation factorization of the first variation in Appendix B.1. -/

@[expose] public section

noncomputable section

open scoped BigOperators

namespace FrobergFour.Mixed

open FrobergFourMixed MvPolynomial Module

variable {K E : Type*} [Field K] [Field E] [Algebra K E] {n r : ℕ} {d : Fin r → ℕ}

/-- Evaluation of homogeneous forms in the field of a point chart. -/
def chartFormEvaluation (A : Poly K n →ₐ[K] E) (v : ℕ) : Forms K n v →ₗ[K] E :=
  A.toLinearMap.comp (Forms K n v).subtype

@[simp] theorem chartFormEvaluation_apply (A : Poly K n →ₐ[K] E) (v : ℕ) (q : Forms K n v) :
    chartFormEvaluation A v q = A q.val := rfl

/-- The composite of coefficient evaluation with the actual degreewise
relation space. -/
def chartRelationEvaluation (A : Poly K n →ₐ[K] E)
    (f : (i : Fin r) → Forms K n (d i)) (t : ℕ) :
    (multiplication f t).ker →ₗ[K] (Fin r → E) :=
  LinearMap.pi (fun i => A.toLinearMap.comp
    ((Multipliers K n (d i) t).subtype.comp (LinearMap.proj i))) |>.comp (multiplication f t).ker.subtype

@[simp] theorem chartRelationEvaluation_apply (A : Poly K n →ₐ[K] E)
    (f : (i : Fin r) → Forms K n (d i)) (t : ℕ) (x : (multiplication f t).ker) (i : Fin r) :
    chartRelationEvaluation A f t x i = A (x.val i).val := rfl

/-- The point values of genuine relations, denoted `U` in Appendix B.1. -/
abbrev ChartRelationImage (A : Poly K n →ₐ[K] E)
    (f : (i : Fin r) → Forms K n (d i)) (t : ℕ) : Submodule K (Fin r → E) :=
  (chartRelationEvaluation A f t).range

/-- Evaluation of the cokernel of the degreewise multiplication. Its
injectivity is exactly the comparison of the old ideal piece and the
point-evaluation kernel. -/
def chartCokernelEvaluation (A : Poly K n →ₐ[K] E)
    (f : (i : Fin r) → Forms K n (d i)) (t : ℕ)
    (hker : (chartFormEvaluation A t).ker = (multiplication f t).range) :
    (Forms K n t ⧸ (multiplication f t).range) →ₗ[K] E :=
  (multiplication f t).range.liftQ (chartFormEvaluation A t) hker.ge

@[simp] theorem chartCokernelEvaluation_mk (A : Poly K n →ₐ[K] E)
    (f : (i : Fin r) → Forms K n (d i)) (t : ℕ)
    (hker : (chartFormEvaluation A t).ker = (multiplication f t).range) (q : Forms K n t) :
    chartCokernelEvaluation A f t hker ((multiplication f t).range.mkQ q) = A q.val := rfl

theorem chartCokernelEvaluation_injective (A : Poly K n →ₐ[K] E)
    (f : (i : Fin r) → Forms K n (d i)) (t : ℕ)
    (hker : (chartFormEvaluation A t).ker = (multiplication f t).range) :
    Function.Injective (chartCokernelEvaluation A f t hker) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro q hq
  obtain ⟨p, rfl⟩ := (multiplication f t).range.mkQ_surjective q
  apply (Submodule.Quotient.mk_eq_zero _).mpr
  rw [← hker, LinearMap.mem_ker, chartFormEvaluation_apply]
  exact hq

/-- The point multiplication map on `U` determined by the actual
perturbing forms. -/
def chartVariation (A : Poly K n →ₐ[K] E) (f g : (i : Fin r) → Forms K n (d i)) (t : ℕ) :
    ChartRelationImage A f t →ₗ[K] E :=
  ∑ i, (LinearMap.mul K E (A (g i).val)).comp
    ((LinearMap.proj i).comp (ChartRelationImage A f t).subtype)

@[simp] theorem chartVariation_apply (A : Poly K n →ₐ[K] E)
    (f g : (i : Fin r) → Forms K n (d i)) (t : ℕ) (x : ChartRelationImage A f t) :
    chartVariation A f g t x = ∑ i, A (g i).val * x.val i := by
  simp [chartVariation]

/-- The first variation followed by evaluation factors through the point
values of the old relations. -/
theorem chartVariation_firstOrder (A : Poly K n →ₐ[K] E)
    (f g : (i : Fin r) → Forms K n (d i)) (t : ℕ)
    (hker : (chartFormEvaluation A t).ker = (multiplication f t).range)
    (x : (multiplication f t).ker) :
    chartCokernelEvaluation A f t hker (firstOrderMap (multiplication f t) (multiplication g t) x) =
      chartVariation A f g t ⟨chartRelationEvaluation A f t x, LinearMap.mem_range_self _ x⟩ := by
  rw [show firstOrderMap (multiplication f t) (multiplication g t) x =
    (multiplication f t).range.mkQ (multiplication g t x.val) from rfl, chartCokernelEvaluation_mk,
    chartVariation_apply, multiplication_val, map_sum]
  simp [map_mul]

/-- The two maximal-rank alternatives on the point field give quotient
vanishing or first Koszul homology vanishing for the actual generic list. -/
theorem generic_vanish_of_chartVariation [CharZero K] (A : Poly K n →ₐ[K] E)
    (f g : (i : Fin r) → Forms K n (d i)) (t : ℕ)
    (hker : (chartFormEvaluation A t).ker = (multiplication f t).range)
    (hrel : (chartRelationEvaluation A f t).ker ≤
      (koszulBoundary f t).range.comap (multiplication f t).ker.subtype)
    (hmax : Function.Injective (chartVariation A f g t) ∨
      Function.Surjective (chartVariation A f g t)) :
    genericHilbertFunction n d t = 0 ∨ genericFirstKoszulHomology n d t = 0 := by
  rcases hmax with hinj | hsurj
  · right
    apply genericFirstKoszulHomology_zero_of_firstOrder_ker_le_pair f g t
    intro x hx
    apply hrel
    have h0 := chartVariation_firstOrder A f g t hker x
    rw [LinearMap.mem_ker.mp hx, map_zero] at h0
    have hvec := hinj (h0.symm.trans (map_zero (chartVariation A f g t)).symm)
    exact LinearMap.mem_ker.mpr (congrArg Subtype.val hvec)
  · left
    apply genericHilbertFunction_zero_of_firstOrder_surjective f g t
    intro x
    obtain ⟨u, hu⟩ := hsurj (chartCokernelEvaluation A f t hker x)
    obtain ⟨y, hy⟩ := u.property
    refine ⟨y, chartCokernelEvaluation_injective A f t hker ?_⟩
    rw [chartVariation_firstOrder]
    exact (congrArg (chartVariation A f g t) (Subtype.ext hy)).trans hu

/-- The point value of one independent coefficient direction. -/
def chartCoefficient (A : Poly K n →ₐ[K] E) (d : Fin r → ℕ) (p : CoefficientIndex n d) : E :=
  A ((formsBasis K n (d p.1) p.2).val)

/-- The independent directions of equation `i` span its entire evaluation
space. No restriction is put on which coefficients can vary. -/
theorem chartCoefficient_span (A : Poly K n →ₐ[K] E) (d : Fin r → ℕ) (i : Fin r) :
    (chartFormEvaluation A (d i)).range =
      Submodule.span K (chartCoefficient A d '' {p | p.1 = i}) := by
  rw [← Submodule.map_top, ← (formsBasis K n (d i)).span_eq, Submodule.map_span]
  congr 1
  ext z
  constructor
  · rintro ⟨_, ⟨m, rfl⟩, rfl⟩
    exact ⟨⟨i, m⟩, rfl, rfl⟩
  · rintro ⟨⟨j, m⟩, hj, rfl⟩
    change j = i at hj
    subst j
    exact ⟨formsBasis K n (d i) m, ⟨m, rfl⟩, rfl⟩

theorem chartEvaluation_coefficientForms (A : Poly K n →ₐ[K] E) (d : Fin r → ℕ)
    (a : CoefficientIndex n d → K) (i : Fin r) :
    A (coefficientForms K n d a i).val = ∑ m, a ⟨i, m⟩ • chartCoefficient A d ⟨i, m⟩ := by
  classical
  change chartFormEvaluation A (d i) (coefficientForms K n d a i) = _
  simp [coefficientForms, Basis.equivFun_symm_apply, chartCoefficient]

theorem chartVariation_coefficientForms (A : Poly K n →ₐ[K] E)
    (f : (i : Fin r) → Forms K n (d i)) (a : CoefficientIndex n d → K) (t : ℕ) :
    chartVariation A f (coefficientForms K n d a) t =
      ((specializedPointMultiplication Sigma.fst (chartCoefficient A d) a).restrictScalars K).comp
        (ChartRelationImage A f t).subtype := by
  classical
  apply LinearMap.ext
  intro x
  rw [chartVariation_apply]
  simp [chartEvaluation_coefficientForms, specializedPointMultiplication, Fintype.sum_sigma, Finset.sum_mul]

/-- A normalized chart linear form gives the element one in every
homogeneous evaluation space. -/
theorem one_mem_chartFormEvaluation (A : Poly K n →ₐ[K] E)
    (l : Forms K n 1) (hl : A l.val = 1) (v : ℕ) : 1 ∈ (chartFormEvaluation A v).range := by
  refine ⟨⟨l.val ^ v, ?_⟩, ?_⟩
  · change IsHomogeneous (l.val ^ v) v
    simpa only [Nat.mul_one, Nat.one_mul] using l.property.pow v
  · simp [hl]

/-- The evaluated linear forms generate the chart field whenever the chart
evaluation map is onto. -/
theorem adjoin_chartLinearForms_eq_top (A : Poly K n →ₐ[K] E) (hA : Function.Surjective A) :
    Algebra.adjoin K ((chartFormEvaluation A 1).range : Set E) = ⊤ := by
  let B := Algebra.adjoin K ((chartFormEvaluation A 1).range : Set E)
  have hX (i : Fin n) : A (X i) ∈ B := Algebra.subset_adjoin
    (show A (X i) ∈ (chartFormEvaluation A 1).range from ⟨⟨X i, isHomogeneous_X K i⟩, rfl⟩)
  have hPoly (p : Poly K n) : A p ∈ B := by
    induction p using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => simpa only [map_add] using B.add_mem hp hq
    | mul_X p i hp => simpa only [map_mul] using B.mul_mem hp (hX i)
  apply eq_top_iff.mpr
  intro z _
  obtain ⟨p, rfl⟩ := hA z
  exact hPoly p

theorem chartFormEvaluation_ker_eq_range (A : Poly K n →ₐ[K] E)
    (f : (i : Fin r) → Forms K n (d i)) (t : ℕ)
    (h : ∀ p : Forms K n t, A p.val = 0 ↔ p.val ∈ degreeIdeal K n d f) :
    (chartFormEvaluation A t).ker = (multiplication f t).range := by
  rw [range_multiplication_eq_ker]
  ext p
  rw [LinearMap.mem_ker, LinearMap.mem_ker, chartFormEvaluation_apply]
  change A p.val = 0 ↔ Ideal.Quotient.mk (degreeIdeal K n d f) p.val = 0
  rw [Ideal.Quotient.eq_zero_iff_mem]
  exact h p

/-- The subspace `W` cut out by the conormal relations and the degreewise
residue orthogonality conditions. -/
abbrev ChartResidueSubspace (A : Poly K n →ₐ[K] E) (d : Fin r → ℕ)
    (H : Submodule E (Fin r → E)) (ρ : E →ₗ[K] K) : Submodule K (Fin r → E) :=
  H.restrictScalars K ⊓ Submodule.pi Set.univ
    (fun i => residueOrthogonal ρ (chartFormEvaluation A (d i)).range)

/-- Independent perturbations of all homogeneous coefficients give one of the
two required generic vanishings. The subspace and kernel inputs are the
conormal and relation calculations of Appendix B.1. -/
theorem generic_vanish_of_conormal [CharZero K] [FiniteDimensional K E]
    (A : Poly K n →ₐ[K] E) (l : Forms K n 1) (hl : A l.val = 1)
    (f : (i : Fin r) → Forms K n (d i)) (t : ℕ)
    (hfull : Function.Surjective (chartFormEvaluation A t))
    (hker : (chartFormEvaluation A t).ker = (multiplication f t).range)
    (hrel : (chartRelationEvaluation A f t).ker ≤
      (koszulBoundary f t).range.comap (multiplication f t).ker.subtype)
    (H : Submodule E (Fin r → E)) (ρ : E →ₗ[K] K) (hρ : ρ ≠ 0)
    (hUH : ChartRelationImage A f t ≤ H.restrictScalars K)
    (hWU : ChartResidueSubspace A d H ρ ≤ ChartRelationImage A f t)
    (hGW : ∀ a ∈ (chartFormEvaluation A 1).range,
      ∀ w ∈ ChartResidueSubspace A d H ρ, a • w ∈ ChartRelationImage A f t) :
    genericHilbertFunction n d t = 0 ∨ genericFirstKoszulHomology n d t = 0 := by
  let : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  have hA : Function.Surjective A := fun z => by
    obtain ⟨p, hp⟩ := hfull z
    exact ⟨p.val, hp⟩
  obtain ⟨a, ha⟩ := exists_specializedPointMultiplication_conormal_maximalRank
    (ChartRelationImage A f t) H hUH (fun i => (chartFormEvaluation A (d i)).range)
    ρ hρ (fun i => one_mem_chartFormEvaluation A l hl (d i))
    ((chartFormEvaluation A 1).range : Set E) (adjoin_chartLinearForms_eq_top A hA)
    hWU hGW Sigma.fst (chartCoefficient A d) (fun i => (chartCoefficient_span A d i).le)
  apply generic_vanish_of_chartVariation A f (coefficientForms K n d a) t hker hrel
  rwa [chartVariation_coefficientForms]

end FrobergFour.Mixed

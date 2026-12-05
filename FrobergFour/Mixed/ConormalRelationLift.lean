module

public import FrobergFour.Mixed.PfaffianGeometryRetained
public import FrobergFour.Mixed.PfaffianPerturbation
public import FrobergFour.Mixed.PfaffianResidueRank

/-! # Lifting residue-orthogonal conormal relations

The low-degree square of the point ideal factors through its retained
generators. This permits a correction by elements of the point ideal without
changing any evaluated cofactor.
-/

@[expose] public section

noncomputable section

namespace FrobergFour.Mixed

open FrobergFourMixed MvPolynomial
open scoped BigOperators Classical Pointwise

attribute [local instance] MvPolynomial.gradedAlgebra

variable {k E : Type*} [Field k] [Field E] [Algebra k E]
variable {n r : ℕ} {d : Fin r → ℕ}

/-- In a homogeneous degree, a product of the retained ideal by `Q` has
retained-generator cofactors that themselves belong to `Q`. -/
theorem exists_retained_homogeneous_correction
    (f : (i : Fin r) → Forms k n (d i)) (T : Set (Fin r))
    (Q : Ideal (Poly k n)) (hQ : Q.IsHomogeneous (Forms k n)) (s : ℕ)
    (p : Forms k n s) (hp : p.val ∈ retainedIdeal f T * Q) :
    ∃ a : (i : Fin r) → Multipliers k n (d i) s,
      multiplication f s a = p ∧ ∀ i, (a i).val ∈ Q := by
  let _ : Fintype T := Fintype.ofFinite T
  rw [mul_comm] at hp
  change p.val ∈ Q • Submodule.span (Poly k n) (Set.range (fun i : T => (f i.val).val)) at hp
  obtain ⟨a, ha, hsum⟩ := (Submodule.mem_ideal_smul_span_iff_exists_sum Q
    (fun i : T => (f i.val).val) p.val).mp hp
  have hsum' : (∑ i : T, a i * (f i.val).val) = p.val := by
    rw [Finsupp.sum_fintype] at hsum
    · exact hsum
    · intro i
      exact zero_smul _ _
  let c (i : T) : (j : Fin r) → Multipliers k n (d j) s :=
    Pi.single i.val (projectMultiplier (d i.val) s (a i))
  refine ⟨∑ i : T, c i, ?_, ?_⟩
  · rw [map_sum]
    apply Subtype.ext
    rw [Submodule.coe_sum]
    have hproj := congrArg (homogeneousComponent s) hsum'
    rw [map_sum, homogeneousComponent_eq_self p.property] at hproj
    rw [← hproj]
    apply Finset.sum_congr rfl
    intro i _
    rw [multiplication_val, Finset.sum_eq_single i.val]
    · simp only [c, Pi.single_eq_same, mul_comm (a i), homogeneousComponent_mul_project]
    · intro j _ hj
      simp [c, Pi.single_eq_of_ne hj]
    · simp
  · intro j
    rw [Finset.sum_apply, Submodule.coe_sum]
    apply Ideal.sum_mem
    intro i _
    by_cases hji : j = i.val
    · subst j
      rw [show c i i.val = projectMultiplier (d i.val) s (a i) by simp [c]]
      unfold projectMultiplier
      dsimp only
      split_ifs
      · exact homogeneousComponent_mem_of_mem hQ (ha i) _
      · exact Q.zero_mem
    · simp [c, Pi.single_eq_of_ne hji]

private def multiplyCofactor {e s u : ℕ} (z : Forms k n u) (x : Multipliers k n e s) :
    Multipliers k n e (s + u) :=
  ⟨z.val * x.val, by
    by_cases h : e ≤ s
    · have h' : e ≤ s + u := h.trans (Nat.le_add_right _ _)
      have hx : x.val ∈ Forms k n (s - e) := by simpa only [Multipliers, ite_eq_left h] using x.property
      rw [Multipliers, ite_eq_left h']
      change (z.val * x.val).IsHomogeneous (s + u - e)
      have hp := z.property.mul (show x.val.IsHomogeneous (s - e) from hx)
      rwa [show u + (s - e) = s + u - e by omega] at hp
    · have hx : x.val = 0 := by simpa only [Multipliers, ite_eq_right h, Submodule.mem_bot] using x.property
      simp [hx]⟩

/-- Multiplying all cofactors by a fixed homogeneous form raises the relation
degree and multiplies its chart values by the value of that form. -/
theorem smul_mem_chartRelationImage_add (A : Poly k n →ₐ[k] E)
    (f : (i : Fin r) → Forms k n (d i)) (s u : ℕ) (z : Forms k n u)
    {w : Fin r → E} (hw : w ∈ ChartRelationImage A f s) :
    A z.val • w ∈ ChartRelationImage A f (s + u) := by
  obtain ⟨x, rfl⟩ := hw
  let y (i : Fin r) := multiplyCofactor z (x.val i)
  have hy : y ∈ (multiplication f (s + u)).ker := by
    apply LinearMap.mem_ker.mpr
    apply Subtype.ext
    rw [multiplication_val]
    have hx : ∑ i, (f i).val * (x.val i).val = 0 := by
      have h := congrArg Subtype.val (LinearMap.mem_ker.mp x.property)
      simpa only [multiplication_val, Submodule.coe_zero] using h
    change (∑ i, (f i).val * (z.val * (x.val i).val)) = 0
    simp_rw [mul_left_comm (f _).val z.val, ← Finset.mul_sum, hx, mul_zero]
  refine ⟨⟨y, hy⟩, ?_⟩
  funext i
  simp only [chartRelationEvaluation_apply, Pi.smul_apply, smul_eq_mul]
  exact map_mul A z.val (x.val i).val

/-- Orthogonality puts the conormal tuple in the low-degree cofactor
spaces. A square-ideal correction therefore gives an actual relation. -/
theorem conormal_residue_le_chartRelationImage
    (A : Poly k n →ₐ[k] E) (f : (i : Fin r) → Forms k n (d i)) (T : Set (Fin r))
    (Q : Ideal (Poly k n)) (hQ : Q.IsHomogeneous (Forms k n))
    (hAQ : ∀ p ∈ Q, A p = 0) (s : ℕ) (H : Submodule E (Fin r → E))
    (ρ : E →ₗ[k] k)
    (hOrth : ∀ i, residueOrthogonal ρ (chartFormEvaluation A (d i)).range =
      (A.toLinearMap.comp (Multipliers k n (d i) s).subtype).range)
    (hSquare : ∀ x : (i : Fin r) → Multipliers k n (d i) s,
      (fun i => A (x i).val) ∈ H → (multiplication f s x).val ∈ Q ^ 2)
    (hLow : ∀ p : Forms k n s, p.val ∈ Q ^ 2 → p.val ∈ retainedIdeal f T * Q) :
    H.restrictScalars k ⊓ Submodule.pi Set.univ (fun i =>
      residueOrthogonal ρ (chartFormEvaluation A (d i)).range) ≤ ChartRelationImage A f s := by
  intro w hw
  have hLift (i : Fin r) : ∃ p : Multipliers k n (d i) s, A p.val = w i := by
    have hp := Submodule.mem_pi.mp hw.2 i (Set.mem_univ _)
    rw [hOrth] at hp
    exact hp
  choose x hx using hLift
  have hcof : (fun i => A (x i).val) = w := funext hx
  have hp := hLow (multiplication f s x) (hSquare x (hcof ▸ hw.1))
  obtain ⟨a, ha, haQ⟩ := exists_retained_homogeneous_correction f T Q hQ s _ hp
  have hy : x - a ∈ (multiplication f s).ker := by
    rw [LinearMap.mem_ker, map_sub, ha, sub_self]
  refine ⟨⟨x - a, hy⟩, ?_⟩
  funext i
  rw [chartRelationEvaluation_apply]
  change A ((x i).val - (a i).val) = w i
  rw [map_sub, hAQ _ (haQ i), sub_zero, hx]

/-- At any higher tested degree there is room to multiply a lifted conormal
relation by a linear form. The marked coordinate has value one and fills any
remaining degree without changing the point values. -/
theorem conormal_residue_lift_stability
    (A : Poly k n →ₐ[k] E) (f : (i : Fin r) → Forms k n (d i))
    (H : Submodule E (Fin r → E)) (ρ : E →ₗ[k] k) (s t : ℕ) (hst : s < t)
    (L : Forms k n 1) (hL : A L.val = 1)
    (hW : ChartResidueSubspace A d H ρ ≤ ChartRelationImage A f s) :
    ChartResidueSubspace A d H ρ ≤ ChartRelationImage A f t ∧
      ∀ a ∈ (chartFormEvaluation A 1).range, ∀ w ∈ ChartResidueSubspace A d H ρ,
        a • w ∈ ChartRelationImage A f t := by
  have lift {u : ℕ} (hu : u ≤ t) {w : Fin r → E}
      (hw : w ∈ ChartRelationImage A f u) : w ∈ ChartRelationImage A f t := by
    let z : Forms k n (t - u) := ⟨L.val ^ (t - u), by simpa using L.property.pow (t - u)⟩
    have hz : A z.val = 1 := by simp [z, hL]
    have h := smul_mem_chartRelationImage_add A f u (t - u) z hw
    rwa [hz, one_smul, Nat.add_sub_of_le hu] at h
  refine ⟨fun w hw => lift hst.le (hW hw), ?_⟩
  rintro _ ⟨z, rfl⟩ w hw
  have h := smul_mem_chartRelationImage_add A f s 1 z (hW hw)
  exact lift (by omega : s + 1 ≤ t) h

end FrobergFour.Mixed

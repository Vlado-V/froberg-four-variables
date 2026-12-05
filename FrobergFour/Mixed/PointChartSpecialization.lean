module

public import FrobergFour.Mixed.GenericPointMultiplication
public import FrobergFour.Mixed.HighDegree

/-! # Lift the point-field multiplication result to homogeneous forms -/

@[expose] public section

noncomputable section

namespace FrobergFour.Mixed

open FrobergFourMixed Module
open scoped BigOperators Classical

variable {k E : Type*} [Field k] [Field E] [Algebra k E]
variable {ι σ : Type*} [Fintype ι] [Fintype σ] {n r : ℕ}

private def specializedCoefficient (index : σ → ι) (coefficient : σ → E) (a : σ → k)
    (i : ι) : E := ∑ p, if index p = i then a p • coefficient p else 0

omit [Fintype ι] in
private theorem specializedCoefficient_mem (X : ι → Submodule k E)
    (index : σ → ι) (coefficient : σ → E) (a : σ → k)
    (hcoeff : ∀ p, coefficient p ∈ X (index p)) (i : ι) :
    specializedCoefficient index coefficient a i ∈ X i := by
  apply Submodule.sum_mem
  intro p _
  split_ifs with h
  · rw [← h]
    exact (X (index p)).smul_mem _ (hcoeff p)
  · exact (X i).zero_mem

private theorem specializedPointMultiplication_eq_sum (index : σ → ι) (coefficient : σ → E)
    (a : σ → k) (x : ι → E) :
    specializedPointMultiplication index coefficient a x =
      ∑ i, specializedCoefficient index coefficient a i * x i := by
  simp only [specializedPointMultiplication, LinearMap.sum_apply, pointCoordinateMul_apply,
    specializedCoefficient, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p _
  rw [Finset.sum_eq_single (index p)]
  · rw [ite_eq_left rfl]
  · intro i _ hi
    simp [Ne.symm hi]
  · simp

private def asMultiplier {d t : ℕ} (h : d ≤ t) (x : Forms k n (t - d)) :
    Multipliers k n d t := ⟨x.val, by simpa only [Multipliers, ite_eq_left h] using x.property⟩

private def asForm {d t : ℕ} (h : d ≤ t) (x : Multipliers k n d t) :
    Forms k n (t - d) := ⟨x.val, by simpa only [Multipliers, ite_eq_left h] using x.property⟩

/-- Each evaluation comes from a homogeneous chart. A rank-maximizing tuple
in its fixed point field lifts to actual forms with the corresponding
degreewise quotient dimension. -/
theorem exists_hilbertFunction_specialization_on_point_chart
    [Infinite k] [FiniteDimensional k E]
    (d₀ : Fin r → ℕ) (f₀ : (i : Fin r) → Forms k n (d₀ i))
    (d : ι → ℕ) (t s : ℕ) (hst : s ≤ t) (hdt : ∀ i, d i ≤ t)
    (G : ℤ → Submodule k E) (hmono : Monotone G) (hone : 1 ∈ G 0)
    (hmul : ∀ v w : ℤ, ∀ x ∈ G v, ∀ y ∈ G w, x * y ∈ G (v + w))
    (hgen : Algebra.adjoin k (G 1 : Set E) = ⊤)
    (ρ : E →ₗ[k] k) (hρ : ρ ≠ 0)
    (horth : ∀ v : ℕ, residueOrthogonal ρ (G v) = G ((s : ℤ) - 1 - v))
    (evaluation : ∀ v : ℕ, Forms k n v →ₗ[k] E)
    (heval : ∀ v : ℕ, (evaluation v).range = G v)
    (heval_mul : ∀ {v w : ℕ} (f : Forms k n v) (g : Forms k n w),
      evaluation (v + w) ⟨f.val * g.val, f.property.mul g.property⟩ = evaluation v f * evaluation w g)
    (htop : G t = ⊤)
    (hker : (evaluation t).ker = (formToRingQuotient k n (degreeIdeal k n d₀ f₀) t).ker)
    (index : σ → ι) (coefficient : σ → E)
    (hspan : ∀ i, G (d i) = Submodule.span k (coefficient '' {p | index p = i})) :
    ∃ f : (i : ι) → Forms k n (d i),
      hilbertFunction k n (degreeIdeal k n d₀ f₀ ⊔ Ideal.span (Set.range (fun i => (f i).val))) t =
        finrank k E - ∑ i, finrank k (G ((t : ℤ) - d i)) := by
  have hcoeff (p : σ) : coefficient p ∈ G (d (index p)) := by
    rw [hspan]
    exact Submodule.subset_span ⟨p, rfl, rfl⟩
  obtain ⟨a, ha⟩ := exists_finrank_cokernel_specializedPointMultiplication_of_filtration
    G hmono hone hmul hgen ρ hρ (s : ℤ) (t : ℤ) (by exact_mod_cast hst) horth d index coefficient hspan
  let c := specializedCoefficient index coefficient a
  have hcv (i : ι) : c i ∈ (evaluation (d i)).range := by
    rw [heval]
    exact specializedCoefficient_mem (fun j => G (d j)) index coefficient a hcoeff i
  choose f hf using hcv
  refine ⟨f, ?_⟩
  let U := Submodule.pi Set.univ (fun i => G ((t : ℤ) - d i))
  let Lf : U →ₗ[k] E := ((specializedPointMultiplication index coefficient a).restrictScalars k).comp U.subtype
  let X : Submodule k (Forms k n t) := ⨆ i, (multiplyForm (t := t) (f i)).range
  have heval_cf (i : ι) (y : Forms k n (t - d i)) :
      evaluation t (multiplyForm (t := t) (f i) (asMultiplier (hdt i) y)) =
        c i * evaluation (t - d i) y := by
    rw [← hf i]
    have hprod (u : ℕ) (hu : d i + (t - d i) = u) (z : Forms k n u)
        (hz : z.val = (f i).val * y.val) :
        evaluation u z = evaluation (d i) (f i) * evaluation (t - d i) y := by
      subst u
      have heq : z = ⟨(f i).val * y.val, (f i).property.mul y.property⟩ := Subtype.ext hz
      rw [heq, heval_mul]
    exact hprod t (Nat.add_sub_of_le (hdt i)) _ rfl
  have hcof_eval (i : ι) : (evaluation (t - d i)).range = G ((t : ℤ) - d i) := by
    rw [heval, Int.ofNat_sub (hdt i)]
  have hmap : X.map (evaluation t) = Lf.range := by
    apply le_antisymm
    · rw [show X = ⨆ i, (multiplyForm (t := t) (f i)).range from rfl, Submodule.map_iSup]
      apply iSup_le
      intro i _ hi
      obtain ⟨_, ⟨w, rfl⟩, rfl⟩ := hi
      let y := asForm (hdt i) w
      let z : ι → E := Pi.single i (evaluation (t - d i) y)
      have hz : z ∈ U := by
        apply Submodule.mem_pi.mpr
        intro j _
        by_cases h : j = i
        · subst j
          change (Pi.single i (evaluation (t - d i) y) : ι → E) i ∈ G ((t : ℤ) - d i)
          rw [Pi.single_eq_same, ← hcof_eval]
          exact ⟨y, rfl⟩
        · change (Pi.single i (evaluation (t - d i) y) : ι → E) j ∈ G ((t : ℤ) - d j)
          rw [Pi.single_eq_of_ne h]
          exact (G ((t : ℤ) - d j)).zero_mem
      refine ⟨⟨z, hz⟩, ?_⟩
      change specializedPointMultiplication index coefficient a z = _
      rw [specializedPointMultiplication_eq_sum, Finset.sum_eq_single i]
      · have hwy : asMultiplier (hdt i) y = w := Subtype.ext rfl
        rw [← hwy]
        simpa [z, c] using (heval_cf i y).symm
      · intro j _ hj
        simp [z, hj]
      · simp
    · rintro _ ⟨z, rfl⟩
      have hz (i : ι) : z.val i ∈ (evaluation (t - d i)).range := by
        rw [hcof_eval]
        exact Submodule.mem_pi.mp z.property i (Set.mem_univ _)
      choose w hw using hz
      change specializedPointMultiplication index coefficient a z.val ∈ X.map (evaluation t)
      rw [specializedPointMultiplication_eq_sum]
      apply Submodule.sum_mem
      intro i _
      refine ⟨multiplyForm (f i) (asMultiplier (hdt i) (w i)), ?_, ?_⟩
      · exact Submodule.mem_iSup_of_mem i ⟨_, rfl⟩
      · rw [heval_cf, hw]
  let I := degreeIdeal k n d₀ f₀ ⊔ Ideal.span (Set.range (fun i => (f i).val))
  let F : (i : Fin r ⊕ ι) → Forms k n (Sum.elim d₀ d i) :=
    fun i => Sum.rec f₀ f i
  have hI : Ideal.span (Set.range (fun i => (F i).val)) = I := by
    have hF : (fun i => (F i).val) = Sum.elim (fun i => (f₀ i).val) (fun i => (f i).val) := by
      funext i
      cases i <;> rfl
    rw [hF, Set.Sum.elim_range, Ideal.span_union]
    rfl
  have hK : (formToRingQuotient k n I t).ker = (evaluation t).ker ⊔ X := by
    rw [← hI, ker_formToRingQuotient_span_range, iSup_sum, hker]
    change (⨆ i, (multiplyForm (t := t) (f₀ i)).range) ⊔ X =
      (formToRingQuotient k n (Ideal.span (Set.range (fun i => (f₀ i).val))) t).ker ⊔ X
    rw [ker_formToRingQuotient_span_range]
  let q := Lf.range.mkQ.comp (evaluation t)
  have hsurj : Function.Surjective q :=
    Lf.range.mkQ_surjective.comp (LinearMap.range_eq_top.mp ((heval t).trans htop))
  have hk : q.ker = (formToRingQuotient k n I t).ker := by
    rw [LinearMap.ker_comp, Submodule.ker_mkQ, ← hmap, Submodule.comap_map_eq, hK, sup_comm]
  have hdim := q.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, hk] at hdim
  have hHilb := (formToRingQuotient k n I t).finrank_range_add_finrank_ker
  have heq := Nat.add_right_cancel (hHilb.trans hdim.symm)
  exact heq.trans ha

end FrobergFour.Mixed

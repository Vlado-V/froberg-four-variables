module

public import FrobergFour.Mixed.CurveFirstAnnihilator
public import FrobergFour.Mixed.CurveSingleWitness
public import FrobergFour.Mixed.OneAnnihilatorIncidence
import Lean.Elab.Tactic.Omega

/-! In the ordinary plane case, a first rank loss gives a regular homogeneous
annihilator. The quotient by that annihilator bounds the incidence dimension. -/

@[expose] public section

noncomputable section

namespace FrobergFour.Mixed

open Matrix Module

private theorem singleWitness_nullity_pos {H F m n : Type*} [Field H] [Field F] [Algebra H F]
    [Fintype m] [Fintype n] (M : Matrix m n H) (p : n → F)
    (hn : ∃ i, p i = 1) (hz : (M.map (algebraMap H F)) *ᵥ p = 0) :
    0 < Fintype.card n - M.rank := by
  let N := M.map (algebraMap H F)
  have hrk : N.rank = M.rank := FrobergFourMixed.matrix_rank_map_fieldHom _ _
  have hker : p ∈ N.mulVecLin.ker := LinearMap.mem_ker.mpr hz
  have hp : (⟨p, hker⟩ : N.mulVecLin.ker) ≠ 0 := by
    obtain ⟨i, hi⟩ := hn
    intro h
    have hb := congrArg (fun x : N.mulVecLin.ker => x.val i) h
    exact one_ne_zero (hi.symm.trans hb)
  have hd : 0 < finrank F N.mulVecLin.ker := Module.finrank_pos_iff_exists_ne_zero.mpr ⟨_, hp⟩
  have h := N.mulVecLin.finrank_range_add_finrank_ker
  rw [Module.finrank_fintype_fun_eq_card] at h
  change N.rank + finrank F N.mulVecLin.ker = Fintype.card n at h
  rw [hrk] at h
  omega

variable {F A H : Type*} [Field F] [CommRing A] [Algebra F A] [Field H] [Algebra H F]
  (G : ℕ → Submodule F A) [GradedAlgebra G] (C : GradedMultiplicationCoordinates G H)

set_option maxHeartbeats 1500000 in
/-- Two independently general retained forms exclude every positive defect
through `q` when a first annihilator is regular and has the stated small
quotient. This is the single-regular-element argument of Lemma 5.1. -/
theorem graded_contractions_full_of_regular_quotient [Infinite F] {t q : ℕ}
    (hunit : ∀ x : G 0, x.val ≠ 0 → IsUnit x.val)
    (hregular : ∀ j ≤ q, ∀ Y : G j, Y.val ≠ 0 → Y.val ∈ nonZeroDivisors A)
    (hmono : ∀ (φ : Module.Dual F (G t)), φ ≠ 0 → ∀ {i j : ℕ}, j ≤ t →
      i ≤ j → i ≤ t-j → gradedContractionRank G φ i ≤ gradedContractionRank G φ j)
    (hquot : ∀ j, 0 < j → j ≤ q → ∀ Y : G j, Y.val ∈ nonZeroDivisors A →
      finrank F (quotientGrade G (Ideal.span {Y.val}) t) ≤ finrank F (G (j-1)))
    (d : Fin 2 → ℕ) (hd : ∀ i, d i ≤ t) (hqd : ∀ i, q ≤ d i) (hqc : ∀ i, q ≤ t-d i)
    (g : ∀ i, G (d i)) (hind : AlgebraicIndependent H (retainedGradedCoefficients C d g))
    (φ : Module.Dual F (G t)) (hφ : φ ≠ 0)
    (hann : ∀ i, (g i).val ∈ apolarIdeal (extendGradedFunctional G φ)) :
    ∀ v ≤ q, ∀ x : G v, x.val ∈ apolarIdeal (extendGradedFunctional G φ) → x = 0 := by
  classical
  intro v hv x hx
  by_contra hx₀
  obtain ⟨s, hs, hnorm⟩ := exists_normalized_dual_coordinates C φ hφ
  let ψ := s • φ
  have hψ : ψ ≠ 0 := smul_ne_zero hs hφ
  have hAp : apolarIdeal (extendGradedFunctional G ψ) =
      apolarIdeal (extendGradedFunctional G φ) := apolarIdeal_scaled_graded φ hs
  have (u : ℕ) : FiniteDimensional F (G u) := Module.Finite.of_basis (C.basis u)
  have hqt := (hqd 0).trans (hd 0)
  let B := apolarContraction (extendGradedFunctional G ψ) (G v) (G (t-v))
  have hxB : x ∈ B.ker := by
    apply LinearMap.mem_ker.mpr
    ext z
    exact (mem_apolarIdeal_iff _ _).mp (hAp.symm ▸ hx) z.val
  have hBpos : 0 < finrank F B.ker :=
    Module.finrank_pos_iff_exists_ne_zero.mpr ⟨⟨x, hxB⟩, fun h => hx₀ (congrArg Subtype.val h)⟩
  have hBsum := B.finrank_range_add_finrank_ker
  have hdef : 0 < finrank F (G v) - gradedContractionRank G ψ v := by
    change 0 < finrank F (G v) - finrank F B.range
    omega
  obtain ⟨j, hjq, hj, Y, hY₀, hY, hmin⟩ := first_annihilator_of_positive_defect G ψ hψ
    hunit (fun _ : Fin 1 => v) (fun _ => hv) hqt (by simpa using hdef)
  have hjt : j ≤ t := hjq.trans hqt
  obtain ⟨u, hu, a, ha, hYann⟩ := exists_normalized_graded_witness C ψ Y
    (fun h => hY₀ (congrArg Subtype.val h)) hY
  let Y' := u • Y
  have hY' : Y'.val ≠ 0 := smul_ne_zero hu hY₀
  let p := fun i => ψ (C.basis t i)
  let y := (C.basis j).equivFun Y'
  let TY := C.table j t hjt
  have heq := (gradedWitnessConstraint_mulVec_eq_zero_iff C hjt Y' ψ).mpr hYann
  let M := oneWitnessConstraintMatrix TY y
  have hnull : Fintype.card (Fin (C.dim t)) - M.rank ≤ gradedContractionRank G ψ j := by
    rw [Fintype.card_fin, show M = singleGradedWitnessConstraint C hjt Y' from rfl,
      singleGradedWitnessConstraint_nullity]
    have hprev : gradedContractionRank G ψ (j-1) = finrank F (G (j-1)) := by
      apply finrank_apolarContraction_eq_of_annihilator_trivial G ψ (by omega)
      intro z hz
      exact Subtype.ext (hmin _ (by omega) z.val z.property hz)
    have hhalf : j-1 ≤ t-j := by
      have h₀ := hqd 0
      have h₁ := hqc 0
      have h₂ := hd 0
      omega
    exact (hquot j hj hjq Y' (hregular j hjq Y' hY')).trans
      (hprev.symm.trans_le (hmono ψ hψ hjt (Nat.sub_le j 1) hhalf))
  have hpos : 0 < gradedContractionRank G ψ j := by
    apply (singleWitness_nullity_pos M p hnorm ?_).trans_le hnull
    change (M.map (algebraMap (IntermediateField.adjoin H (Set.range y)) F)) *ᵥ p = 0
    rw [show M = singleGradedWitnessConstraint C hjt Y' from rfl, singleGradedWitnessConstraint_map]
    exact heq
  have hdim := trdeg_one_annihilator_stratum_le_of_rank_witness TY p hnorm y heq hpos hnull
  rw [show (pointConstraintMatrix TY p).rank = gradedContractionRank G ψ j from
    gradedPointConstraint_rank C hjt ψ] at hdim
  have hlow (i : Fin 2) : gradedContractionRank G ψ j ≤ gradedContractionRank G ψ (d i) :=
    hmono ψ hψ (hd i) (hjq.trans (hqd i)) (hjq.trans (hqc i))
  have hret := retained_contractionRank_sum_le_trdeg C d hd g hind ψ (fun i => hAp.symm ▸ hann i) hdim
  change (∑ i, gradedContractionRank G ψ (d i)) ≤
    gradedContractionRank G ψ j + gradedContractionRank G ψ j - 1 at hret
  rw [Fin.sum_univ_two] at hret
  have h₀ := hlow 0
  have h₁ := hlow 1
  omega

end FrobergFour.Mixed

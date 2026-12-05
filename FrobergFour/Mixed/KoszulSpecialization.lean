module

public import FrobergFour.Mixed.GenericFibre
public import FrobergFour.Mixed.TwoDegreeReduction
public import FrobergFour.Mixed.DeformationRank
import Mathlib.Algebra.CharP.Algebra

/-! The universal matrices of the homogeneous Koszul differentials.
Specializing either matrix adjacent to a Koszul term can only lower its
rank, so the homology dimension at the generic point is minimal. -/

@[expose] public section

noncomputable section

open scoped BigOperators

namespace FrobergFourMixed

open MvPolynomial Module

universe u

variable {K : Type*} [Field K] {n r : ℕ} {d : Fin r → ℕ}

/-- A basis position in one Koszul term consists of the generator subset and a
monomial of the corresponding cofactor degree. -/
abbrev KoszulMonomial (n : ℕ) (d : Fin r → ℕ) (q t : ℕ) :=
  Σ s : KoszulIndex r q, MultiplierMonomial n (∑ i ∈ s.val, d i) t

def koszulStrandBasis (K : Type*) [Field K] (n : ℕ) (d : Fin r → ℕ) (q t : ℕ) :
    Basis (KoszulMonomial n d q t) K (KoszulStrand K n d q t) :=
  Pi.basis fun s => multiplierBasis K n (∑ i ∈ s.val, d i) t

private theorem multiplierBasis_equivFun_coeff {e t : ℕ}
    (p : Multipliers K n e t) (m : MultiplierMonomial n e t) :
    (multiplierBasis K n e t).equivFun p m =
      p.val.coeff (monomialExponent n (t - e) m.val) := by
  classical
  let b := multiplierBasis K n e t
  have h := congrArg (fun q : Multipliers K n e t =>
    q.val.coeff (monomialExponent n (t - e) m.val)) (b.sum_equivFun p)
  simpa only [Submodule.coe_sum, Submodule.coe_smul, coeff_sum, coeff_smul, b,
    multiplierBasis_val, coeff_monomial, (monomialExponent_injective n (t - e)).eq_iff,
    Subtype.val_inj, smul_eq_mul, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, ite_true] using h

private theorem koszulStrandBasis_equivFun_coeff {q t : ℕ}
    (p : KoszulStrand K n d q t) (m : KoszulMonomial n d q t) :
    (koszulStrandBasis K n d q t).equivFun p m =
      (p m.1).val.coeff (monomialExponent n (t - ∑ i ∈ m.1.val, d i) m.2.val) := by
  rw [Basis.equivFun_apply, koszulStrandBasis, Pi.basis_repr, ← Basis.equivFun_apply]
  exact multiplierBasis_equivFun_coeff _ _

private theorem strandValue_koszulStrandBasis {q t : ℕ}
    (m : KoszulMonomial n d q t) (s : Finset (Fin r)) :
    strandValue (koszulStrandBasis K n d q t m) s =
      if s = m.1.val then monomial (monomialExponent n (t - ∑ i ∈ m.1.val, d i) m.2.val) 1
      else 0 := by
  classical
  by_cases hs : s ∈ (Finset.univ : Finset (Fin r)).powersetCard q
  · rw [strandValue, dite_eq_left hs, koszulStrandBasis, Pi.basis_apply]
    by_cases h : s = m.1.val
    · subst s
      rw [ite_eq_left rfl]
      have hm : (⟨m.1.val, hs⟩ : KoszulIndex r q) = m.1 := Subtype.ext rfl
      rw [hm, Pi.single_eq_same, multiplierBasis_val]
    · have hn : (⟨s, hs⟩ : KoszulIndex r q) ≠ m.1 := fun he => h (congrArg Subtype.val he)
      rw [Pi.single_eq_of_ne hn, ite_eq_right h]
      rfl
  · have hn : s ≠ m.1.val := fun h => hs (h ▸ m.1.property)
    rw [strandValue, dite_eq_right hs, ite_eq_right hn]

/-- The matrix of the map from Koszul degree `q+1` to degree `q`, with
universal independent generator coefficients. -/
def universalKoszulDifferential (R : Type*) [Field R] (n : ℕ) (d : Fin r → ℕ)
    (q t : ℕ) :
    Matrix (KoszulMonomial n d q t) (KoszulMonomial n d (q + 1) t)
      (MvPolynomial (CoefficientIndex n d) R) := by
  classical
  exact fun row col => ∑ i : Fin r,
    if i ∉ row.1.val ∧ insert i row.1.val = col.1.val then
      C (koszulSign R row.1.val i) *
        ∑ s : Sym (Fin n) (d i),
          if monomialExponent n (d i) s +
              monomialExponent n (t - ∑ j ∈ col.1.val, d j) col.2.val =
              monomialExponent n (t - ∑ j ∈ row.1.val, d j) row.2.val then
            X ⟨i, s⟩ else 0
    else 0

theorem universalKoszulDifferential_specialization_eq_toMatrix {R : Type*} [Field R]
    (φ : R →+* K) (q t : ℕ) (a : CoefficientIndex n d → K) :
    (universalKoszulDifferential R n d q t).map (eval₂ φ a) =
      LinearMap.toMatrix (koszulStrandBasis K n d (q + 1) t) (koszulStrandBasis K n d q t)
        (koszulDifferential (coefficientForms K n d a) q t) := by
  classical
  ext row col
  rw [Matrix.map_apply, LinearMap.toMatrix_apply, ← Basis.equivFun_apply,
    koszulStrandBasis_equivFun_coeff, ← strandValue_eq _ row.1, strandValue_differential]
  simp only [universalKoszulDifferential, eval₂_sum, coeff_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [strandValue_koszulStrandBasis]
  by_cases hi : i ∉ row.1.val
  · by_cases hcol : insert i row.1.val = col.1.val
    · rw [ite_eq_left ⟨hi, hcol⟩, ite_eq_left hi, ite_eq_left hcol]
      have hsign : φ (koszulSign R row.1.val i) = koszulSign K row.1.val i := by
        simp [koszulSign]
      rw [eval₂_mul, eval₂_C, hsign, mul_assoc, coeff_C_mul]
      apply congrArg (fun x : K => koszulSign K row.1.val i * x)
      rw [coefficientForms_val_sum, Finset.sum_mul, coeff_sum, eval₂_sum]
      apply Finset.sum_congr rfl
      intro m _
      split_ifs <;> simp [monomial_mul_monomial, coeff_monomial, *]
    · simp [hi, hcol]
  · simp [hi]

theorem universalKoszulDifferential_specialization_rank {R : Type*} [Field R]
    (φ : R →+* K) (q t : ℕ) (a : CoefficientIndex n d → K) :
    ((universalKoszulDifferential R n d q t).map (eval₂ φ a)).rank =
      finrank K (koszulDifferential (coefficientForms K n d a) q t).range := by
  classical
  rw [universalKoszulDifferential_specialization_eq_toMatrix,
    Matrix.rank_eq_finrank_range_toLin _ (koszulStrandBasis K n d q t)
      (koszulStrandBasis K n d (q + 1) t), Matrix.toLin_toMatrix]

/-- Every universal coefficient field has characteristic zero. -/
instance genericFieldCharZero (n : ℕ) (d : Fin r → ℕ) : CharZero (GenericField n d) :=
  charZero_of_injective_algebraMap (algebraMap ℚ (GenericField n d)).injective

/-- The dimension of Koszul homology over the actual universal coefficient field. -/
def genericKoszulHomology (n : ℕ) (d : Fin r → ℕ) (q t : ℕ) : ℕ :=
  let F := GenericField n d
  let f := coefficientForms F n d (genericCoefficients n d)
  finrank F ((koszulComplex f t).homology q)

abbrev genericFirstKoszulHomology (n : ℕ) (d : Fin r → ℕ) (t : ℕ) :=
  genericKoszulHomology n d 1 t

private theorem koszulHomology_succ_finrank_le_of_adjacentRanks
    [CharZero K] {L : Type*} [Field L] [CharZero L]
    (f : (i : Fin r) → Forms K n (d i)) (g : (i : Fin r) → Forms L n (d i))
    (q t : ℕ)
    (h₁ : finrank K (koszulDifferential f q t).range ≤
      finrank L (koszulDifferential g q t).range)
    (h₂ : finrank K (koszulDifferential f (q + 1) t).range ≤
      finrank L (koszulDifferential g (q + 1) t).range) :
    finrank L ((koszulComplex g t).homology (q + 1)) ≤
      finrank K ((koszulComplex f t).homology (q + 1)) := by
  have hf := koszulComplex_homology_rank_identity f t (q + 1)
  have hg := koszulComplex_homology_rank_identity g t (q + 1)
  rw [Module.finrank_eq_card_basis (koszulStrandBasis K n d (q + 1) t),
    koszulBoundaryRank_succ, koszulBoundaryRank_succ] at hf
  rw [Module.finrank_eq_card_basis (koszulStrandBasis L n d (q + 1) t),
    koszulBoundaryRank_succ, koszulBoundaryRank_succ] at hg
  omega

theorem koszulDifferential_rank_le_generic_specialization [CharZero K]
    (a : CoefficientIndex n d → K) (q t : ℕ) :
    let F := GenericField n d
    let g := coefficientForms F n d (genericCoefficients n d)
    finrank K (koszulDifferential (coefficientForms K n d a) q t).range ≤
      finrank F (koszulDifferential g q t).range := by
  classical
  let : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  have h := specialization_rank_le_fraction_rank (F := GenericField n d)
    (universalKoszulDifferential ℚ n d q t) (algebraMap ℚ K) a
  rw [← eval₂_genericCoefficients_eq, universalKoszulDifferential_specialization_rank,
    universalKoszulDifferential_specialization_rank] at h
  exact h

theorem koszulDifferential_rank_le_generic_tuple [CharZero K]
    (f : (i : Fin r) → Forms K n (d i)) (q t : ℕ) :
    let F := GenericField n d
    let g := coefficientForms F n d (genericCoefficients n d)
    finrank K (koszulDifferential f q t).range ≤ finrank F (koszulDifferential g q t).range := by
  let a : CoefficientIndex n d → K := fun j => (formsBasis K n (d j.1)).equivFun (f j.1) j.2
  have ha : coefficientForms K n d a = f := by
    funext i
    exact (formsBasis K n (d i)).equivFun.symm_apply_apply (f i)
  rw [← ha]
  exact koszulDifferential_rank_le_generic_specialization a q t

/-- The generic homology dimension is a lower bound on every specialization
over a characteristic-zero field. -/
theorem genericKoszulHomology_le_specialization [CharZero K]
    (a : CoefficientIndex n d → K) (q t : ℕ) :
    genericKoszulHomology n d q t ≤
      finrank K ((koszulComplex (coefficientForms K n d a) t).homology q) := by
  classical
  cases q with
  | zero =>
    unfold genericKoszulHomology
    rw [koszulHomology_degree_zero_eq_hilbert, koszulHomology_degree_zero_eq_hilbert]
    exact genericHilbertFunction_le_specialization a t
  | succ q =>
    let F := GenericField n d
    let g := coefficientForms F n d (genericCoefficients n d)
    exact koszulHomology_succ_finrank_le_of_adjacentRanks
      (coefficientForms K n d a) g q t (koszulDifferential_rank_le_generic_specialization a q t)
      (koszulDifferential_rank_le_generic_specialization a (q + 1) t)

theorem genericKoszulHomology_le_tuple [CharZero K] (f : (i : Fin r) → Forms K n (d i))
    (q t : ℕ) :
    genericKoszulHomology n d q t ≤ finrank K ((koszulComplex f t).homology q) := by
  let a : CoefficientIndex n d → K := fun j => (formsBasis K n (d j.1)).equivFun (f j.1) j.2
  have ha : coefficientForms K n d a = f := by
    funext i
    exact (formsBasis K n (d i)).equivFun.symm_apply_apply (f i)
  exact (genericKoszulHomology_le_specialization a q t).trans_eq
    (congrArg (fun p => finrank K ((koszulComplex p t).homology q)) ha)

theorem genericFirstKoszulHomology_le_tuple [CharZero K]
    (f : (i : Fin r) → Forms K n (d i)) (t : ℕ) :
    genericFirstKoszulHomology n d t ≤ finrank K ((koszulComplex f t).homology 1) :=
  genericKoszulHomology_le_tuple f 1 t

/-- A witness tuple with vanishing first homology implies generic vanishing. -/
theorem genericFirstKoszulHomology_zero_of_tuple [CharZero K]
    (f : (i : Fin r) → Forms K n (d i)) (t : ℕ)
    (h : finrank K ((koszulComplex f t).homology 1) = 0) :
    genericFirstKoszulHomology n d t = 0 :=
  Nat.eq_zero_of_le_zero ((genericFirstKoszulHomology_le_tuple f t).trans_eq h)

theorem genericFirstKoszulHomology_zero_of_exact [CharZero K]
    (f : (i : Fin r) → Forms K n (d i)) (t : ℕ)
    (h : Function.Exact (koszulDifferential f 1 t) (koszulDifferential f 0 t)) :
    genericFirstKoszulHomology n d t = 0 :=
  genericFirstKoszulHomology_zero_of_tuple f t
    ((koszulHomology_finrank_zero_iff_exact f t 0).mpr h)

/-- On a rational principal open both adjacent matrix ranks equal their
universal values, giving a constant homology dimension. -/
theorem genericKoszulHomology_principal_open (n : ℕ) (d : Fin r → ℕ) (q t : ℕ) :
    ∃ D : MvPolynomial (CoefficientIndex n d) ℚ, D ≠ 0 ∧
      ∀ (K : Type u) [Field K] [CharZero K] (a : CoefficientIndex n d → K),
        eval₂ (algebraMap ℚ K) a D ≠ 0 →
        finrank K ((koszulComplex (coefficientForms K n d a) t).homology q) =
          genericKoszulHomology n d q t := by
  classical
  cases q with
  | zero =>
    obtain ⟨D, hD, hOpen⟩ := genericHilbertFunction_principal_open.{u} d t
    refine ⟨D, hD, ?_⟩
    intro L _ _ a ha
    unfold genericKoszulHomology
    rw [koszulHomology_degree_zero_eq_hilbert, koszulHomology_degree_zero_eq_hilbert]
    exact hOpen L a ha
  | succ q =>
    let F := GenericField n d
    let g := coefficientForms F n d (genericCoefficients n d)
    obtain ⟨D₁, hD₁, hRank₁⟩ := matrix_rank_principal_open (F := F)
      (universalKoszulDifferential ℚ n d q t)
    obtain ⟨D₂, hD₂, hRank₂⟩ := matrix_rank_principal_open (F := F)
      (universalKoszulDifferential ℚ n d (q + 1) t)
    refine ⟨D₁ * D₂, mul_ne_zero hD₁ hD₂, ?_⟩
    intro L _ _ a ha
    have ha' : eval₂ (algebraMap ℚ L) a D₁ ≠ 0 ∧
        eval₂ (algebraMap ℚ L) a D₂ ≠ 0 := by simpa only [eval₂_mul, mul_ne_zero_iff] using ha
    have h₁ := hRank₁ (algebraMap ℚ L) a ha'.1
    have h₂ := hRank₂ (algebraMap ℚ L) a ha'.2
    rw [← eval₂_genericCoefficients_eq, universalKoszulDifferential_specialization_rank,
      universalKoszulDifferential_specialization_rank] at h₁ h₂
    change finrank L ((koszulComplex (coefficientForms L n d a) t).homology (q + 1)) =
      finrank F ((koszulComplex g t).homology (q + 1))
    exact le_antisymm
      (koszulHomology_succ_finrank_le_of_adjacentRanks g (coefficientForms L n d a)
        q t h₁.ge h₂.ge)
      (koszulHomology_succ_finrank_le_of_adjacentRanks (coefficientForms L n d a) g
        q t h₁.le h₂.le)

theorem genericFirstKoszulHomology_zero_principal_open [CharZero K]
    (f : (i : Fin r) → Forms K n (d i)) (t : ℕ)
    (h : finrank K ((koszulComplex f t).homology 1) = 0) :
    ∃ D : MvPolynomial (CoefficientIndex n d) ℚ, D ≠ 0 ∧
      ∀ (L : Type u) [Field L] [CharZero L] (a : CoefficientIndex n d → L),
        eval₂ (algebraMap ℚ L) a D ≠ 0 →
        finrank L ((koszulComplex (coefficientForms L n d a) t).homology 1) = 0 := by
  obtain ⟨D, hD, hOpen⟩ := genericKoszulHomology_principal_open.{u} n d 1 t
  exact ⟨D, hD, fun L _ _ a ha => (hOpen L a ha).trans (genericFirstKoszulHomology_zero_of_tuple f t h)⟩

theorem koszulDifferential_zero_finrank_range (f : (i : Fin r) → Forms K n (d i)) (t : ℕ) :
    finrank K (koszulDifferential f 0 t).range = finrank K (multiplication f t).range := by
  let e₀ := koszulStrandZeroEquiv (K := K) (n := n) d t
  let e₁ := koszulStrandOneEquiv (K := K) (n := n) d t
  have he : e₀.toLinearMap.comp (koszulDifferential f 0 t) =
      (multiplication f t).comp e₁.toLinearMap := by
    apply LinearMap.ext
    intro a
    exact koszulDifferential_zero_eq_multiplication f t a
  have hr := e₀.finrank_map_eq (koszulDifferential f 0 t).range
  rw [← LinearMap.range_comp, he, LinearMap.range_comp_of_range_eq_top _
    (LinearEquiv.range e₁)] at hr
  exact hr.symm

/-- A perturbation that gains at least the old first homology in degreewise
multiplication rank makes the generic first homology vanish. The two ranks
can be bounded using different specializations of the same degree list. -/
theorem genericFirstKoszulHomology_zero_of_multiplication_rank_gain [CharZero K]
    (f g : (i : Fin r) → Forms K n (d i)) (t : ℕ)
    (hgain : finrank K (multiplication f t).range +
        finrank K ((koszulComplex f t).homology 1) ≤
      finrank K (multiplication g t).range) :
    genericFirstKoszulHomology n d t = 0 := by
  let F := GenericField n d
  let gen := coefficientForms F n d (genericCoefficients n d)
  have h₁ := koszulDifferential_rank_le_generic_tuple g 0 t
  have h₂ := koszulDifferential_rank_le_generic_tuple f 1 t
  change finrank K (koszulDifferential g 0 t).range ≤
    finrank F (koszulDifferential gen 0 t).range at h₁
  change finrank K (koszulDifferential f 1 t).range ≤
    finrank F (koszulDifferential gen 1 t).range at h₂
  rw [← koszulDifferential_zero_finrank_range f t, ← koszulDifferential_zero_finrank_range g t] at hgain
  have hf := koszulComplex_homology_rank_identity f t 1
  have hg := koszulComplex_homology_rank_identity gen t 1
  rw [Module.finrank_eq_card_basis (koszulStrandBasis K n d 1 t),
    koszulBoundaryRank_succ, koszulBoundaryRank_succ] at hf
  rw [Module.finrank_eq_card_basis (koszulStrandBasis F n d 1 t),
    koszulBoundaryRank_succ, koszulBoundaryRank_succ] at hg
  change finrank F ((koszulComplex gen t).homology 1) = 0
  omega

private theorem multiplication_pencil (f g : (i : Fin r) → Forms K n (d i))
    (t : ℕ) (ε : K) :
    multiplication (fun i => f i + ε • g i) t =
      multiplication f t + ε • multiplication g t := by
  apply LinearMap.ext
  intro a
  apply Subtype.ext
  simp only [multiplication_val, Submodule.coe_add, Submodule.coe_smul,
    LinearMap.add_apply, LinearMap.smul_apply, add_mul, smul_mul_assoc,
    Finset.sum_add_distrib, Finset.smul_sum]

/-- The first-order estimate in Appendix B.1 transfers directly to the
genuine generic first Koszul homology. -/
theorem genericFirstKoszulHomology_zero_of_firstOrder_rank [CharZero K]
    (f g : (i : Fin r) → Forms K n (d i)) (t : ℕ)
    (hgain : finrank K ((koszulComplex f t).homology 1) ≤
      finrank K (FrobergFour.Mixed.firstOrderMap (multiplication f t) (multiplication g t)).range) :
    genericFirstKoszulHomology n d t = 0 := by
  let : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  obtain ⟨ε, hε⟩ := (FrobergFour.Mixed.eventually_rank_pencil_ge
    (multiplication f t) (multiplication g t)).exists
  apply genericFirstKoszulHomology_zero_of_multiplication_rank_gain f
    (fun i => f i + ε • g i) t
  rw [multiplication_pencil]
  exact (Nat.add_le_add_left hgain _).trans hε

/-- A first-order map onto the specialized cokernel gives generic quotient
vanishing in the target degree. -/
theorem genericHilbertFunction_zero_of_firstOrder_surjective [CharZero K]
    (f g : (i : Fin r) → Forms K n (d i)) (t : ℕ)
    (hsurj : Function.Surjective
      (FrobergFour.Mixed.firstOrderMap (multiplication f t) (multiplication g t))) :
    genericHilbertFunction n d t = 0 := by
  let : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  obtain ⟨ε, hε⟩ := (FrobergFour.Mixed.eventually_rank_pencil_ge
    (multiplication f t) (multiplication g t)).exists
  let p := fun i => f i + ε • g i
  have hd := hilbertFunction_add_rank p t
  rw [multiplication_pencil] at hd
  have ht := (multiplication f t).range.finrank_quotient_add_finrank
  rw [finrank_forms] at ht
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top] at hε
  have hz : hilbertFunction K n (degreeIdeal K n d p) t = 0 := by omega
  exact Nat.eq_zero_of_le_zero ((genericHilbertFunction_le_tuple p t).trans_eq hz)

end FrobergFourMixed

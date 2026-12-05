module

public import FrobergFour.Mixed.CoefficientMatrix
public import FrobergFour.Mixed.GenericHilbert
public import FrobergFour.Mixed.GenericRank
public import FrobergFour.Mixed.PredictionCutoff

/-! Transfer from the rational function field of the independent coefficients to
one principal open defined over the rationals. -/

@[expose] public section

noncomputable section

namespace FrobergFourMixed

universe u

abbrev GenericField (n : ℕ) {r : ℕ} (d : Fin r → ℕ) :=
  FractionRing (MvPolynomial (CoefficientIndex n d) ℚ)

def genericCoefficients (n : ℕ) {r : ℕ} (d : Fin r → ℕ)
    (i : CoefficientIndex n d) : GenericField n d :=
  algebraMap (MvPolynomial (CoefficientIndex n d) ℚ) (GenericField n d)
    (MvPolynomial.X i)

theorem eval₂_genericCoefficients {n r : ℕ} {d : Fin r → ℕ}
    (P : MvPolynomial (CoefficientIndex n d) ℚ) :
    MvPolynomial.eval₂ (algebraMap ℚ (GenericField n d)) (genericCoefficients n d) P =
      algebraMap (MvPolynomial (CoefficientIndex n d) ℚ) (GenericField n d) P := by
  let R := MvPolynomial (CoefficientIndex n d) ℚ
  let F := GenericField n d
  have h : MvPolynomial.eval₂Hom (algebraMap ℚ F) (genericCoefficients n d) =
      algebraMap R F := by
    apply MvPolynomial.ringHom_ext
    · intro q
      rw [MvPolynomial.eval₂Hom_C]
      exact (IsScalarTower.algebraMap_apply ℚ R F q)
    · intro i
      exact MvPolynomial.eval₂_X _ _ _
  exact RingHom.congr_fun h P

theorem eval₂_genericCoefficients_eq {n r : ℕ} {d : Fin r → ℕ} :
    MvPolynomial.eval₂ (algebraMap ℚ (GenericField n d)) (genericCoefficients n d) =
      algebraMap (MvPolynomial (CoefficientIndex n d) ℚ) (GenericField n d) :=
  funext eval₂_genericCoefficients

def genericHilbertFunction (n : ℕ) {r : ℕ} (d : Fin r → ℕ) (t : ℕ) : ℕ :=
  hilbertFunction (GenericField n d) n
    (degreeIdeal (GenericField n d) n d
      (coefficientForms (GenericField n d) n d (genericCoefficients n d))) t

/-- The generic degree dimension is at most that of each specialization
over any characteristic-zero extension. -/
theorem genericHilbertFunction_le_specialization {n r : ℕ} {d : Fin r → ℕ}
    {K : Type*} [Field K] [CharZero K] (a : CoefficientIndex n d → K) (t : ℕ) :
    genericHilbertFunction n d t ≤
      hilbertFunction K n (degreeIdeal K n d (coefficientForms K n d a)) t := by
  classical
  let : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  have hrank := specialization_rank_le_fraction_rank (F := GenericField n d)
    (universalMultiplicationMatrix ℚ n d t) (algebraMap ℚ K) a
  have hs := hilbertFunction_add_universalRank (algebraMap ℚ K) t a
  have hg := hilbertFunction_add_universalRank (algebraMap ℚ (GenericField n d)) t
    (genericCoefficients n d)
  rw [eval₂_genericCoefficients_eq] at hg
  change genericHilbertFunction n d t + _ = _ at hg
  omega

theorem genericHilbertFunction_le_tuple {n r : ℕ} {d : Fin r → ℕ}
    {K : Type*} [Field K] [CharZero K] (f : (i : Fin r) → Forms K n (d i)) (t : ℕ) :
    genericHilbertFunction n d t ≤ hilbertFunction K n (degreeIdeal K n d f) t := by
  let a : CoefficientIndex n d → K := fun i => (formsBasis K n (d i.1)).equivFun (f i.1) i.2
  have hf : coefficientForms K n d a = f := by
    funext i
    exact (formsBasis K n (d i)).equivFun.symm_apply_apply (f i)
  simpa only [hf] using genericHilbertFunction_le_specialization a t

/-- The open under consideration has constant Hilbert function in this degree,
equal to the degree dimension at the generic fibre. -/
theorem genericHilbertFunction_principal_open {n r : ℕ} (d : Fin r → ℕ) (t : ℕ) :
    ∃ D : MvPolynomial (CoefficientIndex n d) ℚ, D ≠ 0 ∧
      ∀ (K : Type u) [Field K] [CharZero K] (a : CoefficientIndex n d → K),
        MvPolynomial.eval₂ (algebraMap ℚ K) a D ≠ 0 →
        hilbertFunction K n (degreeIdeal K n d (coefficientForms K n d a)) t =
          genericHilbertFunction n d t := by
  classical
  obtain ⟨D, hD, hRank⟩ :=
    matrix_rank_principal_open (F := GenericField n d) (universalMultiplicationMatrix ℚ n d t)
  refine ⟨D, hD, ?_⟩
  intro K _ _ a ha
  have hRank' := hRank (algebraMap ℚ K) a ha
  have hs := hilbertFunction_add_universalRank (algebraMap ℚ K) t a
  have hg := hilbertFunction_add_universalRank (algebraMap ℚ (GenericField n d)) t
    (genericCoefficients n d)
  rw [eval₂_genericCoefficients_eq] at hg
  change genericHilbertFunction n d t + _ = _ at hg
  omega

theorem rationalGenericHilbertAll_of_genericFibre {n r : ℕ}
    (hn : n ≤ r) (d : Fin r → ℕ)
    (h : ∀ t ≤ firstNonpositive hn d,
      genericHilbertFunction n d t = predictedHilbertFunction n d t) :
    RationalGenericHilbertAll.{u} n d := by
  apply rationalGenericHilbertAll_of_finite_open (firstNonpositive_spec hn d)
  intro t ht
  simpa only [h t ht] using genericHilbertFunction_principal_open.{u} (n := n) d t

end FrobergFourMixed

module

public import FrobergFour.Mixed.PfaffianPivotCoefficients
public import FrobergFour.Mixed.CurveCoefficientField
public import FrobergFour.Mixed.FullPfaffianPointField
public import FrobergFour.Mixed.SignedPfaffianPointField

/-! Split the independent pure first-coordinate coefficients from all other
coefficients, then identify the actual affine Pfaffian fibre. -/

@[expose] public section

noncomputable section

namespace FrobergFourMixed

open MvPolynomial FrobergFour.Mixed
open FrobergFour.Pfaffian FrobergFour.PfaffianResolution
open FrobergFour.Incidence.GenericRank FrobergFour.LocalizationQuotientBaseChange

variable {I σ : Type*} {n : ℕ} (K : Type*) [Field K] (w : I → ℕ)
  (emb : WeightedCoefficientIndex (n + 1) w ↪ σ)

/-- The independent constants of the entries in the chart at the first variable. -/
def splitPivotIndex : I ↪ σ := (pivotCoefficientIndex w 0).trans emb

abbrev SplitPivotTailIndex := (Set.range (splitPivotIndex w emb))ᶜ

abbrev SplitPivotTailField := FractionRing (MvPolynomial (SplitPivotTailIndex w emb) K)

/-- The coefficient field with the pure first-coordinate coefficients
separated from the remaining independent variables. -/
abbrev SplitPivotField := WeightedPfaffianField I (SplitPivotTailField K w emb)

def splitPivotOrdering : I ⊕ SplitPivotTailIndex w emb ≃ σ := by
  classical
  exact ((Equiv.sumCongr (Equiv.ofInjective (splitPivotIndex w emb)
    (splitPivotIndex w emb).injective) (Equiv.refl _)).trans
      (Equiv.Set.sumCompl (Set.range (splitPivotIndex w emb))))

@[simp] private theorem splitPivotOrdering_inl (i : I) :
    splitPivotOrdering w emb (.inl i) = splitPivotIndex w emb i := rfl

@[simp] private theorem splitPivotOrdering_inr (j : SplitPivotTailIndex w emb) :
    splitPivotOrdering w emb (.inr j) = j.val := rfl

/-- Reorder all the original independent coefficient parameters into the
pure first-coordinate powers and their complement. -/
def splitPivotFieldEquiv :
    FractionRing (MvPolynomial σ K) ≃+* SplitPivotField K w emb :=
  (IsFractionRing.ringEquivOfRingEquiv
    (MvPolynomial.renameEquiv K (splitPivotOrdering w emb).symm).toRingEquiv).trans
    (fractionRingSplit K I (SplitPivotTailIndex w emb))

def splitPivotCoefficientMap : MvPolynomial σ K →+* SplitPivotField K w emb :=
  (splitPivotFieldEquiv K w emb).toRingHom.comp
    (algebraMap (MvPolynomial σ K) (FractionRing (MvPolynomial σ K)))

theorem splitPivotCoefficientMap_injective :
    Function.Injective (splitPivotCoefficientMap K w emb) :=
  (splitPivotFieldEquiv K w emb).injective.comp
    (IsFractionRing.injective (MvPolynomial σ K) (FractionRing (MvPolynomial σ K)))

/-- The original parameter ring embeds as a coefficient algebra in the
separated field. -/
def splitPivotCoefficientAlgHom : MvPolynomial σ K →ₐ[K] SplitPivotField K w emb where
  toRingHom := splitPivotCoefficientMap K w emb
  commutes' k := by
    change splitPivotFieldEquiv K w emb (algebraMap _ _ (C k)) = _
    unfold splitPivotFieldEquiv
    rw [RingEquiv.trans_apply, IsFractionRing.ringEquivOfRingEquiv_algebraMap]
    change fractionRingSplit K I _ (algebraMap _ _
      (rename (splitPivotOrdering w emb).symm (C k))) = _
    rw [rename_C, fractionRingSplit_algebraMap, MvPolynomial.sumRingEquiv_C, map_C]
    rfl

theorem splitPivotVariables_algebraicIndependent :
    AlgebraicIndependent K (fun j : σ => splitPivotCoefficientMap K w emb (X j)) :=
  (MvPolynomial.algebraicIndependent_X σ K).map' (f := splitPivotCoefficientAlgHom K w emb)
    (splitPivotCoefficientMap_injective K w emb)

private theorem splitPivotCoefficientMap_constant (i : I) :
    splitPivotCoefficientMap K w emb (X (splitPivotIndex w emb i)) =
      algebraMap (MvPolynomial I (SplitPivotTailField K w emb)) (SplitPivotField K w emb) (X i) := by
  change splitPivotFieldEquiv K w emb (algebraMap _ _ (X (splitPivotIndex w emb i))) = _
  unfold splitPivotFieldEquiv
  rw [RingEquiv.trans_apply, IsFractionRing.ringEquivOfRingEquiv_algebraMap]
  change fractionRingSplit K I _ (algebraMap _ _
    (rename (splitPivotOrdering w emb).symm (X (splitPivotIndex w emb i)))) = _
  simp only [MvPolynomial.rename_X, ← splitPivotOrdering_inl w emb i,
    Equiv.symm_apply_apply, fractionRingSplit_inl]

private theorem splitPivotCoefficientMap_tail (j : SplitPivotTailIndex w emb) :
    splitPivotCoefficientMap K w emb (X j.val) =
      algebraMap (SplitPivotTailField K w emb) (SplitPivotField K w emb)
        (algebraMap (MvPolynomial (SplitPivotTailIndex w emb) K) (SplitPivotTailField K w emb) (X j)) := by
  change splitPivotFieldEquiv K w emb (algebraMap _ _ (X j.val)) = _
  unfold splitPivotFieldEquiv
  rw [RingEquiv.trans_apply, IsFractionRing.ringEquivOfRingEquiv_algebraMap]
  change fractionRingSplit K I _ (algebraMap _ _
    (rename (splitPivotOrdering w emb).symm (X j.val))) = _
  simp only [MvPolynomial.rename_X, ← splitPivotOrdering_inr w emb j,
    Equiv.symm_apply_apply, fractionRingSplit_inr]
  rfl

theorem coefficient_mem_splitPivotTail (i : I) (u : Sym (Fin (n + 1)) (w i))
    (hu : u ≠ pivotPower 0 (w i)) : emb ⟨i, u⟩ ∈ (Set.range (splitPivotIndex w emb))ᶜ := by
  rintro ⟨j, hj⟩
  have h := emb.injective hj
  have hji : j = i := congrArg Sigma.fst h
  subst j
  exact hu (Sigma.mk.inj_iff.mp h).2.eq.symm

/-- The coefficients of the original independent homogeneous entries,
now written in the separated coefficient field. -/
abbrev splitPivotCoefficients (u : WeightedCoefficientIndex (n + 1) w) : SplitPivotField K w emb :=
  splitPivotCoefficientMap K w emb (X (emb u))

theorem splitPivotCoefficients_algebraicIndependent :
    AlgebraicIndependent K (splitPivotCoefficients K w emb) :=
  (splitPivotVariables_algebraicIndependent K w emb).comp emb emb.injective

theorem splitPivotCoefficients_algebraicIndependent_rat [CharZero K] :
    AlgebraicIndependent ℚ (splitPivotCoefficients K w emb) :=
  (splitPivotCoefficients_algebraicIndependent K w emb).restrictScalars (algebraMap ℚ K).injective

/-- The nonconstant part of a dehomogenized entry contains only the
coefficient variables complementary to the independent constant block. -/
def splitPivotTail (i : I) : Poly (SplitPivotTailField K w emb) n := by
  classical
  exact ∑ u ∈ (Finset.univ.erase (pivotPower 0 (w i))).attach,
    monomial (monomialExponent (n + 1) (w i) u.val).tail
      (algebraMap (MvPolynomial (SplitPivotTailIndex w emb) K) (SplitPivotTailField K w emb)
        (X ⟨emb ⟨i, u.val⟩, coefficient_mem_splitPivotTail w emb i u.val
          (Finset.mem_erase.mp u.property).1⟩))

theorem coordinateAtOne_weightedEntry_split (i : I) :
    coordinateAtOne n (weightedEntry w (splitPivotCoefficients K w emb) i) =
      C (algebraMap (MvPolynomial I (SplitPivotTailField K w emb)) (SplitPivotField K w emb) (X i)) +
        MvPolynomial.map (algebraMap (SplitPivotTailField K w emb) (SplitPivotField K w emb))
          (splitPivotTail K w emb i) := by
  classical
  rw [weightedEntry, map_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ (pivotPower 0 (w i)))]
  simp only [coordinateAtOne_monomial]
  have hc : (Finsupp.single (0 : Fin (n + 1)) (w i)).tail = 0 := by
    ext j
    simp [Finsupp.tail_apply, Fin.succ_ne_zero]
  rw [monomialExponent_pivotPower, hc, ← MvPolynomial.C_apply]
  change C (splitPivotCoefficientMap K w emb (X (splitPivotIndex w emb i))) + _ = _
  rw [splitPivotCoefficientMap_constant, add_right_inj, splitPivotTail, map_sum, ← Finset.sum_attach]
  apply Finset.sum_congr rfl
  intro u _
  rw [map_monomial]
  congr 1
  exact splitPivotCoefficientMap_tail K w emb ⟨emb ⟨i, u.val⟩,
    coefficient_mem_splitPivotTail w emb i u.val (Finset.mem_erase.mp u.property).1⟩

theorem coordinateAtOne_weightedEntry_eq_weightedChartPolynomial (i : I) :
    coordinateAtOne n (weightedEntry w (splitPivotCoefficients K w emb) i) =
      MvPolynomial.map (algebraMap (MvPolynomial I (SplitPivotTailField K w emb)) (SplitPivotField K w emb))
        (weightedChartPolynomial (splitPivotTail K w emb) (X i)) := by
  rw [coordinateAtOne_weightedEntry_split]
  change _ = MvPolynomial.map _ (affineCoefficientTranslation (splitPivotTail K w emb) (C (X i)))
  rw [affineCoefficientTranslation_C_X, map_add, map_C, MvPolynomial.map_map]
  rfl

/-- Coefficient extension commutes with setting the first variable to one. -/
theorem coordinateAtOne_map_coefficients {A B : Type*} [Field A] [Field B]
    (g : A →+* B) (k : ℕ) :
    (MvPolynomial.map (σ := Fin k) g).comp (coordinateAtOne (K := A) k).toRingHom =
      (coordinateAtOne (K := B) k).toRingHom.comp (MvPolynomial.map g) := by
  apply MvPolynomial.ringHom_ext
  · intro a
    change MvPolynomial.map g (coordinateAtOne k (C a)) =
      coordinateAtOne k (MvPolynomial.map g (C a))
    simp only [show coordinateAtOne k (C a) = C a from (coordinateAtOne k).commutes a,
      MvPolynomial.map_C,
      show coordinateAtOne k (C (g a)) = C (g a) from (coordinateAtOne k).commutes (g a)]
  · intro v
    refine Fin.cases ?_ (fun i => ?_) v
    · simp only [RingHom.comp_apply, MvPolynomial.map_X, AlgHom.toRingHom_eq_coe,
        AlgHom.coe_toRingHom, coordinateAtOne_X_zero, map_one]
    · simp only [RingHom.comp_apply, MvPolynomial.map_X, AlgHom.toRingHom_eq_coe,
        AlgHom.coe_toRingHom, coordinateAtOne_X_succ]

/-- The matrix entry over the unsplit rational parameter field. -/
def rawPivotEntry (i : I) : Poly (FractionRing (MvPolynomial σ K)) (n+1) :=
  weightedEntry w (fun j => algebraMap (MvPolynomial σ K) (FractionRing (MvPolynomial σ K))
    (X (emb j))) i

theorem splitPivotPolynomialEquiv_rawPivotEntry (i : I) :
    (MvPolynomial.mapEquiv (Fin (n+1)) (splitPivotFieldEquiv K w emb)) (rawPivotEntry K w emb i) =
      weightedEntry w (splitPivotCoefficients K w emb) i := by
  simp only [MvPolynomial.mapEquiv_apply, rawPivotEntry, weightedEntry, map_sum, map_monomial]
  rfl

section Matrix

variable [CharZero K] {m : ℕ}

/-- Equality of the actual dehomogenized Pfaffian ideal and the coefficient
extension defining the affine fibre, given equality of the entry matrices. -/
theorem splitPivot_pfaffianIdeal_eq_extended
    (B : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) (Poly (SplitPivotField K w emb) (n + 1)))
    (V : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) (MvPolynomial I (SplitPivotTailField K w emb)))
    (hB : ∀ i j, B i j = -B j i) (hV : ∀ i j, V i j = -V j i)
    (hM : B.map (coordinateAtOne n).toRingHom = (affinePfaffianMatrix (splitPivotTail K w emb) V).map
      (MvPolynomial.map (algebraMap (MvPolynomial I (SplitPivotTailField K w emb)) (SplitPivotField K w emb)))) :
    (maximalPfaffianIdeal _ m B).map (coordinateAtOne n).toRingHom =
      extendedIdeal (SplitPivotField K w emb) (weightedSourceIdeal (splitPivotTail K w emb) V) := by
  have hAffine i j : affinePfaffianMatrix (splitPivotTail K w emb) V i j =
      -affinePfaffianMatrix (splitPivotTail K w emb) V j i := by
    change affineCoefficientChange (splitPivotTail K w emb) (C (V i j)) =
      -affineCoefficientChange (splitPivotTail K w emb) (C (V j i))
    rw [hV i j, map_neg, map_neg]
  unfold extendedIdeal weightedSourceIdeal
  rw [pfaffianIdeal_map _ _ _ hB, pfaffianIdeal_map _ _ _ hAffine, hM]

/-- An actual affine quotient can be transported from the original
rational parameter field to its coefficient-separated presentation. -/
def splitPivotAffineQuotientEquiv
    (B : Matrix (Fin (2*m+1)) (Fin (2*m+1)) (Poly (FractionRing (MvPolynomial σ K)) (n+1)))
    (hB : ∀ i j, B i j = -B j i) :
    (Poly (FractionRing (MvPolynomial σ K)) n ⧸
      (maximalPfaffianIdeal _ m B).map (coordinateAtOne n).toRingHom) ≃+*
      (Poly (SplitPivotField K w emb) n ⧸
        (maximalPfaffianIdeal _ m (B.map (MvPolynomial.map (splitPivotFieldEquiv K w emb).toRingHom))).map
          (coordinateAtOne n).toRingHom) := by
  let e := splitPivotFieldEquiv K w emb
  apply Ideal.quotientEquiv _ _ (MvPolynomial.mapEquiv (Fin n) e)
  symm
  change ((maximalPfaffianIdeal _ m B).map (coordinateAtOne n).toRingHom).map
    (MvPolynomial.map (σ := Fin n) e.toRingHom) = _
  rw [Ideal.map_map, coordinateAtOne_map_coefficients, ← Ideal.map_map, pfaffianIdeal_map _ _ _ hB]

end Matrix

section Layouts

variable [CharZero K] (m : ℕ)

theorem fullSplitPivot_pfaffianIdeal_eq_extended
    (w : Upper (2*m+3) → ℕ) (emb : WeightedCoefficientIndex (n+1) w ↪ σ) :
    (maximalPfaffianIdeal _ (m+1)
      (alternatingFromUpper (2*m+3) (weightedEntry w (splitPivotCoefficients K w emb)))).map
        (coordinateAtOne n).toRingHom =
      extendedIdeal (SplitPivotField K w emb) (weightedSourceIdeal (d := m+1)
        (splitPivotTail K w emb) (fullValueMatrix (SplitPivotTailField K w emb) m)) := by
  apply splitPivot_pfaffianIdeal_eq_extended K w emb
  · intro i j
    exact congrArg (fun M => M j i) (alternatingFromUpper_transpose _
      (weightedEntry w (splitPivotCoefficients K w emb)))
  · intro i j
    exact congrArg (fun M => M j i) (alternatingFromUpper_transpose _
      (X : Upper (2*m+3) → MvPolynomial _ (SplitPivotTailField K w emb)))
  · unfold affinePfaffianMatrix fullValueMatrix
    rw [← RingEquiv.coe_toRingHom (affineCoefficientChange (splitPivotTail K w emb))]
    simp only [map_alternatingFromUpper]
    apply congrArg (alternatingFromUpper (2*m+3))
    funext i
    exact coordinateAtOne_weightedEntry_eq_weightedChartPolynomial K w emb i

theorem signedSplitPivot_pfaffianIdeal_eq_extended
    (w : SignedValueIndex m → ℕ) (emb : WeightedCoefficientIndex (n+1) w ↪ σ) :
    (maximalPfaffianIdeal _ (m+1)
      (signedMatrix m (weightedEntry w (splitPivotCoefficients K w emb)))).map
        (coordinateAtOne n).toRingHom =
      extendedIdeal (SplitPivotField K w emb) (weightedSourceIdeal (d := m+1)
        (splitPivotTail K w emb) (signedValueMatrix (SplitPivotTailField K w emb) m)) := by
  apply splitPivot_pfaffianIdeal_eq_extended K w emb
  · intro i j
    exact congrArg (fun M => M j i) (signedMatrix_skew _
      (weightedEntry w (splitPivotCoefficients K w emb)))
  · intro i j
    exact congrArg (fun M => M j i) (signedMatrix_skew _
      (X : SignedValueIndex m → MvPolynomial _ (SplitPivotTailField K w emb)))
  · unfold affinePfaffianMatrix signedValueMatrix
    rw [← RingEquiv.coe_toRingHom (affineCoefficientChange (splitPivotTail K w emb))]
    simp only [map_signedMatrix]
    apply congrArg (signedMatrix m)
    funext i
    exact coordinateAtOne_weightedEntry_eq_weightedChartPolynomial K w emb i

end Layouts

section PointField

variable [CharZero K] (m : ℕ)

theorem fullSplitPivot_affine_isField
    (w : Upper (2*m+3) → ℕ) (emb : WeightedCoefficientIndex 4 w ↪ σ) :
    let F := SplitPivotField K w emb
    let B := alternatingFromUpper (2*m+3) (weightedEntry w (splitPivotCoefficients K w emb))
    let A := Poly F 3 ⧸ (maximalPfaffianIdeal _ (m+1) B).map (coordinateAtOne 3).toRingHom
    Module.Finite F A → Nontrivial A → IsField A := by
  dsimp only
  rw [fullSplitPivot_pfaffianIdeal_eq_extended K m w emb]
  intro hfinite hnontrivial
  let _ : Module.Finite (SplitPivotField K w emb) (FullWeightedPfaffianFibre m (splitPivotTail K w emb)) := hfinite
  let _ : Nontrivial (FullWeightedPfaffianFibre m (splitPivotTail K w emb)) := hnontrivial
  exact fullWeightedPfaffianFibre_isField m (splitPivotTail K w emb)

theorem signedSplitPivot_affine_isField
    (w : SignedValueIndex m → ℕ) (emb : WeightedCoefficientIndex 4 w ↪ σ) :
    let F := SplitPivotField K w emb
    let B := signedMatrix m (weightedEntry w (splitPivotCoefficients K w emb))
    let A := Poly F 3 ⧸ (maximalPfaffianIdeal _ (m+1) B).map (coordinateAtOne 3).toRingHom
    Module.Finite F A → Nontrivial A → IsField A := by
  dsimp only
  rw [signedSplitPivot_pfaffianIdeal_eq_extended K m w emb]
  intro hfinite hnontrivial
  let _ : Module.Finite (SplitPivotField K w emb) (SignedWeightedPfaffianFibre m (splitPivotTail K w emb)) := hfinite
  let _ : Nontrivial (SignedWeightedPfaffianFibre m (splitPivotTail K w emb)) := hnontrivial
  exact signedWeightedPfaffianFibre_isField m (splitPivotTail K w emb)

end PointField

end FrobergFourMixed

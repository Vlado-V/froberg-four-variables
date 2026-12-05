module

public import FrobergFour.IncidenceOverlapPfaffian
public import FrobergFour.IncidenceValueCoordinates
public import FrobergFour.Mixed.PfaffianGenericField
public import FrobergFour.Mixed.PfaffianGenericRank

/-! The independent full alternating value matrix has integral Schur charts
at all permitted pivots. A simultaneous Vandermonde witness gives a point in
every overlap, so the property transports to weighted coefficient fibres. -/

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace FrobergFourMixed

open Matrix MvPolynomial
open FrobergFour.Pfaffian FrobergFour.PfaffianHomotopy FrobergFour.PfaffianResolution
open FrobergFour.Incidence FrobergFour.Incidence.GenericRank

variable (R : Type*) [CommRing R] [Algebra ℚ R]

abbrev FullPfaffianPivot (m : ℕ) := Fin (2*m+3) ≃ Fin (2*m) ⊕ Fin 3

def fullValueMatrix (m : ℕ) :
    Matrix (Fin (2*m+3)) (Fin (2*m+3)) (MvPolynomial (Upper (2*m+3)) R) :=
  alternatingFromUpper _ (fun p => X p)

def fullValuePivot (m : ℕ) (e : FullPfaffianPivot m) :
    MvPolynomial (Upper (2*m+3)) R :=
  ((fullValueMatrix R m).submatrix (fun i => e.symm (.inl i)) (fun i => e.symm (.inl i))).det

abbrev fullValueIdeal (m : ℕ) := weightedValueIdeal (d := m+1) (fullValueMatrix R m)

omit [Algebra ℚ R] in
def repartitionEntryRingEquiv {r s n : ℕ} (e : Fin (r+s) ≃ Fin n) :
    MvPolynomial (EntryIndex r s) R ≃ₐ[R] MvPolynomial (Upper n) R :=
  (signCoordinates (fun p : EntryIndex r s => repartitionSign e p)).trans
    (MvPolynomial.renameEquiv R (globalUpperEquiv e))

omit [Algebra ℚ R] in
@[simp] theorem repartitionEntryRingEquiv_X {r s n : ℕ} (e : Fin (r+s) ≃ Fin n)
    (p : EntryIndex r s) :
    repartitionEntryRingEquiv R e (X p) =
      repartitionEntries e (fun q => (X q : MvPolynomial (Upper n) R)) p := by
  cases hs : repartitionSign e p <;>
    simp [repartitionEntryRingEquiv, signCoordinates, repartitionEntries, hs, globalUpperEquiv]

omit [Algebra ℚ R] in
theorem map_alternatingFromUpper {A B : Type*} [CommRing A] [CommRing B]
    (f : A →+* B) (r : ℕ) (v : Upper r → A) :
    (alternatingFromUpper r v).map f = alternatingFromUpper r (fun i => f (v i)) := by
  funext i j
  by_cases hij : i < j <;> by_cases hji : j < i <;>
    simp [alternatingFromUpper, hij, hji]

def fullValueOrdering (m : ℕ) (e : FullPfaffianPivot m) : Fin (2*m+3) ≃ Fin (2*m+3) :=
  finSumFinEquiv.symm.trans e.symm

omit [Algebra ℚ R] in
theorem fullValueMatrix_repartition (m : ℕ) (e : FullPfaffianPivot m) :
    (independentValueMatrix R m e).map (repartitionEntryRingEquiv R (fullValueOrdering m e)) =
      fullValueMatrix R m := by
  let θ := fullValueOrdering m e
  let v := repartitionEntries θ (fun p : Upper (2*m+3) => (X p : MvPolynomial _ R))
  have he : finSumFinEquiv.trans θ = e.symm := by ext i; simp [θ, fullValueOrdering]
  have h := alternatingFromUpper_repartition θ (fun p : Upper (2*m+3) =>
    (X p : MvPolynomial _ R))
  rw [he] at h
  change (fullValueMatrix R m).submatrix e.symm e.symm =
    Matrix.fromBlocks (blockPivot (2*m) 3 v) (blockCross (2*m) 3 v)
      (-(blockCross (2*m) 3 v).transpose) (blockResidual (2*m) 3 v) at h
  funext i j
  have h' := congrArg (fun M => M (e i) (e j)) h
  simp only [Matrix.submatrix_apply, Equiv.symm_apply_apply] at h'
  rw [h']
  change (repartitionEntryRingEquiv R θ)
      ((Matrix.fromBlocks _ _ _ _) (e i) (e j)) = _
  cases hi : e i with
  | inl i =>
    cases hj : e j with
    | inl j =>
      simp only [Matrix.fromBlocks_apply₁₁, blockPivot, alternatingFromUpper]
      split_ifs <;> simp [v]
    | inr j =>
      simp [blockCross, v]
  | inr i =>
    cases hj : e j with
    | inl j =>
      simp [blockCross, v]
    | inr j =>
      simp only [Matrix.fromBlocks_apply₂₂, blockResidual, alternatingFromUpper]
      split_ifs <;> simp [v]

omit [Algebra ℚ R] in
theorem fullValuePivot_repartition (m : ℕ) (e : FullPfaffianPivot m) :
    repartitionEntryRingEquiv R (fullValueOrdering m e) (independentValuePivot R m).det =
      fullValuePivot R m e := by
  let φ := repartitionEntryRingEquiv R (fullValueOrdering m e)
  rw [show φ (independentValuePivot R m).det = ((independentValuePivot R m).map φ).det
    from φ.toRingHom.map_det _]
  apply congrArg Matrix.det
  funext i j
  have h := congrArg (fun M => M (e.symm (.inl i)) (e.symm (.inl j)))
    (fullValueMatrix_repartition R m e)
  simp only [independentValueMatrix, schurChartMatrix, Matrix.map_apply,
    Matrix.submatrix_apply, Equiv.apply_symm_apply, Matrix.fromBlocks_apply₁₁] at h
  exact h

theorem independentValueIdeal_map_repartition (m : ℕ) (e : FullPfaffianPivot m) :
    (independentValueIdeal R m e).map
      (repartitionEntryRingEquiv R (fullValueOrdering m e)).toRingHom = fullValueIdeal R m := by
  have hs : ∀ i j, independentValueMatrix R m e i j = -independentValueMatrix R m e j i :=
    schurChartMatrix_skew _ m _ _ _ e
      (alternatingFromUpper_transpose _ _) (alternatingFromUpper_transpose _ _)
  unfold independentValueIdeal fullValueIdeal weightedValueIdeal maximalPfaffianIdeal
  rw [Ideal.map_span, ← Set.range_comp]
  apply congrArg Ideal.span
  apply congrArg Set.range
  funext i
  change (repartitionEntryRingEquiv R (fullValueOrdering m e))
    (signedMaximalPfaffians _ (m+1) (independentValueMatrix R m e) i) = _
  calc
    _ = signedMaximalPfaffians _ (m+1)
      ((independentValueMatrix R m e).map
        (repartitionEntryRingEquiv R (fullValueOrdering m e))) i :=
      map_signedMaximalPfaffians _
        (repartitionEntryRingEquiv R (fullValueOrdering m e)).toRingHom (m+1) _ hs i
    _ = _ := congrArg (fun M => signedMaximalPfaffians _ (m+1) M i)
      (fullValueMatrix_repartition R m e)

theorem fullValueChart_isDomain [IsDomain R] (m : ℕ) (e : FullPfaffianPivot m) :
    IsDomain (Localization.Away (Ideal.Quotient.mk (fullValueIdeal R m) (fullValuePivot R m e))) := by
  let I := independentValueIdeal R m e
  let J := fullValueIdeal R m
  let f := Ideal.Quotient.mk I (independentValuePivot R m).det
  let g := Ideal.Quotient.mk J (fullValuePivot R m e)
  let φ := repartitionEntryRingEquiv R (fullValueOrdering m e)
  let q := Ideal.quotientEquiv I J φ.toRingEquiv (independentValueIdeal_map_repartition R m e).symm
  have hfg : q f = g := congrArg (Ideal.Quotient.mk J) (fullValuePivot_repartition R m e)
  let eA : Localization.Away f ≃+* Localization.Away g :=
    IsLocalization.ringEquivOfRingEquiv (M := Submonoid.powers f) (T := Submonoid.powers g)
      _ _ q (by rw [Submonoid.map_powers]; exact congrArg Submonoid.powers hfg)
  let _ := independentValueChartAway_isDomain R m e
  exact eA.symm.toMulEquiv.isDomain _

/-- A common point at which the first generator is a unit and the second is
nonzero proves nonvanishing in the corresponding actual localization. -/
theorem chartImage_ne_zero_of_witness {A K : Type*} [CommRing A] [CommRing K]
    (q : A →+* K) (f g : A) (hf : IsUnit (q f)) (hg : q g ≠ 0) :
    algebraMap A (Localization.Away f) g ≠ 0 := by
  intro hzero
  have h := congrArg (Localization.awayLift q f hf) hzero
  rw [IsLocalization.Away.lift_eq, map_zero] at h
  exact hg h

section FullOverlap

variable {K : Type*} [Field K] [CharZero K]

theorem fullValueCharts_overlap (m : ℕ) (e e' : FullPfaffianPivot m) :
    algebraMap (MvPolynomial (Upper (2*m+3)) K ⧸ fullValueIdeal K m)
      (Localization.Away (Ideal.Quotient.mk (fullValueIdeal K m) (fullValuePivot K m e)))
      (Ideal.Quotient.mk (fullValueIdeal K m) (fullValuePivot K m e')) ≠ 0 := by
  classical
  obtain ⟨M, hM, hPf, hdet⟩ := exists_common_pfaffian_chart_witness K m
  let ev : MvPolynomial (Upper (2*m+3)) K →+* K :=
    MvPolynomial.eval (fun p => M p.val.1 p.val.2)
  have hEval : (fullValueMatrix K m).map ev = M := by
    rw [fullValueMatrix, map_alternatingFromUpper]
    funext i j
    rcases lt_trichotomy i j with hij | rfl | hji
    · simp [alternatingFromUpper, hij, ev]
    · have hd := congrArg (fun A => A i i) hM
      change M i i = -M i i at hd
      have hz : M i i = 0 := by linear_combination (norm := ring_nf) hd / 2
      simp [alternatingFromUpper, hz]
    · have hs := congrArg (fun A => A i j) hM
      change M j i = -M i j at hs
      simp [alternatingFromUpper, not_lt_of_gt hji, hji, ev, hs]
  have hV : ∀ i j, fullValueMatrix K m i j = -fullValueMatrix K m j i :=
    fun i j => congrArg (fun A => A j i) (alternatingFromUpper_transpose _ _)
  let q : (MvPolynomial (Upper (2*m+3)) K ⧸ fullValueIdeal K m) →+* K :=
    Ideal.Quotient.lift _ ev (by
      change fullValueIdeal K m ≤ RingHom.ker ev
      apply Ideal.span_le.mpr
      rintro _ ⟨i, rfl⟩
      change ev (signedMaximalPfaffians _ (m+1) (fullValueMatrix K m) i) = 0
      rw [map_signedMaximalPfaffians _ ev (m+1) _ hV i]
      change signedMaximalPfaffians K (m+1) ((fullValueMatrix K m).map ev) i = 0
      rw [hEval]
      exact hPf i)
  have hx (p : FullPfaffianPivot m) :
      q (Ideal.Quotient.mk (fullValueIdeal K m) (fullValuePivot K m p)) ≠ 0 := by
    change ev (fullValuePivot K m p) ≠ 0
    rw [fullValuePivot, RingHom.map_det]
    have h := congrArg (fun B : Matrix (Fin (2*m+3)) (Fin (2*m+3)) K =>
      B.submatrix (fun i : Fin (2*m) => p.symm (.inl i)) (fun i : Fin (2*m) => p.symm (.inl i))) hEval
    change (((fullValueMatrix K m).map ev).submatrix
      (fun i : Fin (2*m) => p.symm (.inl i))
      (fun i : Fin (2*m) => p.symm (.inl i))).det ≠ 0
    rw [h]
    exact hdet _ (p.symm.injective.comp Sum.inl_injective)
  exact chartImage_ne_zero_of_witness q _ _ (isUnit_iff_ne_zero.mpr (hx e)) (hx e')

end FullOverlap

end FrobergFourMixed

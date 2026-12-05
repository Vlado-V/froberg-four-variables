module

public import FrobergFour.Mixed.SignedPfaffianValue

/-! On each balanced signed chart the three independent residual values
are polynomial variables over the other value coordinates. -/

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace FrobergFourMixed

open Matrix MvPolynomial
open FrobergFour.Pfaffian FrobergFour.PfaffianHomotopy FrobergFour.PfaffianResolution
open FrobergFour.Incidence FrobergFour.Incidence.GenericRank

abbrev SignedPositiveBase (h : ℕ) := Upper h ⊕ (Fin h × Fin 3)

abbrev SignedBaseIndex (h : ℕ) := SignedPositiveBase h ⊕ SignedCross h

abbrev SignedValueBase (R : Type*) [CommRing R] (h : ℕ) :=
  MvPolynomial (SignedBaseIndex h) R

section Coordinates

variable (R : Type*) [CommRing R]

def signedPositiveOrdering (h : ℕ) (e : SignedPfaffianPivot h) : Fin (h+3) ≃ Fin (h+3) :=
  finSumFinEquiv.symm.trans e.symm

def signedRepartitionEquiv (h : ℕ) (e : SignedPfaffianPivot h) :
    MvPolynomial (EntryIndex h 3 ⊕ SignedCross h) R ≃ₐ[R]
      MvPolynomial (SignedValueIndex h) R :=
  (signCoordinates (fun p : EntryIndex h 3 ⊕ SignedCross h =>
    p.elim (repartitionSign (signedPositiveOrdering h e)) (fun _ => false))).trans
    (renameEquiv R (Equiv.sumCongr (globalUpperEquiv (signedPositiveOrdering h e)) (Equiv.refl _)))

def signedResidualReshuffle (h : ℕ) :
    EntryIndex h 3 ⊕ SignedCross h ≃ Upper 3 ⊕ SignedBaseIndex h :=
  ((Equiv.sumCongr (Equiv.sumComm (SignedPositiveBase h) (Upper 3)) (Equiv.refl _)).trans
    (Equiv.sumAssoc (Upper 3) (SignedPositiveBase h) (SignedCross h)))

def signedSeparateEquiv (h : ℕ) :
    MvPolynomial (EntryIndex h 3 ⊕ SignedCross h) R ≃ₐ[R]
      MvPolynomial (Fin 3) (SignedValueBase R h) :=
  (renameEquiv R (signedResidualReshuffle h)).trans
    ((sumAlgEquiv R (Upper 3) (SignedBaseIndex h)).trans
      ((renameEquiv (SignedValueBase R h) threeUpperEquiv.symm).restrictScalars R))

@[simp] theorem signedSeparateEquiv_positive_base (h : ℕ) (i : SignedPositiveBase h) :
    signedSeparateEquiv R h (X (.inl (.inl i))) = C (X (.inl i)) := by
  simp [signedSeparateEquiv, signedResidualReshuffle, renameEquiv_apply]

@[simp] theorem signedSeparateEquiv_cross (h : ℕ) (i : SignedCross h) :
    signedSeparateEquiv R h (X (.inr i)) = C (X (.inr i)) := by
  simp [signedSeparateEquiv, signedResidualReshuffle, renameEquiv_apply]

@[simp] theorem signedSeparateEquiv_residual (h : ℕ) (i : Fin 3) :
    signedSeparateEquiv R h (X (.inl (.inr (threeUpper i)))) = X i := by
  change signedSeparateEquiv R h (X (.inl (.inr (threeUpperEquiv i)))) = X i
  simp [signedSeparateEquiv, signedResidualReshuffle, renameEquiv_apply]

def signedPivotValueEquiv (h : ℕ) (e : SignedPfaffianPivot h) :
    MvPolynomial (SignedValueIndex h) R ≃ₐ[R]
      MvPolynomial (Fin 3) (SignedValueBase R h) :=
  (signedRepartitionEquiv R h e).symm.trans (signedSeparateEquiv R h)

@[simp] theorem signedRepartitionEquiv_cross (h : ℕ) (e : SignedPfaffianPivot h)
    (i : SignedCross h) :
    signedRepartitionEquiv R h e (X (.inr i)) = X (.inr i) := by
  simp [signedRepartitionEquiv, signCoordinates, renameEquiv_apply]

@[simp] theorem signedPivotValueEquiv_cross (h : ℕ) (e : SignedPfaffianPivot h)
    (i : SignedCross h) :
    signedPivotValueEquiv R h e (X (.inr i)) = C (X (.inr i)) := by
  change signedSeparateEquiv R h ((signedRepartitionEquiv R h e).symm (X (.inr i))) = _
  rw [← signedRepartitionEquiv_cross R h e i, AlgEquiv.symm_apply_apply, signedSeparateEquiv_cross]

theorem signedRepartitionEquiv_positive (h : ℕ) (e : SignedPfaffianPivot h)
    (i : EntryIndex h 3) :
    signedRepartitionEquiv R h e (X (.inl i)) =
      repartitionEntries (signedPositiveOrdering h e) (fun a => (X (.inl a) :
        MvPolynomial (SignedValueIndex h) R)) i := by
  cases hi : repartitionSign (signedPositiveOrdering h e) i <;>
    simp [signedRepartitionEquiv, signCoordinates, renameEquiv_apply, repartitionEntries, hi,
      globalUpperEquiv]

theorem signedPositive_repartition (h : ℕ) (e : SignedPfaffianPivot h) :
    ((alternatingFromUpper (h+3) (fun a => (X (.inl a) : MvPolynomial (SignedValueIndex h) R))).submatrix
      e.symm e.symm).map (signedPivotValueEquiv R h e) =
        Matrix.fromBlocks
          ((blockPivot h 3 (fun i => X (.inl i) : EntryIndex h 3 → _)).map (signedSeparateEquiv R h))
          ((blockCross h 3 (fun i => X (.inl i) : EntryIndex h 3 → _)).map (signedSeparateEquiv R h))
          (-((blockCross h 3 (fun i => X (.inl i) : EntryIndex h 3 → _)).map (signedSeparateEquiv R h)).transpose)
          ((blockResidual h 3 (fun i => X (.inl i) : EntryIndex h 3 → _)).map (signedSeparateEquiv R h)) := by
  let θ := signedPositiveOrdering h e
  have hs : finSumFinEquiv.trans θ = e.symm := by
    ext i
    simp [θ, signedPositiveOrdering]
  rw [← hs, alternatingFromUpper_repartition]
  have hv (i : EntryIndex h 3) :
      signedPivotValueEquiv R h e
        (repartitionEntries θ (fun a => (X (.inl a) : MvPolynomial (SignedValueIndex h) R)) i) =
        signedSeparateEquiv R h (X (.inl i)) := by
    rw [← signedRepartitionEquiv_positive R h e i]
    simp [signedPivotValueEquiv]
  funext i j
  rcases i with i|i <;> rcases j with j|j
  · simp only [Matrix.map_apply, Matrix.fromBlocks_apply₁₁, blockPivot, alternatingFromUpper]
    split_ifs <;> simp [hv]
  · simp [blockCross, hv]
  · simp [blockCross, hv]
  · simp only [Matrix.map_apply, Matrix.fromBlocks_apply₂₂, blockResidual, alternatingFromUpper]
    split_ifs <;> simp [hv]

def signedChartPosPivot (h : ℕ) : Matrix (Fin h) (Fin h) (SignedValueBase R h) :=
  alternatingFromUpper h (fun a => X (.inl (.inl a)))

def signedChartPosCross (h : ℕ) : Matrix (Fin h) (Fin 3) (SignedValueBase R h) :=
  fun i j => X (.inl (.inr (i,j)))

def signedChartNegCross (h : ℕ) (e : SignedPfaffianPivot h) :
    Matrix (Fin h) (Fin 3) (SignedValueBase R h) :=
  fun i j => -X (.inr (e.symm (.inr j),i))

def signedChartSquareCross (h : ℕ) (e : SignedPfaffianPivot h) :
    Matrix (Fin h) (Fin h) (SignedValueBase R h) :=
  fun i j => X (.inr (e.symm (.inl i),j))

def signedChartPivot (h : ℕ) (e : SignedPfaffianPivot h) :
    Matrix (Fin (2*h)) (Fin (2*h)) (SignedValueBase R h) :=
  (Matrix.fromBlocks (signedChartPosPivot R h) (signedChartSquareCross R h e)
    (-(signedChartSquareCross R h e).transpose) (0 : Matrix (Fin h) (Fin h) _)).submatrix
      (evenSplit h) (evenSplit h)

def signedChartCross (h : ℕ) (e : SignedPfaffianPivot h) :
    Matrix (Fin (2*h)) (Fin 3) (SignedValueBase R h) :=
  fun i j => (evenSplit h i).elim (fun a => signedChartPosCross R h a j)
    (fun a => signedChartNegCross R h e a j)

theorem signedChartPivot_skew (h : ℕ) (e : SignedPfaffianPivot h) :
    (signedChartPivot R h e).transpose = -(signedChartPivot R h e) := by
  have hA := alternatingFromUpper_transpose h (fun a => X (.inl (.inl a)) :
    Upper h → SignedValueBase R h)
  funext i j
  have hab (a b : Fin h) := congrArg (fun M => M a b) hA
  cases hi : evenSplit h i <;> cases hj : evenSplit h j <;>
    simp [signedChartPivot, hi, hj]
  exact hab _ _

theorem signedValueMatrix_split (h : ℕ) (e : SignedPfaffianPivot h) :
    (signedValueMatrix R h).map (signedPivotValueEquiv R h e) =
      polynomialSchurChartMatrix (SignedValueBase R h) h
        (signedChartPivot R h e) (signedChartCross R h e) (signedPivotOrdering h e) := by
  let E := MvPolynomial (Fin 3) (SignedValueBase R h)
  let L := signedPositive_repartition R h e
  have h11 (a b : Fin h) :
      signedPivotValueEquiv R h e
        (alternatingFromUpper (h+3) ((X : SignedValueIndex h → MvPolynomial (SignedValueIndex h) R) ∘ Sum.inl)
          (e.symm (.inl a)) (e.symm (.inl b))) = C (signedChartPosPivot R h a b) := by
    have H := congrArg (fun M : Matrix (Fin h ⊕ Fin 3) (Fin h ⊕ Fin 3) E =>
      M (.inl a) (.inl b)) L
    simp only [Matrix.map_apply, Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₁] at H
    change signedPivotValueEquiv R h e
        (alternatingFromUpper (h+3) (fun p => (X (.inl p) : MvPolynomial (SignedValueIndex h) R))
          (e.symm (.inl a)) (e.symm (.inl b))) = _
    rw [H]
    simp only [signedChartPosPivot, blockPivot, alternatingFromUpper]
    split_ifs <;> simp
  have h12 (a : Fin h) (b : Fin 3) :
      signedPivotValueEquiv R h e
        (alternatingFromUpper (h+3) ((X : SignedValueIndex h → MvPolynomial (SignedValueIndex h) R) ∘ Sum.inl)
          (e.symm (.inl a)) (e.symm (.inr b))) = C (signedChartPosCross R h a b) := by
    have H := congrArg (fun M : Matrix (Fin h ⊕ Fin 3) (Fin h ⊕ Fin 3) E =>
      M (.inl a) (.inr b)) L
    simp [blockCross] at H
    exact H
  have h22 (a b : Fin 3) :
      signedPivotValueEquiv R h e
        (alternatingFromUpper (h+3) ((X : SignedValueIndex h → MvPolynomial (SignedValueIndex h) R) ∘ Sum.inl)
          (e.symm (.inr a)) (e.symm (.inr b))) =
        alternatingThree (X 0) (X 1) (X 2) a b := by
    have H := congrArg (fun M : Matrix (Fin h ⊕ Fin 3) (Fin h ⊕ Fin 3) E =>
      M (.inr a) (.inr b)) L
    simp only [Matrix.map_apply, Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₂] at H
    change signedPivotValueEquiv R h e
        (alternatingFromUpper (h+3) (fun p => (X (.inl p) : MvPolynomial (SignedValueIndex h) R))
          (e.symm (.inr a)) (e.symm (.inr b))) = _
    rw [H]
    have h0 : signedSeparateEquiv R h (X (.inl (.inr ⟨(0, 1), by decide⟩))) = X 0 :=
      signedSeparateEquiv_residual R h 0
    have h1 : signedSeparateEquiv R h (X (.inl (.inr ⟨(0, 2), by decide⟩))) = X 1 :=
      signedSeparateEquiv_residual R h 1
    have h2 : signedSeparateEquiv R h (X (.inl (.inr ⟨(1, 2), by decide⟩))) = X 2 :=
      signedSeparateEquiv_residual R h 2
    fin_cases a <;> fin_cases b <;>
      simp [blockResidual, alternatingFromUpper, alternatingThree, h0, h1, h2]
  let f := signedPivotOrdering h e
  have H : ((signedValueMatrix R h).map (signedPivotValueEquiv R h e)).submatrix f.symm f.symm =
      Matrix.fromBlocks ((signedChartPivot R h e).map C) ((signedChartCross R h e).map C)
        (-((signedChartCross R h e).map C).transpose)
        (alternatingThree (X 0) (X 1) (X 2) : Matrix (Fin 3) (Fin 3) E) := by
    funext i j
    rcases i with i|i <;> rcases j with j|j
    · cases hi : evenSplit h i <;> cases hj : evenSplit h j <;>
        simp [f, signedValueMatrix, signedMatrix, signedCross, signedChartPivot,
          signedChartSquareCross, hi, hj, h11]
    · cases hi : evenSplit h i <;>
        simp [f, signedValueMatrix, signedMatrix, signedCross, signedChartCross,
          signedChartPosCross, signedChartNegCross, hi, h12]
    · have hS (a : Fin 3) (b : Fin h) :
          alternatingFromUpper (h+3) ((X : SignedValueIndex h → MvPolynomial (SignedValueIndex h) R) ∘ Sum.inl)
            (e.symm (.inr a)) (e.symm (.inl b)) =
          -alternatingFromUpper (h+3) ((X : SignedValueIndex h → MvPolynomial (SignedValueIndex h) R) ∘ Sum.inl)
            (e.symm (.inl b)) (e.symm (.inr a)) :=
        congrArg (fun M => M (e.symm (.inl b)) (e.symm (.inr a)))
          (alternatingFromUpper_transpose (h+3) _)
      cases hj : evenSplit h j <;>
        simp [f, signedValueMatrix, signedMatrix, signedCross, signedChartCross,
          signedChartPosCross, signedChartNegCross, hj, h12, hS]
    · simp [f, signedValueMatrix, signedMatrix, h22]
  funext i j
  have H' := congrArg (fun M : Matrix _ _ E => M (f i) (f j)) H
  simpa [polynomialSchurChartMatrix, schurChartMatrix, f] using H'

theorem signedChartPivot_det_ne_zero [IsDomain R] (h : ℕ) (e : SignedPfaffianPivot h) :
    (signedChartPivot R h e).det ≠ 0 := by
  rw [signedChartPivot, Matrix.det_submatrix_equiv_self]
  apply det_balancedSignedBlock_ne_zero
  let ev : SignedValueBase R h →+* R := MvPolynomial.eval
    (Sum.elim (fun _ => 0) (fun ij => if e ij.1 = .inl ij.2 then 1 else 0))
  have hId : (signedChartSquareCross R h e).map ev = 1 := by
    funext i j
    simp [signedChartSquareCross, ev, Matrix.one_apply, eq_comm]
  intro hz
  have hz' := congrArg ev hz
  change ev (signedChartSquareCross R h e).det = ev 0 at hz'
  rw [ev.map_det, map_zero] at hz'
  change ((signedChartSquareCross R h e).map ev).det = 0 at hz'
  simp [hId] at hz'

end Coordinates

variable (R : Type*) [CommRing R] [Algebra ℚ R]

theorem signedValueIdeal_split (h : ℕ) (e : SignedPfaffianPivot h) :
    (signedValueIdeal R h).map (signedPivotValueEquiv R h e).toRingHom =
      polynomialPfaffianChartIdeal (SignedValueBase R h) h
        (signedChartPivot R h e) (signedChartCross R h e) (signedPivotOrdering h e) := by
  change (Ideal.span (Set.range (signedMaximalPfaffians _ (h+1) (signedValueMatrix R h)))).map
      _ = Ideal.span (Set.range (signedMaximalPfaffians _ (h+1) _))
  rw [Ideal.map_span, ← Set.range_comp]
  apply congrArg Ideal.span
  apply congrArg Set.range
  funext i
  have hV (i j) : signedValueMatrix R h i j = -signedValueMatrix R h j i :=
    congrArg (fun M => M j i) (signedMatrix_skew h X)
  calc
    _ = signedMaximalPfaffians _ (h+1)
      ((signedValueMatrix R h).map (signedPivotValueEquiv R h e)) i :=
      map_signedMaximalPfaffians _ (signedPivotValueEquiv R h e).toRingHom (h+1) _ hV i
    _ = _ := congrArg (fun M => signedMaximalPfaffians _ (h+1) M i) (signedValueMatrix_split R h e)

omit [Algebra ℚ R] in
theorem signedValuePivot_split (h : ℕ) (e : SignedPfaffianPivot h) :
    signedPivotValueEquiv R h e (signedValuePivot R h e) = C (signedChartPivot R h e).det := by
  let φ := signedPivotValueEquiv R h e
  let f := fun i : Fin (2*h) => (signedPivotOrdering h e).symm (.inl i)
  have hφ : φ.toRingHom.mapMatrix ((signedValueMatrix R h).submatrix f f) =
      C.mapMatrix (signedChartPivot R h e) := by
    funext i j
    have h' := congrArg (fun M : Matrix (Fin (2*h+3)) (Fin (2*h+3))
        (MvPolynomial (Fin 3) (SignedValueBase R h)) => M (f i) (f j)) (signedValueMatrix_split R h e)
    simpa [polynomialSchurChartMatrix, schurChartMatrix, f, φ] using h'
  calc
    _ = (φ.toRingHom.mapMatrix ((signedValueMatrix R h).submatrix f f)).det :=
      φ.toRingHom.map_det _
    _ = (C.mapMatrix (signedChartPivot R h e)).det := congrArg Matrix.det hφ
    _ = _ := (C.map_det _).symm

theorem signedValueChart_isDomain [IsDomain R] (h : ℕ) (e : SignedPfaffianPivot h) :
    IsDomain (Localization.Away (Ideal.Quotient.mk (signedValueIdeal R h) (signedValuePivot R h e))) := by
  let S := SignedValueBase R h
  let A := signedChartPivot R h e
  let B := signedChartCross R h e
  let I := signedValueIdeal R h
  let J := polynomialPfaffianChartIdeal S h A B (signedPivotOrdering h e)
  let f := Ideal.Quotient.mk I (signedValuePivot R h e)
  let g := Ideal.Quotient.mk J (C A.det)
  let φ := signedPivotValueEquiv R h e
  let q := Ideal.quotientEquiv I J φ.toRingEquiv (signedValueIdeal_split R h e).symm
  have hfg : q f = g := congrArg (Ideal.Quotient.mk J) (signedValuePivot_split R h e)
  let eA : Localization.Away f ≃+* Localization.Away g :=
    IsLocalization.ringEquivOfRingEquiv (M := Submonoid.powers f) (T := Submonoid.powers g)
      _ _ q (by rw [Submonoid.map_powers]; exact congrArg Submonoid.powers hfg)
  let _ := polynomialPfaffianChartAway_isDomain S h A B (signedPivotOrdering h e)
    (signedChartPivot_skew R h e) (signedChartPivot_det_ne_zero R h e)
  exact eA.toMulEquiv.isDomain _

end FrobergFourMixed

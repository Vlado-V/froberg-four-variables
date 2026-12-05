module

public import FrobergFour.IncidenceParameterEquiv
public import FrobergFour.IncidencePfaffianChart
public import FrobergFour.IncidenceOverlap
public import FrobergFour.IncidenceLocalization

/- Reused from the earlier equal-degree Fröberg development by Vlado Vojdanovski. -/

@[expose] public section

/-!
The final split of independent matrix-value coordinates into three residual
variables and the remaining pivot/off-block coefficient variables.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace FrobergFour.Incidence

open MvPolynomial
open GenericRank

def threeUpper : Fin 3 → Upper 3 :=
  ![⟨(0, 1), by decide⟩, ⟨(0, 2), by decide⟩, ⟨(1, 2), by decide⟩]

def threeUpperEquiv : Fin 3 ≃ Upper 3 := Equiv.ofBijective threeUpper (by
  constructor
  · intro i j h
    fin_cases i <;> fin_cases j <;> first
      | rfl
      | have hh := congrArg (fun p : Upper 3 => p.val) h
        norm_num [threeUpper] at hh
  · rintro ⟨⟨i, j⟩, hij⟩
    fin_cases i <;> fin_cases j <;> norm_num at hij
    all_goals first | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩ | exact ⟨2, rfl⟩)

abbrev ValueBaseIndex (m : ℕ) := Upper (2*m) ⊕ (Fin (2*m) × Fin 3)
abbrev ValueBase (R : Type*) [CommRing R] (m : ℕ) := MvPolynomial (ValueBaseIndex m) R

variable (R : Type*) [CommRing R]

/-- Three residual upper entries become `X₀,X₁,X₂`; all pivot/off-block
entries become independent variables in the coefficient ring. -/
def valueCoordinateEquiv (m : ℕ) :
    MvPolynomial (EntryIndex (2*m) 3) R ≃ₐ[R] MvPolynomial (Fin 3) (ValueBase R m) :=
  (MvPolynomial.renameEquiv R (Equiv.sumComm (ValueBaseIndex m) (Upper 3))).trans
    ((MvPolynomial.sumAlgEquiv R (Upper 3) (ValueBaseIndex m)).trans
      ((MvPolynomial.renameEquiv (ValueBase R m) threeUpperEquiv.symm).restrictScalars R))

@[simp] theorem valueCoordinateEquiv_base (m : ℕ) (b : ValueBaseIndex m) :
    valueCoordinateEquiv R m (X (Sum.inl b)) = C (X b) := by
  simp [valueCoordinateEquiv, MvPolynomial.renameEquiv_apply]

@[simp] theorem valueCoordinateEquiv_residual (m : ℕ) (i : Fin 3) :
    valueCoordinateEquiv R m (X (Sum.inr (threeUpper i))) = X i := by
  change valueCoordinateEquiv R m (X (Sum.inr (threeUpperEquiv i))) = X i
  simp [valueCoordinateEquiv, MvPolynomial.renameEquiv_apply]

def valuePivot (m : ℕ) : Matrix (Fin (2*m)) (Fin (2*m)) (ValueBase R m) :=
  alternatingFromUpper (2*m) (fun p => X (Sum.inl p))

def valueOffBlock (m : ℕ) : Matrix (Fin (2*m)) (Fin 3) (ValueBase R m) :=
  fun i j => X (Sum.inr (i, j))

/-- The completely independent alternating-value matrix in a chosen
principal block order. -/
def independentValueMatrix (m : ℕ)
    (e : Fin (2*m+3) ≃ Fin (2*m) ⊕ Fin 3) :
    Matrix (Fin (2*m+3)) (Fin (2*m+3)) (MvPolynomial (EntryIndex (2*m) 3) R) :=
  schurChartMatrix (MvPolynomial (EntryIndex (2*m) 3) R) m
    (alternatingFromUpper (2*m) (fun p => X (Sum.inl (Sum.inl p))))
    (fun i j => X (Sum.inl (Sum.inr (i, j))))
    (alternatingFromUpper 3 (fun p => X (Sum.inr p))) e

/-- The independent-value matrix becomes precisely the actual polynomial
Schur chart used by the ideal and localization theorems. -/
theorem valueCoordinateEquiv_matrix (m : ℕ)
    (e : Fin (2*m+3) ≃ Fin (2*m) ⊕ Fin 3) :
    (independentValueMatrix R m e).map (valueCoordinateEquiv R m) =
      polynomialSchurChartMatrix (ValueBase R m) m (valuePivot R m) (valueOffBlock R m) e := by
  funext i j
  change valueCoordinateEquiv R m
    (Matrix.fromBlocks
      (alternatingFromUpper (2*m) (fun p => X (Sum.inl (Sum.inl p))))
      (fun a b => X (Sum.inl (Sum.inr (a, b))))
      (-Matrix.transpose ((fun a b => X (Sum.inl (Sum.inr (a, b)))) :
        Matrix (Fin (2*m)) (Fin 3) (MvPolynomial (EntryIndex (2*m) 3) R)))
      (alternatingFromUpper 3 (fun p => X (Sum.inr p))) (e i) (e j)) =
        Matrix.fromBlocks ((valuePivot R m).map C) ((valueOffBlock R m).map C)
          (-((valueOffBlock R m).map C).transpose)
          (alternatingThree (X 0) (X 1) (X 2)) (e i) (e j)
  cases hi : e i with
  | inl a =>
    cases hj : e j with
    | inl b =>
      by_cases hab : a < b <;> by_cases hba : b < a <;>
        simp [valuePivot, alternatingFromUpper, hab, hba]
    | inr b => simp [valueOffBlock]
  | inr a =>
    cases hj : e j with
    | inl b => simp [valueOffBlock]
    | inr b =>
      have h0 : valueCoordinateEquiv R m (X (Sum.inr ⟨(0, 1), by decide⟩)) = X 0 :=
        valueCoordinateEquiv_residual R m 0
      have h1 : valueCoordinateEquiv R m (X (Sum.inr ⟨(0, 2), by decide⟩)) = X 1 :=
        valueCoordinateEquiv_residual R m 1
      have h2 : valueCoordinateEquiv R m (X (Sum.inr ⟨(1, 2), by decide⟩)) = X 2 :=
        valueCoordinateEquiv_residual R m 2
      fin_cases a <;> fin_cases b <;>
        simp [alternatingFromUpper, alternatingThree, h0, h1, h2]

variable [Algebra ℚ R]

theorem valuePivot_det_ne_zero [Nontrivial R] (m : ℕ) : (valuePivot R m).det ≠ 0 := by
  let φ : ℚ →+* R := algebraMap ℚ R
  let J : Matrix (Fin (2*m)) (Fin (2*m)) R := (standardAlternating ℚ m).map φ
  have hJskew : J.transpose = -J := by
    funext i j
    change φ (standardAlternating ℚ m j i) = -φ (standardAlternating ℚ m i j)
    rw [show standardAlternating ℚ m j i = -standardAlternating ℚ m i j from
      congrArg (fun M => M i j) (standardAlternating_transpose ℚ m), map_neg]
  have hJdiag (i) : J i i = 0 := by
    change φ (standardAlternating ℚ m i i) = 0
    rw [skew_diag_zero _ (standardAlternating_transpose ℚ m), map_zero]
  have hJunit : IsUnit J := (standardAlternating_isUnit ℚ m).map φ.mapMatrix
  have hJdet : J.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det J).mp hJunit).ne_zero
  let ev : ValueBase R m →+* R := MvPolynomial.eval
    (Sum.elim (fun p : Upper (2*m) => J p.val.1 p.val.2) (fun _ => 0))
  have hmap : (valuePivot R m).map ev = J := by
    funext i j
    rcases lt_trichotomy i j with hij | rfl | hji
    · simp [valuePivot, alternatingFromUpper, hij, ev]
    · simp [valuePivot, alternatingFromUpper, hJdiag]
    · simp only [valuePivot, alternatingFromUpper, hji, not_lt_of_gt hji,
        dite_false, dite_true, Matrix.map_apply, map_neg, ev, eval_X, Sum.elim_inl]
      exact (congrArg (fun M => M j i) hJskew).symm
  intro hz
  have h := congrArg ev hz
  have hd : ev ((valuePivot R m).det) = J.det := by
    calc
      _ = (ev.mapMatrix (valuePivot R m)).det := ev.map_det _
      _ = J.det := congrArg Matrix.det hmap
  exact hJdet (hd.symm.trans (h.trans (map_zero ev)))

def independentValueIdeal (m : ℕ) (e : Fin (2*m+3) ≃ Fin (2*m) ⊕ Fin 3) :
    Ideal (MvPolynomial (EntryIndex (2*m) 3) R) :=
  Ideal.span (Set.range (Pfaffian.signedMaximalPfaffians _ (m+1) (independentValueMatrix R m e)))

theorem valueCoordinateEquiv_ideal (m : ℕ)
    (e : Fin (2*m+3) ≃ Fin (2*m) ⊕ Fin 3) :
    (independentValueIdeal R m e).map (valueCoordinateEquiv R m).toRingHom =
      polynomialPfaffianChartIdeal (ValueBase R m) m (valuePivot R m) (valueOffBlock R m) e := by
  have hM := schurChartMatrix_skew (MvPolynomial (EntryIndex (2*m) 3) R) m
    (alternatingFromUpper (2*m) (fun p => X (Sum.inl (Sum.inl p))))
    (fun i j => X (Sum.inl (Sum.inr (i, j))))
    (alternatingFromUpper 3 (fun p => X (Sum.inr p))) e
    (alternatingFromUpper_transpose _ _) (alternatingFromUpper_transpose _ _)
  change ∀ i j, independentValueMatrix R m e i j = -independentValueMatrix R m e j i at hM
  unfold independentValueIdeal polynomialPfaffianChartIdeal
  rw [Ideal.map_span, ← Set.range_comp]
  congr 1
  apply congrArg Set.range
  funext i
  simp only [Function.comp_apply]
  have hn := PfaffianHomotopy.map_signedMaximalPfaffians _
    (valueCoordinateEquiv R m).toRingHom (m+1) (independentValueMatrix R m e) hM i
  calc
    _ = Pfaffian.signedMaximalPfaffians _ (m+1)
      ((independentValueMatrix R m e).map (valueCoordinateEquiv R m)) i := hn
    _ = _ := congrArg (fun M => Pfaffian.signedMaximalPfaffians _ (m+1) M i)
      (valueCoordinateEquiv_matrix R m e)

def valueQuotientEquiv (m : ℕ) (e : Fin (2*m+3) ≃ Fin (2*m) ⊕ Fin 3) :
    (MvPolynomial (EntryIndex (2*m) 3) R ⧸ independentValueIdeal R m e) ≃ₐ[R]
      (MvPolynomial (Fin 3) (ValueBase R m) ⧸
        polynomialPfaffianChartIdeal (ValueBase R m) m (valuePivot R m) (valueOffBlock R m) e) :=
  Ideal.quotientEquivAlg _ _ (valueCoordinateEquiv R m) (valueCoordinateEquiv_ideal R m e).symm

def independentValuePivot (m : ℕ) :
    Matrix (Fin (2*m)) (Fin (2*m)) (MvPolynomial (EntryIndex (2*m) 3) R) :=
  alternatingFromUpper (2*m) (fun p => X (Sum.inl (Sum.inl p)))

omit [Algebra ℚ R] in
theorem valueCoordinateEquiv_pivot_det (m : ℕ) :
    valueCoordinateEquiv R m (independentValuePivot R m).det = C (valuePivot R m).det := by
  have hm : (independentValuePivot R m).map (valueCoordinateEquiv R m) =
      (valuePivot R m).map C := by
    funext i j
    by_cases hij : i < j <;> by_cases hji : j < i <;>
      simp [independentValuePivot, valuePivot, alternatingFromUpper, hij, hji]
  calc
    _ = ((valueCoordinateEquiv R m).toRingHom.mapMatrix (independentValuePivot R m)).det :=
      (valueCoordinateEquiv R m).toRingHom.map_det _
    _ = ((valuePivot R m).map C).det := congrArg Matrix.det hm
    _ = _ := (C.map_det _).symm

/-- The actual universal independent-entry Pfaffian quotient has a domain
principal-open ring at every chosen top pivot. -/
theorem independentValueChartAway_isDomain [IsDomain R] (m : ℕ)
    (e : Fin (2*m+3) ≃ Fin (2*m) ⊕ Fin 3) :
    IsDomain (Localization.Away (Ideal.Quotient.mk (independentValueIdeal R m e)
      (independentValuePivot R m).det)) := by
  let I := independentValueIdeal R m e
  let J := polynomialPfaffianChartIdeal (ValueBase R m) m (valuePivot R m) (valueOffBlock R m) e
  let f := Ideal.Quotient.mk I (independentValuePivot R m).det
  let g := Ideal.Quotient.mk J (C (valuePivot R m).det)
  let q := valueQuotientEquiv R m e
  have hfg : q f = g := by
    change Ideal.Quotient.mk J (valueCoordinateEquiv R m (independentValuePivot R m).det) = _
    rw [valueCoordinateEquiv_pivot_det]
  let : IsDomain (Localization.Away g) := polynomialPfaffianChartAway_isDomain
    (ValueBase R m) m (valuePivot R m) (valueOffBlock R m) e
      (alternatingFromUpper_transpose _ _) (valuePivot_det_ne_zero R m)
  let lq : Localization.Away f ≃+* Localization.Away g :=
    IsLocalization.ringEquivOfRingEquiv (M := Submonoid.powers f) (T := Submonoid.powers g)
      (Localization.Away f) (Localization.Away g) q.toRingEquiv (by
        rw [Submonoid.map_powers]
        exact congrArg Submonoid.powers hfg)
  exact lq.toMulEquiv.isDomain _

end FrobergFour.Incidence

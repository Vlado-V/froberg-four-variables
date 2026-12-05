module

public import FrobergFour.Mixed.GenericFibre
public import FrobergFour.Mixed.LefschetzAdjoin
public import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Algebra.CharP.Algebra

/-! The mixed-degree generic formula for four and five generators. The
degreewise induction uses the dimension bound for adjoining one form and
the coordinate-power and Lefschetz specializations. -/

@[expose] public section

noncomputable section

namespace FrobergFourMixed

open MvPolynomial

universe u

variable {n r : ℕ}

abbrev castMonomial {s t : ℕ} (h : s = t) :
    Sym (Fin n) s ≃ Sym (Fin n) t := Equiv.cast (congrArg (Sym (Fin n)) h)

/-- Coefficients of the retained forms are among the independent coefficients
of the extended tuple. -/
def appendCoefficientIndex (n : ℕ) (d : Fin r → ℕ) (k : ℕ) :
    CoefficientIndex n d ↪ CoefficientIndex n (appendDegrees d k) where
  toFun im := ⟨im.1.castSucc, castMonomial (appendDegrees_castSucc d k im.1).symm im.2⟩
  inj' := by
    rintro ⟨i,m⟩ ⟨j,p⟩ h
    have hij : i = j := Fin.castSucc_injective r (congrArg Sigma.fst h)
    subst j
    have heq := eq_of_heq (Sigma.ext_iff.mp h).2
    exact congrArg (Sigma.mk i) ((castMonomial _).injective heq)

private theorem formsBasis_coefficients_cast (K : Type*) [Field K] {s t : ℕ}
    (h : s = t) (a : Sym (Fin n) t → K) :
    ((formsBasis K n s).equivFun.symm (a ∘ castMonomial h)).val =
      ((formsBasis K n t).equivFun.symm a).val := by
  subst t
  rfl

@[simp]
theorem coefficientForms_append_val_castSucc {K : Type*} [Field K]
    (d : Fin r → ℕ) (k : ℕ) (a : CoefficientIndex n (appendDegrees d k) → K)
    (i : Fin r) :
    (coefficientForms K n d (a ∘ appendCoefficientIndex n d k) i).val =
      (coefficientForms K n (appendDegrees d k) a i.castSucc).val :=
  formsBasis_coefficients_cast K (appendDegrees_castSucc d k i).symm
    (fun m => a ⟨i.castSucc, m⟩)

def lastCoefficientForm {K : Type*} [Field K]
    (d : Fin r → ℕ) (k : ℕ) (a : CoefficientIndex n (appendDegrees d k) → K) : Forms K n k :=
  ⟨(coefficientForms K n (appendDegrees d k) a (Fin.last r)).val, by
    simpa only [appendDegrees_last] using
      (coefficientForms K n (appendDegrees d k) a (Fin.last r)).property⟩

theorem coefficientForms_append {K : Type*} [Field K]
    (d : Fin r → ℕ) (k : ℕ) (a : CoefficientIndex n (appendDegrees d k) → K) :
    appendForms (coefficientForms K n d (a ∘ appendCoefficientIndex n d k))
      (lastCoefficientForm d k a) = coefficientForms K n (appendDegrees d k) a := by
  funext i
  induction i using Fin.lastCases with
  | last =>
    apply Subtype.ext
    rw [appendForms_val_last]
    rfl
  | cast i =>
    apply Subtype.ext
    rw [appendForms_val_castSucc, coefficientForms_append_val_castSucc]

/-- Adding independent coefficient variables preserves the generic Hilbert
function of the retained forms. -/
theorem genericHilbertFunction_append_prefix (d : Fin r → ℕ) (k t : ℕ) :
    hilbertFunction (GenericField n (appendDegrees d k)) n
      (degreeIdeal (GenericField n (appendDegrees d k)) n d
        (coefficientForms (GenericField n (appendDegrees d k)) n d
          (genericCoefficients n (appendDegrees d k) ∘ appendCoefficientIndex n d k))) t =
      genericHilbertFunction n d t := by
  let e := appendCoefficientIndex n d k
  let K := GenericField n (appendDegrees d k)
  let a := genericCoefficients n (appendDegrees d k)
  let : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ K).injective
  obtain ⟨D, hD, hOpen⟩ := genericHilbertFunction_principal_open (n := n) d t
  apply hOpen K (a ∘ e)
  have heval (φ : ℚ →+* K) (P : MvPolynomial (CoefficientIndex n (appendDegrees d k)) ℚ) :
      eval₂ φ a P = algebraMap (MvPolynomial (CoefficientIndex n (appendDegrees d k)) ℚ) K P := by
    let A := MvPolynomial (CoefficientIndex n (appendDegrees d k)) ℚ
    have hA : eval₂Hom φ a = algebraMap A K := by
      apply MvPolynomial.ringHom_ext
      · intro q
        rw [eval₂Hom_C]
        let φ' := (algebraMap A K).comp (C : ℚ →+* A)
        exact RingHom.congr_fun (Subsingleton.elim φ φ') q
      · intro i
        exact eval₂_X _ _ _
    exact RingHom.congr_fun hA P
  rw [← eval₂_rename, heval]
  intro h
  apply hD
  apply (rename_eq_zero_iff_of_injective D e.injective).mp
  apply IsFractionRing.injective _ K
  simpa only [map_zero] using h

/-- The generic quotient dimension drops by at most the old source
dimension when one general form is added. -/
theorem genericHilbertFunction_append_ge_sub (d : Fin r → ℕ) (k t : ℕ) :
    genericHilbertFunction n d t -
      (if k ≤ t then genericHilbertFunction n d (t-k) else 0) ≤
        genericHilbertFunction n (appendDegrees d k) t := by
  let K := GenericField n (appendDegrees d k)
  let a := genericCoefficients n (appendDegrees d k)
  let f := coefficientForms K n d (a ∘ appendCoefficientIndex n d k)
  let g := lastCoefficientForm d k a
  have h := hilbertFunction_adjoin_ge_sub f g t
  have hprefix (v : ℕ) : hilbertFunction K n (degreeIdeal K n d f) v =
      genericHilbertFunction n d v := genericHilbertFunction_append_prefix d k v
  rw [hprefix t, hprefix (t-k), ← degreeIdeal_appendForms, coefficientForms_append] at h
  exact h

private theorem appendDegrees_init_last (d : Fin (r + 1) → ℕ) :
    appendDegrees (fun i : Fin r => d i.castSucc) (d (Fin.last r)) = d := by
  funext i
  induction i using Fin.lastCases with
  | last => simp
  | cast i => simp

/-- The generic quotient has the untruncated complete-intersection
coefficient in each degree whenever the number of equations is at most
the number of variables. -/
theorem genericHilbertFunction_eq_coefficient_of_le (hn : 0 < n) {r : ℕ}
    (hr : r ≤ n) (d : Fin r → ℕ) (t : ℕ) :
    (genericHilbertFunction n d t : ℤ) = predictionCoefficient n d t := by
  induction r generalizing t with
  | zero =>
    let K := GenericField n d
    let f := MonomialCI.coordinatePowerTuple K (Fin.castLEEmb hr) d
    have hf : coefficientForms K n d (genericCoefficients n d) = f := by
      funext i
      exact Fin.elim0 i
    unfold genericHilbertFunction
    rw [hf]
    exact MonomialCI.coordinatePower_hilbertFunction_coefficient K hn (Fin.castLEEmb hr) d t
  | succ r ih =>
    let e : Fin r → ℕ := fun i => d i.castSucc
    let k := d (Fin.last r)
    have he : appendDegrees e k = d := appendDegrees_init_last d
    have hp (v : ℕ) : (genericHilbertFunction n e v : ℤ) = predictionCoefficient n e v :=
      ih (by omega) e v
    let f := MonomialCI.coordinatePowerTuple ℚ (Fin.castLEEmb hr) d
    have hup := genericHilbertFunction_le_tuple f t
    have hw := MonomialCI.coordinatePower_hilbertFunction_coefficient ℚ hn (Fin.castLEEmb hr) d t
    change (hilbertFunction ℚ n (degreeIdeal ℚ n d f) t : ℤ) = _ at hw
    have hlower := genericHilbertFunction_append_ge_sub (n := n) e k t
    rw [he] at hlower
    have hsigned := predictionCoefficient_append n e k t
    rw [he, ← hp t, ← hp (t-k)] at hsigned
    by_cases hk : k ≤ t
    · rw [ite_eq_left hk] at hlower hsigned
      omega
    · rw [ite_eq_right hk, Nat.sub_zero] at hlower
      rw [ite_eq_right hk, sub_zero] at hsigned
      omega

/-- The degreewise generic formula for at most as many generators as variables. -/
theorem genericHilbertFunction_eq_predicted_of_le (hn : 0 < n) (hr : r ≤ n)
    (d : Fin r → ℕ) (t : ℕ) :
    genericHilbertFunction n d t = predictedHilbertFunction n d t := by
  have h₁ := genericHilbertFunction_eq_coefficient_of_le hn hr d t
  have h₂ := MonomialCI.coordinatePower_hilbertFunction_coefficient ℚ hn (Fin.castLEEmb hr) d t
  have h₃ := MonomialCI.coordinatePower_hilbertFunction ℚ hn (Fin.castLEEmb hr) d t
  exact (Int.ofNat_inj.mp (h₁.trans h₂.symm)).trans h₃

/-- A general tuple with one more form than variables has the same degreewise
Hilbert function as the explicit Lefschetz specialization. -/
theorem genericHilbertFunction_eq_predicted_append (hn : 0 < n) (d : Fin n → ℕ)
    (hd : ∀ i, 0 < d i) (k t : ℕ) :
    genericHilbertFunction n (appendDegrees d k) t =
      predictedHilbertFunction n (appendDegrees d k) t := by
  let f := MonomialCI.coordinatePowersWithLefschetz ℚ d k
  have hup := genericHilbertFunction_le_tuple f t
  have hraw := MonomialCI.coordinatePowersWithLefschetz_hilbert_raw ℚ hn d hd k t
  have hpred := MonomialCI.coordinatePowersWithLefschetz_hilbert ℚ hn d hd k t
  change hilbertFunction ℚ n (degreeIdeal ℚ n (appendDegrees d k) f) t = _ at hraw hpred
  have hsame : genericHilbertFunction n (appendDegrees d k) t =
      (predictionCoefficient n (appendDegrees d k) t).toNat := by
    apply le_antisymm (hup.trans_eq hraw)
    have hprev (v : ℕ) := genericHilbertFunction_eq_coefficient_of_le hn le_rfl d v
    have hlower := genericHilbertFunction_append_ge_sub (n := n) d k t
    rw [predictionCoefficient_append, ← hprev t, ← hprev (t-k)]
    by_cases hk : k ≤ t
    · rw [ite_eq_left hk] at hlower ⊢
      omega
    · rw [ite_eq_right hk, sub_zero, Int.toNat_natCast]
      rwa [ite_eq_right hk, Nat.sub_zero] at hlower
  exact hsame.trans (hraw.symm.trans hpred)

/-- One rational principal open works in every degree for a general tuple
with one equation for each variable. -/
theorem rationalGenericHilbertAll_completeIntersection (hn : 0 < n) (d : Fin n → ℕ) :
    RationalGenericHilbertAll.{u} n d :=
  rationalGenericHilbertAll_of_genericFibre le_rfl d
    (fun t _ => genericHilbertFunction_eq_predicted_of_le hn le_rfl d t)

/-- One rational principal open works in every degree for a general tuple
with one more equation than variables and with arbitrary positive degrees. -/
theorem rationalGenericHilbertAll_lefschetz (hn : 0 < n) (d : Fin (n+1) → ℕ)
    (hd : ∀ i, 0 < d i) : RationalGenericHilbertAll.{u} n d := by
  let e : Fin n → ℕ := fun i => d i.castSucc
  let k := d (Fin.last n)
  have he : appendDegrees e k = d := appendDegrees_init_last d
  rw [← he]
  exact rationalGenericHilbertAll_of_genericFibre (by omega) (appendDegrees e k)
    (fun t _ => genericHilbertFunction_eq_predicted_append hn e (fun i => hd i.castSucc) k t)

end FrobergFourMixed

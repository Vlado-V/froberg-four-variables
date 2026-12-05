module

public import FrobergFour.Mixed.GenericLefschetzPower
public import FrobergFour.Mixed.HighDegree
public import FrobergFour.Mixed.Reflection
public import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Algebra.CharP.Algebra
import Lean.Elab.Tactic.Omega

/-! Generic tuples remain generic on sublists of independently parameterized
generators. This permits a generic supplementary form in the reflection. -/

@[expose] public section

noncomputable section

namespace FrobergFourMixed

open MvPolynomial Module

section GenericPrelude

variable {n p q : ℕ}

def coefficientIndexEmbedding (n : ℕ) (D : Fin p → ℕ) (d : Fin q → ℕ)
    (e : Fin q ↪ Fin p) (h : ∀ i, D (e i) = d i) :
    CoefficientIndex n d ↪ CoefficientIndex n D where
  toFun im := ⟨e im.1, castMonomial (h im.1).symm im.2⟩
  inj' := by
    rintro ⟨i, a⟩ ⟨j, b⟩ he
    have hij : i = j := e.injective (congrArg Sigma.fst he)
    subst j
    have hab := eq_of_heq (Sigma.ext_iff.mp he).2
    exact congrArg (Sigma.mk i) ((castMonomial _).injective hab)

private theorem coefficientForm_cast_val {K : Type*} [Field K] {s t : ℕ} (h : s = t)
    (a : Sym (Fin n) t → K) :
    ((formsBasis K n s).equivFun.symm (a ∘ castMonomial h)).val =
      ((formsBasis K n t).equivFun.symm a).val := by
  subst t
  rfl

theorem coefficientForms_restrict {K : Type*} [Field K] (D : Fin p → ℕ) (d : Fin q → ℕ)
    (e : Fin q ↪ Fin p) (h : ∀ i, D (e i) = d i) (a : CoefficientIndex n D → K) :
    coefficientForms K n d (a ∘ coefficientIndexEmbedding n D d e h) =
      (fun i => formOfDegreeEq (h i) (coefficientForms K n D a (e i))) := by
  funext i
  apply Subtype.ext
  exact coefficientForm_cast_val (h i).symm (fun m => a ⟨e i, m⟩)

theorem eval₂_generic_sublist_ne_zero (D : Fin p → ℕ) (d : Fin q → ℕ)
    (e : Fin q ↪ Fin p) (h : ∀ i, D (e i) = d i)
    (φ : ℚ →+* GenericField n D)
    {P : MvPolynomial (CoefficientIndex n d) ℚ} (hP : P ≠ 0) :
    eval₂ φ (genericCoefficients n D ∘ coefficientIndexEmbedding n D d e h) P ≠ 0 := by
  let e' := coefficientIndexEmbedding n D d e h
  change eval₂ φ (genericCoefficients n D ∘ e') P ≠ 0
  rw [← eval₂_rename]
  let R := MvPolynomial (CoefficientIndex n D) ℚ
  let F := GenericField n D
  have hEval : eval₂Hom φ (genericCoefficients n D) = algebraMap R F := by
    apply MvPolynomial.ringHom_ext
    · intro c
      rw [eval₂Hom_C]
      exact RingHom.congr_fun (Subsingleton.elim φ ((algebraMap R F).comp C)) c
    · intro i
      exact eval₂_X _ _ _
  have he := RingHom.congr_fun hEval (rename e' P)
  intro hzero
  apply hP
  apply (rename_eq_zero_iff_of_injective P e'.injective).mp
  apply IsFractionRing.injective _ (GenericField n D)
  exact he.symm.trans (hzero.trans (map_zero _).symm)

theorem genericHilbertFunction_of_coefficient_sublist (D : Fin p → ℕ) (d : Fin q → ℕ)
    (e : Fin q ↪ Fin p) (h : ∀ i, D (e i) = d i) (t : ℕ) :
    hilbertFunction (GenericField n D) n
      (degreeIdeal (GenericField n D) n d (fun i =>
        formOfDegreeEq (h i) (coefficientForms (GenericField n D) n D
          (genericCoefficients n D) (e i)))) t =
      genericHilbertFunction n d t := by
  let e' := coefficientIndexEmbedding n D d e h
  let K := GenericField n D
  let a := genericCoefficients n D
  let : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ K).injective
  obtain ⟨P, hP, hopen⟩ := genericHilbertFunction_principal_open (n := n) d t
  rw [← coefficientForms_restrict]
  exact hopen K (a ∘ e') (eval₂_generic_sublist_ne_zero D d e h (algebraMap ℚ K) hP)

variable {K : Type*} [Field K]

def concatForms {d : Fin p → ℕ} {e : Fin q → ℕ}
    (f : (i : Fin p) → Forms K n (d i)) (g : (j : Fin q) → Forms K n (e j)) :
    (i : Fin (p+q)) → Forms K n (Fin.append d e i) :=
  Fin.addCases (fun i => formOfDegreeEq (Fin.append_left d e i).symm (f i))
    (fun j => formOfDegreeEq (Fin.append_right d e j).symm (g j))

@[simp]
theorem concatForms_val_castAdd {d : Fin p → ℕ} {e : Fin q → ℕ}
    (f : (i : Fin p) → Forms K n (d i)) (g : (j : Fin q) → Forms K n (e j)) (i : Fin p) :
    (concatForms f g (Fin.castAdd q i)).val = (f i).val := by
  rw [concatForms, Fin.addCases_left]
  rfl

@[simp]
theorem concatForms_val_natAdd {d : Fin p → ℕ} {e : Fin q → ℕ}
    (f : (i : Fin p) → Forms K n (d i)) (g : (j : Fin q) → Forms K n (e j)) (j : Fin q) :
    (concatForms f g (Fin.natAdd p j)).val = (g j).val := by
  rw [concatForms, Fin.addCases_right]
  rfl

theorem degreeIdeal_concatForms {d : Fin p → ℕ} {e : Fin q → ℕ}
    (f : (i : Fin p) → Forms K n (d i)) (g : (j : Fin q) → Forms K n (e j)) :
    degreeIdeal K n (Fin.append d e) (concatForms f g) =
      degreeIdeal K n d f ⊔ degreeIdeal K n e g := by
  unfold degreeIdeal
  rw [← Ideal.span_union]
  congr 1
  ext z
  constructor
  · rintro ⟨i, rfl⟩
    induction i using Fin.addCases with
    | left i => exact Or.inl ⟨i, (concatForms_val_castAdd f g i).symm⟩
    | right j => exact Or.inr ⟨j, (concatForms_val_natAdd f g j).symm⟩
  · rintro (⟨i, rfl⟩ | ⟨j, rfl⟩)
    · exact ⟨Fin.castAdd q i, concatForms_val_castAdd f g i⟩
    · exact ⟨Fin.natAdd p j, concatForms_val_natAdd f g j⟩

theorem hilbertFunction_le_of_ideal_le {I J : Ideal (Poly K n)} (hIJ : I ≤ J) (t : ℕ) :
    hilbertFunction K n J t ≤ hilbertFunction K n I t := by
  let P := quotientPieceFactor hIJ t
  have hr := LinearMap.finrank_range_le (R := K) P
  rw [show P.range = ⊤ from LinearMap.range_eq_top.mpr
      (quotientPieceFactor_surjective hIJ t), finrank_top] at hr
  exact hr

end GenericPrelude

section GenericReflection

variable {n r : ℕ}

theorem genericHilbertFunction_eq_monomialCI (hn : 0 < n) (d : Fin n → ℕ) (t : ℕ) :
    genericHilbertFunction n d t = hilbertFunction ℚ n (MonomialCI.ideal ℚ d) t :=
  Int.ofNat_inj.mp ((genericHilbertFunction_eq_coefficient_of_le hn le_rfl d t).trans
    (MonomialCI.hilbertFunction_eq_predictionCoefficient ℚ hn d t).symm)

theorem genericHilbertFunction_zero_of_topDegree_lt (d : Fin n → ℕ) (e : Fin r → ℕ)
    (t : ℕ) (htop : MonomialCI.topDegree d < t) :
    genericHilbertFunction n (Fin.append d e) t = 0 := by
  let f := MonomialCI.coordinatePowerTuple ℚ (Function.Embedding.refl _) d
  let g (i : Fin r) : Forms ℚ n (e i) := 0
  have hzero : hilbertFunction ℚ n (MonomialCI.ideal ℚ d) t = 0 := by
    apply (hilbertFunction_eq_zero_iff _ _).mpr
    intro x
    have h := MonomialCI.degreePiece_zero_of_top_lt ℚ d t htop
      (MonomialCI.degreePieceMap ℚ d t x)
    exact Ideal.Quotient.eq_zero_iff_mem.mp (congrArg Subtype.val h)
  have hle := genericHilbertFunction_le_tuple (concatForms f g) t
  rw [degreeIdeal_concatForms, MonomialCI.degreeIdeal_coordinatePowerTuple_refl] at hle
  exact Nat.eq_zero_of_le_zero (hle.trans
    ((hilbertFunction_le_of_ideal_le le_sup_left t).trans_eq hzero))

/-- Any tail degree within the middle-degree overshoot admits a specialization
to a Lefschetz power which fills the complete-intersection target. -/
theorem genericHilbertFunction_zero_of_tail_lefschetz
    (d : Fin n → ℕ) (hd : ∀ i, 0 < d i) (e : Fin r → ℕ) (j : Fin r) (t : ℕ)
    (hkt : e j ≤ t) (hhalf : MonomialCI.topDegree d ≤ 2*(t-e j)+e j) :
    genericHilbertFunction n (Fin.append d e) t = 0 := by
  let f := MonomialCI.coordinatePowerTuple ℚ (Function.Embedding.refl _) d
  let u := MonomialCI.linearSumPowerForm ℚ (n := n) (e j)
  let g (i : Fin r) : Forms ℚ n (e i) :=
    if hij : i = j then formOfDegreeEq (congrArg e hij.symm) u else 0
  have hG : (g j).val = u.val := by simp [g, formOfDegreeEq]
  have hspan : Ideal.span {u.val} ≤ degreeIdeal ℚ n e g := by
    rw [Ideal.span_singleton_le_iff_mem]
    exact Ideal.subset_span ⟨j, hG⟩
  have hsurj := MonomialCI.powerMap_surjective ℚ d hd (t-e j) (e j) hhalf
  have hdim := LinearMap.finrank_range_le (R := ℚ) (MonomialCI.powerMap ℚ d (t-e j) (e j))
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top] at hdim
  change hilbertFunction ℚ n (MonomialCI.ideal ℚ d) (t-e j+e j) ≤
    hilbertFunction ℚ n (MonomialCI.ideal ℚ d) (t-e j) at hdim
  rw [Nat.sub_add_cancel hkt] at hdim
  have hzero : hilbertFunction ℚ n (Ideal.span {u.val} ⊔ MonomialCI.ideal ℚ d) t = 0 := by
    change hilbertFunction ℚ n
      (Ideal.span {MonomialCI.linearSum ℚ n ^ (e j)} ⊔ MonomialCI.ideal ℚ d) t = 0
    rw [MonomialCI.hilbertFunction_adjoin_linearSumPower ℚ d hd, ite_eq_left hkt]
    exact Nat.sub_eq_zero_of_le hdim
  have hle := genericHilbertFunction_le_tuple (concatForms f g) t
  rw [degreeIdeal_concatForms, MonomialCI.degreeIdeal_coordinatePowerTuple_refl] at hle
  have hI : Ideal.span {u.val} ⊔ MonomialCI.ideal ℚ d ≤
      MonomialCI.ideal ℚ d ⊔ degreeIdeal ℚ n e g :=
    sup_le (hspan.trans le_sup_right) le_sup_left
  exact Nat.eq_zero_of_le_zero (hle.trans
    ((hilbertFunction_le_of_ideal_le hI t).trans_eq hzero))

/-- A generic prefix with the same number of equations as variables can be
retained while all tail degrees are raised by the same Lefschetz power. -/
theorem genericHilbertFunction_reflection_le
    (hn : 0 < n) (d : Fin n → ℕ) (hd : ∀ i, 0 < d i) (e : Fin r → ℕ)
    (v h : ℕ) (hmid : 2*v+h = MonomialCI.topDegree d) :
    genericHilbertFunction n (Fin.append d (fun i => e i + h)) (v+h) ≤
      genericHilbertFunction n (Fin.append d e) v := by
  let D := Fin.append d e
  let F := GenericField n D
  let : CharZero F := charZero_of_injective_algebraMap (algebraMap ℚ F).injective
  let a := genericCoefficients n D
  let ep : Fin n ↪ Fin (n+r) := Fin.castAddEmb r
  let es : Fin r ↪ Fin (n+r) := Fin.natAddEmb n
  have hp : ∀ i, D (ep i) = d i := Fin.append_left d e
  have hs : ∀ i, D (es i) = e i := Fin.append_right d e
  let ap := a ∘ coefficientIndexEmbedding n D d ep hp
  let as := a ∘ coefficientIndexEmbedding n D e es hs
  let f := coefficientForms F n d ap
  let g := coefficientForms F n e as
  let I := degreeIdeal F n d f
  let u := MonomialCI.linearSumPowerForm F (n := n) h
  have hCI (t : ℕ) : hilbertFunction F n I t =
      hilbertFunction ℚ n (MonomialCI.ideal ℚ d) t := by
    change hilbertFunction F n (degreeIdeal F n d
      (coefficientForms F n d (a ∘ coefficientIndexEmbedding n D d ep hp))) t = _
    rw [coefficientForms_restrict]
    exact (genericHilbertFunction_of_coefficient_sublist D d ep hp t).trans
      (genericHilbertFunction_eq_monomialCI hn d t)
  have hsym : hilbertFunction F n I v = hilbertFunction F n I (v+h) := by
    rw [hCI v, hCI (v+h)]
    have htop : v ≤ MonomialCI.topDegree d := by omega
    have hw := MonomialCI.finrank_degreePiece_complement ℚ d v htop
    rwa [show MonomialCI.topDegree d - v = v+h by omega] at hw
  obtain ⟨P, hP, hopen⟩ := exists_fixedLefschetzRankOpen.{0} hn d hd v h
  have hNZ := eval₂_generic_sublist_ne_zero D d ep hp (algebraMap ℚ F) hP
  have hmax := hopen F ap hNZ
  change finrank F (multiplyQuotientPiece I u v).range =
    min (hilbertFunction F n I v) (hilbertFunction F n I (v+h)) at hmax
  rw [hsym, min_self] at hmax
  let L := multiplyQuotientPiece I u v
  have hsurj : Function.Surjective L :=
    LinearMap.range_eq_top.mp (Submodule.eq_top_iff_finrank_eq.mpr hmax)
  have hinj : Function.Injective L :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hsym).mpr hsurj
  have hfg : concatForms f g = coefficientForms F n D a := by
    funext i
    induction i using Fin.addCases with
    | left j =>
      apply Subtype.ext
      rw [concatForms_val_castAdd]
      have hf := congrFun (coefficientForms_restrict D d ep hp a) j
      exact congrArg Subtype.val hf
    | right j =>
      apply Subtype.ext
      rw [concatForms_val_natAdd]
      have hg := congrFun (coefficientForms_restrict D e es hs a) j
      exact congrArg Subtype.val hg
  have href := hilbertFunction_reflection I (fun t p hp =>
    homogeneousComponent_mem_degreeIdeal f t hp) u g v ⟨hinj, hsurj⟩
  have hle := genericHilbertFunction_le_tuple (concatForms f (raiseForms u g)) (v+h)
  rw [degreeIdeal_concatForms] at hle
  exact hle.trans_eq (href.trans (by
    change hilbertFunction F n (degreeIdeal F n d f ⊔ degreeIdeal F n e g) v = _
    rw [← degreeIdeal_concatForms, hfg]
    rfl))

end GenericReflection

end FrobergFourMixed

module

public import FrobergFour.Mixed.Multiplication
import Lean.Elab.Tactic.Omega

/-! The effect of generators whose degrees are at or above a tested degree. -/

@[expose] public section

noncomputable section

open scoped BigOperators

namespace FrobergFourMixed

open Module MvPolynomial

variable {K : Type*} [Field K] {n r : ℕ}

theorem ker_formToRingQuotient_span_range {ι : Type*} [Fintype ι] (d : ι → ℕ)
    (f : (i : ι) → Forms K n (d i)) (t : ℕ) :
    (formToRingQuotient K n (Ideal.span (Set.range (fun i => (f i).val))) t).ker =
      ⨆ i, (multiplyForm (t := t) (f i)).range := by
  apply le_antisymm
  · intro p hp
    have hmem : p.val ∈ Ideal.span (Set.range (fun i => (f i).val)) :=
      Ideal.Quotient.eq_zero_iff_mem.mp hp
    obtain ⟨c, hc⟩ := Ideal.mem_span_range_iff_exists_fun.mp hmem
    let z (i : ι) : Forms K n t :=
      multiplyForm (f i) (projectMultiplier (d i) t (c i))
    have hz : ∑ i, z i = p := by
      apply Subtype.ext
      have hproj := congrArg (homogeneousComponent t) hc
      rw [map_sum, homogeneousComponent_eq_self p.property] at hproj
      rw [Submodule.coe_sum]
      change (∑ i, (f i).val * (projectMultiplier (d i) t (c i)).val) = p.val
      simpa only [mul_comm (c _) (f _).val, homogeneousComponent_mul_project] using hproj
    rw [← hz]
    exact Submodule.sum_mem _ fun i _ => Submodule.mem_iSup_of_mem i ⟨_, rfl⟩
  · apply iSup_le
    intro i p hp
    obtain ⟨a, rfl⟩ := hp
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨i, rfl⟩)

theorem multiplyForm_range_eq_bot_of_lt {d t : ℕ} (h : t < d) (f : Forms K n d) :
    (multiplyForm (t := t) f).range = ⊥ := by
  apply le_antisymm ?_ bot_le
  rintro p ⟨a, rfl⟩
  have ha : a.val = 0 := by simpa [Multipliers, Nat.not_le.mpr h] using a.property
  rw [Submodule.mem_bot]
  exact Subtype.ext (by show f.val * a.val = 0; rw [ha, mul_zero])

def formOfDegreeEq {d t : ℕ} (h : d = t) (f : Forms K n d) : Forms K n t :=
  ⟨f.val, h ▸ f.property⟩

theorem multiplyForm_range_eq_span_of_eq {d t : ℕ} (h : d = t) (f : Forms K n d) :
    (multiplyForm (t := t) f).range = Submodule.span K {formOfDegreeEq h f} := by
  subst d
  have hdegree : Multipliers K n t t = Forms K n 0 := by simp only [Multipliers,
    ite_eq_left (Nat.le_refl t), Nat.sub_self]
  apply le_antisymm
  · rintro p ⟨a, rfl⟩
    have ha : a.val.IsHomogeneous 0 := by
      exact (congrArg (fun S : Submodule K (Poly K n) => a.val ∈ S) hdegree).mp a.property
    have hzero : a.val.totalDegree = 0 := by rwa [totalDegree_zero_iff_isHomogeneous]
    have he : a.val = C (a.val.coeff 0) :=
      totalDegree_eq_zero_iff_eq_C.mp hzero
    refine Submodule.mem_span_singleton.mpr ⟨a.val.coeff 0, Subtype.ext ?_⟩
    change (a.val.coeff 0) • f.val = f.val * a.val
    rw [he]
    simp [smul_eq_C_mul, mul_comm]
  · apply Submodule.span_le.mpr
    intro p hp
    rw [Set.mem_singleton_iff] at hp
    subst p
    refine ⟨⟨1, by rw [hdegree]; exact isHomogeneous_one (Fin n) K⟩, Subtype.ext ?_⟩
    exact mul_one f.val

/-- The ideal after discarding all generators of degree at least \(t\). -/
def lowerDegreeIdeal {d : Fin r → ℕ} (f : (i : Fin r) → Forms K n (d i)) (t : ℕ) :
    Ideal (Poly K n) :=
  Ideal.span (Set.range (fun i : {i // d i < t} => (f i.val).val))

/-- Degree-\(t\) generators viewed as vectors in the common homogeneous space. -/
def exactDegreeForms {d : Fin r → ℕ} (f : (i : Fin r) → Forms K n (d i)) (t : ℕ)
    (i : {i // d i = t}) : Forms K n t :=
  formOfDegreeEq i.property (f i.val)

theorem ker_fullIdeal_eq_lower_sup {d : Fin r → ℕ}
    (f : (i : Fin r) → Forms K n (d i)) (t : ℕ) :
    (formToRingQuotient K n (degreeIdeal K n d f) t).ker =
      (formToRingQuotient K n (lowerDegreeIdeal f t) t).ker ⊔
        Submodule.span K (Set.range (exactDegreeForms f t)) := by
  change (formToRingQuotient K n (Ideal.span (Set.range (fun i => (f i).val))) t).ker = _
  rw [ker_formToRingQuotient_span_range]
  change (⨆ i, (multiplyForm (t := t) (f i)).range) =
    (formToRingQuotient K n
      (Ideal.span (Set.range (fun i : {i // d i < t} => (f i.val).val))) t).ker ⊔ _
  rw [ker_formToRingQuotient_span_range (fun i : {i // d i < t} => d i.val)
    (fun i => f i.val)]
  apply le_antisymm
  · apply iSup_le
    intro i
    rcases lt_trichotomy (d i) t with h | h | h
    · exact (le_iSup (fun j : {i // d i < t} =>
        (multiplyForm (t := t) (f j.val)).range) ⟨i, h⟩).trans le_sup_left
    · rw [multiplyForm_range_eq_span_of_eq h]
      apply le_trans _ le_sup_right
      apply Submodule.span_mono
      intro p hp
      rw [Set.mem_singleton_iff] at hp
      exact ⟨⟨i, h⟩, hp.symm⟩
    · rw [multiplyForm_range_eq_bot_of_lt h]
      exact bot_le
  · refine sup_le (iSup_le (fun i =>
      le_iSup (fun j => (multiplyForm (t := t) (f j)).range) i.val)) ?_
    apply Submodule.span_le.mpr
    rintro p ⟨i, rfl⟩
    apply Submodule.mem_iSup_of_mem i.val
    rw [multiplyForm_range_eq_span_of_eq i.property]
    exact Submodule.subset_span (by rfl)

/-- The extra quotient dimension removed in degree \(t\) is the dimension of
the span of the new degree-\(t\) forms in the old quotient. -/
theorem hilbertFunction_add_exactDegreeRank {d : Fin r → ℕ}
    (f : (i : Fin r) → Forms K n (d i)) (t : ℕ) :
    hilbertFunction K n (degreeIdeal K n d f) t +
      finrank K (Submodule.span K (Set.range (fun i =>
        formToRingQuotient K n (lowerDegreeIdeal f t) t (exactDegreeForms f t i)))) =
      hilbertFunction K n (lowerDegreeIdeal f t) t := by
  let q := formToRingQuotient K n (lowerDegreeIdeal f t) t
  let A := Submodule.span K (Set.range (exactDegreeForms f t))
  let B := q.ker ⊔ A
  have hd := LinearMap.finrank_range_add_finrank_ker (K := K)
    (V := B) (V₂ := Poly K n ⧸ lowerDegreeIdeal f t) (q.domRestrict B)
  have hk : finrank K (q.domRestrict B).ker = finrank K q.ker := by
    rw [LinearMap.ker_domRestrict]
    exact (Submodule.comapSubtypeEquivOfLe (p := q.ker) (q := B) le_sup_left).finrank_eq
  have hq : q.ker.map q = ⊥ := LinearMap.le_ker_iff_map.mp le_rfl
  rw [LinearMap.range_domRestrict, hk, show B = q.ker ⊔ A from rfl,
    Submodule.map_sup, hq, bot_sup_eq] at hd
  have hmap : A.map q = Submodule.span K (Set.range (fun i => q (exactDegreeForms f t i))) := by
    rw [show A = Submodule.span K (Set.range (exactDegreeForms f t)) from rfl,
      Submodule.map_span, ← Set.range_comp]
    rfl
  rw [hmap] at hd
  have hfull := (formToRingQuotient K n (degreeIdeal K n d f) t).finrank_range_add_finrank_ker
  rw [ker_fullIdeal_eq_lower_sup] at hfull
  change hilbertFunction K n (degreeIdeal K n d f) t + finrank K ↥(q.ker ⊔ A) =
    finrank K (Forms K n t) at hfull
  have hlow := q.finrank_range_add_finrank_ker
  change hilbertFunction K n (lowerDegreeIdeal f t) t + finrank K q.ker =
    finrank K (Forms K n t) at hlow
  change hilbertFunction K n (degreeIdeal K n d f) t +
    finrank K (Submodule.span K (Set.range (fun i => q (exactDegreeForms f t i)))) =
    hilbertFunction K n (lowerDegreeIdeal f t) t
  omega

theorem hilbertFunction_lower_sub_card_le {d : Fin r → ℕ}
    (f : (i : Fin r) → Forms K n (d i)) (t : ℕ) :
    hilbertFunction K n (lowerDegreeIdeal f t) t - Fintype.card {i // d i = t} ≤
      hilbertFunction K n (degreeIdeal K n d f) t := by
  have hr := finrank_range_le_card (R := K) (fun i : {i // d i = t} =>
    formToRingQuotient K n (lowerDegreeIdeal f t) t (exactDegreeForms f t i))
  unfold Set.finrank at hr
  have h := hilbertFunction_add_exactDegreeRank f t
  omega

theorem exists_family_span_finrank_eq_min {ι W : Type*} [Fintype ι]
    [AddCommGroup W] [Module K W] [Module.Finite K W] :
    ∃ v : ι → W, finrank K (Submodule.span K (Set.range v)) =
      min (Fintype.card ι) (finrank K W) := by
  classical
  let e := Fintype.equivFin ι
  let b := Module.finBasis K W
  let m := min (Fintype.card ι) (finrank K W)
  let v (i : ι) : W :=
    if hi : (e i).val < finrank K W then b ⟨(e i).val, hi⟩ else 0
  refine ⟨v, le_antisymm ?_ ?_⟩
  · exact le_min (finrank_range_le_card (R := K) v) (Submodule.finrank_le _)
  · let j : Fin m ↪ Fin (finrank K W) := Fin.castLEEmb (min_le_right _ _)
    let a (i : Fin m) : ι := e.symm (Fin.castLE (min_le_left _ _) i)
    have hval (i : Fin m) : v (a i) = b (j i) := by
      have hi : i.val < finrank K W := lt_of_lt_of_le i.isLt (min_le_right _ _)
      simp [v, a, j, hi]
      rfl
    have hle : Submodule.span K (Set.range (b ∘ j)) ≤ Submodule.span K (Set.range v) := by
      apply Submodule.span_mono
      rintro _ ⟨i, rfl⟩
      exact ⟨a i, hval i⟩
    have h := Submodule.finrank_mono hle
    rwa [finrank_span_eq_card (b.linearIndependent.comp _ j.injective), Fintype.card_fin] at h

/-- Keeping all other forms fixed, the degree-\(t\) forms can attain the
dimension bound obtained by generic vectors in the old quotient. -/
theorem exists_exactDegree_replacement {d : Fin r → ℕ}
    (f : (i : Fin r) → Forms K n (d i)) (t : ℕ) :
    ∃ g : (i : Fin r) → Forms K n (d i), (∀ i, d i ≠ t → g i = f i) ∧
      hilbertFunction K n (degreeIdeal K n d g) t =
        hilbertFunction K n (lowerDegreeIdeal f t) t - Fintype.card {i // d i = t} := by
  classical
  let q := formToRingQuotient K n (lowerDegreeIdeal f t) t
  obtain ⟨v, hv⟩ := exists_family_span_finrank_eq_min
    (K := K) (ι := {i // d i = t}) (W := q.range)
  obtain ⟨a, ha⟩ := Classical.axiomOfChoice (fun i => q.surjective_rangeRestrict (v i))
  let g (i : Fin r) : Forms K n (d i) :=
    if hi : d i = t then formOfDegreeEq hi.symm (a ⟨i, hi⟩) else f i
  have hkeep (i : Fin r) (hi : d i ≠ t) : g i = f i := dite_eq_right hi
  have hI : lowerDegreeIdeal g t = lowerDegreeIdeal f t := by
    unfold lowerDegreeIdeal
    congr 1
    apply congrArg Set.range
    funext i
    rw [hkeep i.val (Nat.ne_of_lt i.property)]
  have hforms : exactDegreeForms g t = a := by
    funext i
    apply Subtype.ext
    simp only [exactDegreeForms, g, dite_eq_left i.property, formOfDegreeEq]
  let A := Submodule.span K (Set.range v)
  have hmap : A.map q.range.subtype =
      Submodule.span K (Set.range (fun i => q (a i))) := by
    unfold A
    rw [Submodule.map_span, ← Set.range_comp]
    congr 1
    apply congrArg Set.range
    funext i
    exact congrArg Subtype.val (ha i).symm
  have hdim : finrank K (Submodule.span K (Set.range (fun i => q (a i)))) =
      min (Fintype.card {i // d i = t}) (hilbertFunction K n (lowerDegreeIdeal f t) t) := by
    rw [← hmap, Submodule.finrank_map_subtype_eq]
    exact hv
  have h := hilbertFunction_add_exactDegreeRank g t
  rw [hI, hforms] at h
  change hilbertFunction K n (degreeIdeal K n d g) t +
    finrank K (Submodule.span K (Set.range (fun i => q (a i)))) =
    hilbertFunction K n (lowerDegreeIdeal f t) t at h
  rw [hdim] at h
  refine ⟨g, hkeep, ?_⟩
  omega

def lowerDegreeIndex (d : Fin r → ℕ) (t : ℕ) :
    Fin (Fintype.card {i // d i < t}) ≃ {i // d i < t} :=
  (Fintype.equivFin _).symm

/-- The retained positive degrees, reindexed by a finite ordinal. -/
def lowerDegrees (d : Fin r → ℕ) (t : ℕ) :
    Fin (Fintype.card {i // d i < t}) → ℕ :=
  fun j => d (lowerDegreeIndex d t j).val

theorem lowerDegrees_lt (d : Fin r → ℕ) (t : ℕ) (j : Fin (Fintype.card {i // d i < t})) :
    lowerDegrees d t j < t :=
  (lowerDegreeIndex d t j).property

theorem lowerDegrees_sum_lt {d : Fin r → ℕ} {t : ℕ} (hpos : ∀ i, 0 < d i)
    (hdrop : ∃ i, t ≤ d i) : (∑ j, lowerDegrees d t j) < ∑ i, d i := by
  classical
  have hsum := Fintype.sum_subtype_add_sum_subtype (fun i : Fin r => d i < t) d
  have hret : (∑ j, lowerDegrees d t j) = ∑ i : {i // d i < t}, d i.val :=
    Equiv.sum_comp (lowerDegreeIndex d t) (fun i => d i.val)
  obtain ⟨i, hi⟩ := hdrop
  let j : {i // ¬ d i < t} := ⟨i, Nat.not_lt.mpr hi⟩
  have hle : d j.val ≤ ∑ i : {i // ¬ d i < t}, d i.val :=
    Finset.single_le_sum (f := fun i : {i // ¬ d i < t} => d i.val)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
  have hp : 0 < ∑ i : {i // ¬ d i < t}, d i.val :=
    (hpos i).trans_le hle
  omega

def restrictLowerForms {d : Fin r → ℕ} (f : (i : Fin r) → Forms K n (d i)) (t : ℕ) :
    (j : Fin (Fintype.card {i // d i < t})) → Forms K n (lowerDegrees d t j) :=
  fun j => f (lowerDegreeIndex d t j).val

theorem lowerDegreeIdeal_eq_restrict {d : Fin r → ℕ}
    (f : (i : Fin r) → Forms K n (d i)) (t : ℕ) :
    lowerDegreeIdeal f t = degreeIdeal K n (lowerDegrees d t) (restrictLowerForms f t) := by
  unfold lowerDegreeIdeal degreeIdeal
  congr 1
  ext p
  constructor
  · rintro ⟨i, rfl⟩
    obtain ⟨j, rfl⟩ := (lowerDegreeIndex d t).surjective i
    exact ⟨j, rfl⟩
  · rintro ⟨j, rfl⟩
    exact ⟨lowerDegreeIndex d t j, rfl⟩

def extendLowerForms {d : Fin r → ℕ} (t : ℕ)
    (g : (j : Fin (Fintype.card {i // d i < t})) → Forms K n (lowerDegrees d t j)) :
    (i : Fin r) → Forms K n (d i) := fun i =>
  if hi : d i < t then
    let j := (lowerDegreeIndex d t).symm ⟨i, hi⟩
    formOfDegreeEq (by unfold lowerDegrees; simp [j]) (g j)
  else 0

theorem restrictLowerForms_extend {d : Fin r → ℕ} (t : ℕ)
    (g : (j : Fin (Fintype.card {i // d i < t})) → Forms K n (lowerDegrees d t j)) :
    restrictLowerForms (extendLowerForms t g) t = g := by
  funext j
  apply Subtype.ext
  let i := lowerDegreeIndex d t j
  change (extendLowerForms t g i.val).val = (g j).val
  rw [extendLowerForms, dite_eq_left i.property]
  change (g ((lowerDegreeIndex d t).symm i)).val = (g j).val
  rw [show i = lowerDegreeIndex d t j from rfl, Equiv.symm_apply_apply]

end FrobergFourMixed

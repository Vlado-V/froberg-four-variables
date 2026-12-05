module

public import FrobergFour.Mixed.PfaffianGeometrySection
public import FrobergFour.Mixed.PfaffianGeometryExact
public import FrobergFour.Mixed.GenericRegular
public import FrobergFour.Mixed.MonomialCIHilbert
public import FrobergFour.Mixed.PredictionCutoff
public import FrobergFour.Mixed.HomogeneousTernaryRadical

/-! A finite reduced plane section supplies a regular triple in the
weighted Pfaffian ideal and a regular triple in its square. -/

@[expose] public section

noncomputable section

open scoped BigOperators

namespace FrobergFourMixed

open MvPolynomial RingTheory.Sequence
open FrobergFour.Pfaffian FrobergFour.PfaffianHomotopy FrobergFour.PfaffianResolution

universe u

variable {K : Type u} [Field K] [CharZero K]

omit [CharZero K] in
/-- Coordinate powers contained in an ideal give a finite Hilbert cutoff. -/
theorem exists_positive_hilbert_zero_of_coordinatePowers_mem
    {n : ℕ} (hn : 0 < n) (I : Ideal (Poly K n)) (e : Fin n → ℕ)
    (he : ∀ i, X i ^ e i ∈ I) :
    ∃ t : ℕ, 0 < t ∧ hilbertFunction K n I t = 0 := by
  let t := (∑ i, (e i - 1)) + 1
  have hle : MonomialCI.ideal K e ≤ I := by
    apply Ideal.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact he i
  have hcut : predictionCoefficient n e t = 0 := by
    apply predictionCoefficient_zero_above_degree le_rfl
    simp [t]
  have hCI := MonomialCI.hilbertFunction_eq_predictionCoefficient K hn e t
  rw [hcut] at hCI
  have hzero : hilbertFunction K n (MonomialCI.ideal K e) t = 0 := by omega
  refine ⟨t, Nat.succ_pos _, (hilbertFunction_eq_zero_iff I t).mpr (fun p => ?_)⟩
  exact hle ((hilbertFunction_eq_zero_iff _ t).mp hzero p)

/-- Absence of projective zeros over all coefficient extensions
gives a vanishing homogeneous component. -/
theorem exists_positive_hilbert_zero_of_no_projective_zero {J : Type*} {n : ℕ}
    (hn : 0 < n) (p : J → Poly K n) (e : J → ℕ) (hp : ∀ i, (p i).IsHomogeneous (e i))
    (hPoint : ∀ (E : Type u) [Field E] [Algebra K E] [CharZero E]
      (j : Fin n) (a : Fin n → E), a j = 1 → (∀ i, aeval a (p i) = 0) → False) :
    ∃ t : ℕ, 0 < t ∧ hilbertFunction K n (Ideal.span (Set.range p)) t = 0 := by
  classical
  choose d hd using fun j => exists_coordinate_power_mem_of_no_projective_zero p e hp hPoint j
  exact exists_positive_hilbert_zero_of_coordinatePowers_mem hn _ d (fun j => (hd j).2)

omit [CharZero K] in
private theorem exists_cofactor_lift {d t : ℕ} (u : Multipliers K 3 d t) :
    ∃ v : Multipliers K 4 d t, coordinateSection 3 v.val = u.val := by
  by_cases h : d ≤ t
  · have hu : u.val.IsHomogeneous (t-d) := by simpa [Multipliers,h] using u.property
    obtain ⟨v,hv⟩ :=
      coordinateSectionForms_surjective (K := K) 3 (t-d) ⟨u.val,hu⟩
    refine ⟨⟨v.val, ?_⟩, congrArg Subtype.val hv⟩
    rw [Multipliers, ite_eq_left h]
    exact v.property
  · refine ⟨0, ?_⟩
    have hu : u.val = 0 := by simpa [Multipliers,h] using u.property
    simp [hu]

theorem exists_pfaffian_degree_lift_of_coordinateSection
    (d t : ℕ) (M : Matrix (OddIndex d) (OddIndex d) (Poly K 4))
    (hM : ∀ i j, M i j = -M j i) (e : OddIndex d → ℕ)
    (hp : ∀ i, (signedMaximalPfaffians (Poly K 4) d M i).IsHomogeneous (e i))
    (p : Forms K 3 t)
    (hpbar : p.val ∈ maximalPfaffianIdeal (Poly K 3) d (M.map (coordinateSection 3))) :
    ∃ q : Forms K 4 t,
      q.val ∈ maximalPfaffianIdeal (Poly K 4) d M ∧ coordinateSection 3 q.val = p.val := by
  let f := pfaffianForms M e hp
  let fbar := fun i => coordinateSectionForms 3 (e i) (f i)
  have hFbar (i : OddIndex d) :
      (fbar i).val = signedMaximalPfaffians (Poly K 3) d (M.map (coordinateSection 3)) i :=
    map_signedMaximalPfaffians (Poly K 4) (coordinateSection (K := K) 3).toRingHom d M hM i
  have hQbar : degreeIdeal K 3 e fbar =
      maximalPfaffianIdeal (Poly K 3) d (M.map (coordinateSection 3)) := by
    unfold degreeIdeal maximalPfaffianIdeal
    rw [show (fun i => (fbar i).val) = _ from funext hFbar]
  have hMem : p ∈ (multiplication fbar t).range := by
    rw [range_multiplication_eq_ker]
    change Ideal.Quotient.mk (degreeIdeal K 3 e fbar) p.val = 0
    rw [Ideal.Quotient.eq_zero_iff_mem, hQbar]
    exact hpbar
  obtain ⟨z,hz⟩ := hMem
  choose u hu using fun i => exists_cofactor_lift (z i)
  let q := multiplication f t u
  refine ⟨q, ?_, ?_⟩
  · have hq : q ∈ (multiplication f t).range := ⟨u,rfl⟩
    rw [range_multiplication_eq_ker] at hq
    change Ideal.Quotient.mk (degreeIdeal K 4 e f) q.val = 0 at hq
    rw [Ideal.Quotient.eq_zero_iff_mem, degreeIdeal_pfaffianForms] at hq
    exact hq
  · change coordinateSection 3 (multiplication f t u).val = p.val
    rw [multiplication_val, map_sum, ← hz, multiplication_val]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_mul, hu i]
    rfl

omit [CharZero K] in
/-- Homogeneous lifts of three pure powers through the coordinate section
are weakly regular. This uses exactness of the four-generator complex
with the coordinate equation appended. -/
theorem lifts_of_coordinatePowers_isWeaklyRegular {t : ℕ} (ht : 0 < t)
    (g : Fin 3 → Forms K 4 t) (hLift : ∀ i, coordinateSection 3 (g i).val = X i ^ t) :
    IsWeaklyRegular (Poly K 4) [(g 0).val,(g 1).val,(g 2).val] := by
  let H : Forms K 4 1 := ⟨X 0, isHomogeneous_X K 0⟩
  let d := appendDegrees (fun _ : Fin 3 => t) 1
  let four := appendForms g H
  let Q := degreeIdeal K 4 d four
  have hH : (X 0 : Poly K 4) ∈ Q :=
    Ideal.subset_span ⟨Fin.last 3, appendForms_val_last g H⟩
  have hG (i : Fin 3) : (g i).val ∈ Q :=
    Ideal.subset_span ⟨i.castSucc, by simp [four]⟩
  have hP (i : Fin 4) : (X i : Poly K 4)^t ∈ Q := by
    induction i using Fin.cases with
    | zero =>
      obtain ⟨v,hv⟩ := Nat.exists_eq_succ_of_ne_zero ht.ne'
      rw [hv,pow_succ]
      exact Q.mul_mem_left _ hH
    | succ i =>
      have hzero : coordinateSection 3 ((X i.succ)^t - (g i).val) = 0 := by
        simp [hLift i]
      obtain ⟨u,hu⟩ := (coordinateSection_eq_zero_iff 3).mp hzero
      have hdiv : (X i.succ)^t - (g i).val ∈ Q :=
        hu.symm ▸ Q.mul_mem_right u hH
      exact sub_add_cancel ((X i.succ)^t) (g i).val ▸ Q.add_mem hdiv (hG i)
  have hd (i : Fin 4) : 0 < d i := by
    induction i using Fin.lastCases with
    | last =>
      change 0 < appendDegrees (fun _ : Fin 3 => t) 1 (Fin.last 3)
      rw [appendDegrees_last]
      decide
    | cast i =>
      change 0 < appendDegrees (fun _ : Fin 3 => t) 1 i.castSucc
      rw [appendDegrees_castSucc]
      exact ht
  have hAcyclic := FrobergFour.KoszulFourGrade.acyclic_of_coordinatePowers_mem K
    (fun i => (four i).val) (fun _ => t) hP
  have hReg : prefixColonRegular four :=
    FrobergFour.Mixed.prefix_colon_of_homogeneous_firstExact d four hd hAcyclic.2.2.2
  have hWeak := hReg.weaklyRegular
  have hlist : (List.ofFn fun i => (four i).val) =
      [(g 0).val,(g 1).val,(g 2).val] ++ [X 0] := by
    rw [List.ofFn_succ, List.ofFn_succ, List.ofFn_succ, List.ofFn_succ, List.ofFn_zero]
    change [(four 0).val, (four 1).val, (four 2).val, (four 3).val] = _
    have h0 := appendForms_val_castSucc g H 0
    have h1 := appendForms_val_castSucc g H 1
    have h2 := appendForms_val_castSucc g H 2
    simpa [four,H] using congrArg₂ (· :: ·) h0
      (congrArg₂ (· :: ·) h1 (congrArg₂ (· :: ·) h2
        (congrArg (fun a => [a]) (appendForms_val_last g H))))
  rw [hlist, isWeaklyRegular_append_iff] at hWeak
  exact hWeak.1

theorem exists_regularTriples_pfaffian_of_coordinateSection_hilbert_zero
    {d t : ℕ} (ht : 0 < t) (M : Matrix (OddIndex d) (OddIndex d) (Poly K 4))
    (hM : ∀ i j, M i j = -M j i) (e : OddIndex d → ℕ)
    (hp : ∀ i, (signedMaximalPfaffians (Poly K 4) d M i).IsHomogeneous (e i))
    (hzero : hilbertFunction K 3
      (maximalPfaffianIdeal (Poly K 3) d (M.map (coordinateSection 3))) t = 0) :
    ∃ v : Fin 3 → Forms K 4 t,
      (∀ i, (v i).val ∈ maximalPfaffianIdeal (Poly K 4) d M) ∧
      IsWeaklyRegular (Poly K 4) [(v 0).val,(v 1).val,(v 2).val] ∧
      IsWeaklyRegular (Poly K 4) [(v 0).val^2,(v 1).val^2,(v 2).val^2] := by
  let x (i : Fin 3) : Forms K 3 t := ⟨X i ^ t,isHomogeneous_X_pow i t⟩
  have hx (i) : (x i).val ∈ maximalPfaffianIdeal (Poly K 3) d (M.map (coordinateSection 3)) :=
    (hilbertFunction_eq_zero_iff _ t).mp hzero (x i)
  choose v hv using fun i => exists_pfaffian_degree_lift_of_coordinateSection d t M hM e hp (x i) (hx i)
  have hEval (i) : coordinateSection 3 (v i).val = X i ^ t := (hv i).2
  let v' (i : Fin 3) : Forms K 4 (t+t) :=
    ⟨(v i).val^2, by
      change ((v i).val^2).IsHomogeneous (t+t)
      rw [pow_two]
      exact (v i).property.mul (v i).property⟩
  refine ⟨v, (fun i => (hv i).1), lifts_of_coordinatePowers_isWeaklyRegular ht v hEval, ?_⟩
  have hEval' (i) : coordinateSection 3 (v' i).val = X i ^ (t+t) := by
    change coordinateSection 3 ((v i).val^2) = _
    rw [map_pow,hEval,pow_add,pow_two]
  exact lifts_of_coordinatePowers_isWeaklyRegular (by omega) v' hEval'

/-- The no-projective-point condition on the reduced plane of the weighted
family gives a vanishing homogeneous component. -/
theorem exists_coordinateSection_hilbert_zero_of_no_projective_zero
    (d : ℕ) (M : Matrix (OddIndex d) (OddIndex d) (Poly K 4))
    (hM : ∀ i j, M i j = -M j i) (e : OddIndex d → ℕ)
    (hp : ∀ i, (signedMaximalPfaffians (Poly K 4) d M i).IsHomogeneous (e i))
    (hPoint : ∀ (E : Type u) [Field E] [Algebra K E] [CharZero E]
      (j : Fin 3) (a : Fin 3 → E), a j = 1 →
        (∀ i, aeval a (signedMaximalPfaffians (Poly K 3) d (M.map (coordinateSection 3)) i) = 0) →
        False) :
    ∃ t : ℕ, 0 < t ∧ hilbertFunction K 3
      (maximalPfaffianIdeal (Poly K 3) d (M.map (coordinateSection 3))) t = 0 := by
  let p := signedMaximalPfaffians (Poly K 3) d (M.map (coordinateSection 3))
  have hp' (i) : (p i).IsHomogeneous (e i) := by
    have hm : coordinateSection 3 (signedMaximalPfaffians (Poly K 4) d M i) = p i :=
      map_signedMaximalPfaffians (Poly K 4) (coordinateSection (K := K) 3).toRingHom d M hM i
    rw [← hm]
    exact coordinateSection_isHomogeneous 3 (hp i)
  exact exists_positive_hilbert_zero_of_no_projective_zero (by decide) p e hp' hPoint

end FrobergFourMixed

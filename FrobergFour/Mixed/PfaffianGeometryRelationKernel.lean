module

public import FrobergFour.Mixed.PfaffianGeometrySquare
public import FrobergFour.Mixed.PfaffianGeometryBoundary
public import FrobergFour.Mixed.PfaffianPerturbation

/-! A degreewise relation whose coefficients vanish on the point scheme
is a Koszul boundary under the degree bounds in Lemma B.1. -/

@[expose] public section

noncomputable section

open scoped BigOperators Matrix

namespace FrobergFourMixed

open MvPolynomial Matrix RingTheory.Sequence
open FrobergFour.Pfaffian FrobergFour.PfaffianResolution

private theorem sum_embedding_of_support {A B R : Type*} [Fintype A] [Fintype B]
    [AddCommMonoid R] (e : A ↪ B) (f : B → R)
    (h : ∀ b, b ∉ Set.range e → f b = 0) : (∑ a, f (e a)) = ∑ b, f b := by
  classical
  rw [← Finset.sum_map]
  apply Finset.sum_subset (Finset.subset_univ _)
  intro b _ hb
  apply h b
  rintro ⟨a, rfl⟩
  exact hb (Finset.mem_map.mpr ⟨a, Finset.mem_univ _, rfl⟩)

variable {K : Type*} [Field K] [CharZero K] {n r : ℕ}

theorem pfaffian_relation_mem_boundary_of_coefficients_in_ideal
    (d θ t : ℕ)
    (M : Matrix (OddIndex (d+1)) (OddIndex (d+1)) (Poly K n))
    (hSkew : ∀ i j, M i j = -M j i)
    (e : OddIndex (d+1) → ℕ)
    (hPf : ∀ i, (signedMaximalPfaffians (Poly K n) (d+1) M i).IsHomogeneous (e i))
    (hM : MatrixHasShifts M e (fun i => θ - e i))
    {a b c a' b' c' : Poly K n}
    (hreg : IsWeaklyRegular (Poly K n) [a,b,c])
    (ha : a ∈ maximalPfaffianIdeal (Poly K n) (d+1) M)
    (hb : b ∈ maximalPfaffianIdeal (Poly K n) (d+1) M)
    (hc : c ∈ maximalPfaffianIdeal (Poly K n) (d+1) M)
    (hreg' : IsWeaklyRegular (Poly K n) [a',b',c'])
    (ha' : a' ∈ (maximalPfaffianIdeal (Poly K n) (d+1) M)^2)
    (hb' : b' ∈ (maximalPfaffianIdeal (Poly K n) (d+1) M)^2)
    (hc' : c' ∈ (maximalPfaffianIdeal (Poly K n) (d+1) M)^2)
    (T : Set (OddIndex (d+1))) (emb : T ↪ Fin r)
    {g : Fin r → ℕ} (f : (j : Fin r) → Forms K n (g j))
    (hDeg : ∀ i : T, g (emb i) = e i.val)
    (hForms : ∀ i : T, (f (emb i)).val = signedMaximalPfaffians (Poly K n) (d+1) M i.val)
    (hIn : ∀ j, (f j).val ∈ maximalPfaffianIdeal (Poly K n) (d+1) M)
    (hExtra : ∀ j, j ∉ Set.range emb → ∀ i, i ∉ T → t - g j < e i)
    (hTooSmall : ∀ i, i ∉ T → ∀ j, t < e i + (θ - e j))
    (x : (i : Fin r) → Multipliers K n (g i) t)
    (hRel : multiplication f t x = 0)
    (hInQ : ∀ i, (x i).val ∈ maximalPfaffianIdeal (Poly K n) (d+1) M) :
    x ∈ (koszulBoundary f t).range := by
  classical
  let Q := maximalPfaffianIdeal (Poly K n) (d+1) M
  let P := pfaffianForms M e hPf
  let p := signedMaximalPfaffians (Poly K n) (d+1) M
  let G : Set (Fin r) := Set.range emb
  have hId : idealOfForms P = Q := rfl
  have hRet : retainedIdeal P T = retainedIdeal f G := by
    unfold retainedIdeal
    congr 1
    ext h
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨⟨emb i, ⟨i,rfl⟩⟩, hForms i⟩
    · rintro ⟨j, rfl⟩
      obtain ⟨i, hi⟩ := j.property
      refine ⟨i, ?_⟩
      change p i.val = (f j.val).val
      rw [← hi]
      exact (hForms i).symm
  have hXLow (j : Fin r) (hj : j ∉ G) : (x j).val ∈ retainedIdeal f G := by
    by_cases ht : g j ≤ t
    · have h : (x j).val.IsHomogeneous (t - g j) := by
        simpa [Multipliers, ht] using (x j).property
      have hQ : (x j).val ∈ idealOfForms P := hId.symm ▸ hInQ j
      rw [← hRet]
      exact mem_retainedIdeal_of_low_degree P T (hExtra j hj) ⟨(x j).val,h⟩ hQ
    · have h : (x j).val = 0 := by simpa [Multipliers, ht] using (x j).property
      rw [h]
      exact Ideal.zero_mem _
  obtain ⟨z, hz, hzExtra, hzQ⟩ := exists_boundary_cancel_unretained f t G x hXLow Q hIn
  let y := x - z
  have hyQ (i) : (y i).val ∈ Q := Q.sub_mem (hInQ i) (hzQ i)
  have hyExtra (i) (hi : i ∉ G) : y i = 0 := by
    change x i - z i = 0
    rw [hzExtra i hi, sub_self]
  have hyRel : multiplication f t y = 0 := by
    obtain ⟨u, rfl⟩ := hz
    have hm := LinearMap.congr_fun (multiplication_comp_koszulBoundary_zero f t) u
    change multiplication f t (koszulBoundary f t u) = 0 at hm
    change multiplication f t (x - koszulBoundary f t u) = 0
    rw [map_sub, hm, hRel, sub_zero]
  let yP (i : OddIndex (d+1)) : Poly K n :=
    if hi : i ∈ T then (y (emb ⟨i,hi⟩)).val else 0
  have hY (i : OddIndex (d+1)) :
      ∃ w : (j : OddIndex (d+1)) → Multipliers K n (e i + e j) t,
        (∑ j, (w j).val * p j) = yP i ∧ (i ∉ T → ∀ j, (w j).val = 0) := by
    by_cases hi : i ∈ T
    · let j₀ := emb ⟨i,hi⟩
      have hji : g j₀ = e i := hDeg ⟨i,hi⟩
      by_cases hti : e i ≤ t
      · obtain ⟨u, hu⟩ := Ideal.mem_span_range_iff_exists_fun.mp (hyQ j₀)
        have hForm : (y j₀).val.IsHomogeneous (t - e i) := by
          simpa [Multipliers, hji, hti] using (y j₀).property
        let w := fun j => projectMultiplier (e i + e j) t (u j)
        refine ⟨w, ?_, fun h => (h hi).elim⟩
        have h := congrArg (homogeneousComponent (t - e i)) hu
        rw [map_sum, homogeneousComponent_eq_self hForm] at h
        change (∑ j, homogeneousComponent (t - e i) (u j * (P j).val)) = (y j₀).val at h
        rw [show yP i = (y j₀).val by simp [yP,hi,j₀], ← h]
        apply Finset.sum_congr rfl
        intro j _
        rw [mul_comm (u j), homogeneousComponent_mul_project, ← projectMultiplier_add_left hti]
        exact mul_comm _ _
      · have hz' : (y j₀).val = 0 := by simpa [Multipliers, hji, hti] using (y j₀).property
        exact ⟨0, by simp [yP,hi,show y (emb ⟨i,hi⟩) = y j₀ from rfl,hz'],
          fun h => (h hi).elim⟩
    · exact ⟨0, by simp [yP, hi], by simp⟩
  choose w hw using hY
  let Y : Matrix (OddIndex (d+1)) (OddIndex (d+1)) (Poly K n) := fun i j => (w i j).val
  have hYP : Y *ᵥ p = yP := funext (fun i => (hw i).1)
  have hYPzero : p ⬝ᵥ (Y *ᵥ p) = 0 := by
    rw [hYP]
    let E : T ↪ OddIndex (d+1) := ⟨Subtype.val,Subtype.val_injective⟩
    have hsum₁ := sum_embedding_of_support E (fun i => p i * yP i)
      (by
        intro i hi
        have h : i ∉ T := fun h => hi ⟨⟨i,h⟩,rfl⟩
        simp [yP,h])
    have hsum₂ := sum_embedding_of_support emb (fun j => (f j).val * (y j).val)
      (by
        intro j hj
        rw [hyExtra j hj, Submodule.coe_zero, mul_zero])
    change (∑ i, p i * yP i) = _
    have hsum0 := congrArg Subtype.val hyRel
    rw [multiplication_val, Submodule.coe_zero] at hsum0
    calc
      _ = ∑ j, (f j).val * (y j).val := by
        rw [← hsum₁, ← hsum₂]
        apply Finset.sum_congr rfl
        intro i _
        change p i.val * yP i.val = _
        rw [hForms i]
        simp only [yP, dite_eq_left i.property]
        rfl
      _ = 0 := hsum0
  obtain ⟨Z, hZ, hZdeg, hZsupport, hZp⟩ := retained_product_relation_is_skew
    d M hSkew e θ t hM hreg ha hb hc hreg' ha' hb' hc' (Tᶜ : Set _) hTooSmall Y
    (fun i j => (w i j).property) (fun i hi j => (hw i).2 hi j) hYPzero
  have hzY : Z *ᵥ p = yP := hZp.trans hYP
  let pick (j : Fin r) (h : j ∈ G) : T := Classical.choose h
  have hPick (j : Fin r) (h : j ∈ G) : emb (pick j h) = j := Classical.choose_spec h
  have hIdPick (i : T) (h : emb i ∈ G) : pick (emb i) h = i := emb.injective (hPick _ h)
  let Z' : Matrix (Fin r) (Fin r) (Poly K n) := fun j k =>
    if hj : j ∈ G then if hk : k ∈ G then Z (pick j hj).val (pick k hk).val else 0 else 0
  have hZ' : Z'ᵀ = -Z' := by
    apply Matrix.ext
    intro j k
    change Z' k j = -Z' j k
    by_cases hj : j ∈ G
    · by_cases hk : k ∈ G
      · simp only [Z', dite_eq_left hj, dite_eq_left hk]
        exact congrFun (congrFun hZ (pick j hj).val) (pick k hk).val
      · simp only [Z', dite_eq_left hj, dite_eq_right hk, neg_zero]
    · by_cases hk : k ∈ G
      · simp only [Z', dite_eq_right hj, dite_eq_left hk, neg_zero]
      · simp only [Z', dite_eq_right hj, dite_eq_right hk, neg_zero]
  have hDegZ' (j k : Fin r) : Z' j k ∈ Multipliers K n (g j + g k) t := by
    by_cases hj : j ∈ G
    · by_cases hk : k ∈ G
      · have hgj : g j = e (pick j hj).val := (congrArg g (hPick j hj)).symm.trans (hDeg _)
        have hgk : g k = e (pick k hk).val := (congrArg g (hPick k hk)).symm.trans (hDeg _)
        simpa only [Z', dite_eq_left hj, dite_eq_left hk, hgj, hgk] using
          hZdeg (pick j hj).val (pick k hk).val
      · simp only [Z', dite_eq_left hj, dite_eq_right hk]
        exact Submodule.zero_mem _
    · simp only [Z', dite_eq_right hj]
      exact Submodule.zero_mem _
  have hZ'f : (fun i => (y i).val) = Z' *ᵥ (fun j => (f j).val) := by
    funext j
    change (y j).val = ∑ k, Z' j k * (f k).val
    by_cases hj : j ∈ G
    · have hsum₁ := sum_embedding_of_support emb (fun k => Z' j k * (f k).val) (by
        intro k hk
        simp only [Z', dite_eq_left hj, dite_eq_right (show k ∉ G from hk), zero_mul])
      rw [← hsum₁]
      let i := pick j hj
      have hsum₂ := sum_embedding_of_support
        (⟨Subtype.val, Subtype.val_injective⟩ : T ↪ OddIndex (d+1))
        (fun k => Z i.val k * p k) (by
          intro k hk
          have hn : k ∉ T := fun h => hk ⟨⟨k,h⟩,rfl⟩
          rw [(hZsupport k hn i.val).2, zero_mul])
      have hval : yP i.val = (y j).val := by
        rw [show yP i.val = (y (emb i)).val by simp only [yP, dite_eq_left i.property]]
        exact congrArg (fun k => (y k).val) (hPick j hj)
      have hZi := congrFun hzY i.val
      change ∑ k, Z i.val k * p k = yP i.val at hZi
      rw [← hval, ← hZi, ← hsum₂]
      apply Finset.sum_congr rfl
      intro k _
      have hk : emb k ∈ G := ⟨k, rfl⟩
      rw [show Z' j (emb k) = Z i.val k.val by
        simp only [Z', dite_eq_left hj, dite_eq_left hk, hIdPick]
        rfl, hForms k]
      rfl
    · rw [hyExtra j hj]
      simp only [Z', dite_eq_right hj, zero_mul, Finset.sum_const_zero, Submodule.coe_zero]
  have hyB := mem_koszulBoundary_of_skew_tensor f t Z' hZ' hDegZ' y hZ'f
  have hSum : x = y + z := by
    change x = x - z + z
    exact (sub_add_cancel x z).symm
  exact hSum ▸ (koszulBoundary f t).range.add_mem hyB hz

omit [CharZero K] in
/-- The polynomial coefficient criterion gives the kernel inclusion needed
by the chart perturbation theorem. The chart condition only concerns
homogeneous forms, since the chart coordinate itself evaluates to one. -/
theorem chartRelationEvaluation_ker_le_of_polynomial_membership
    {E : Type*} [Field E] [Algebra K E] (A : Poly K n →ₐ[K] E)
    {g : Fin r → ℕ} (f : (i : Fin r) → Forms K n (g i)) (t : ℕ)
    (Q : Ideal (Poly K n))
    (hChart : ∀ v (p : Forms K n v), A p.val = 0 → p.val ∈ Q)
    (hBoundary : ∀ x : (i : Fin r) → Multipliers K n (g i) t,
      multiplication f t x = 0 → (∀ i, (x i).val ∈ Q) →
        x ∈ (koszulBoundary f t).range) :
    (FrobergFour.Mixed.chartRelationEvaluation A f t).ker ≤
      (koszulBoundary f t).range.comap (multiplication f t).ker.subtype := by
  intro x hx
  change x.val ∈ (koszulBoundary f t).range
  apply hBoundary _ (LinearMap.mem_ker.mp x.property)
  intro i
  have hz : A (x.val i).val = 0 := by
    have h := congrFun (LinearMap.mem_ker.mp hx) i
    simpa only [FrobergFour.Mixed.chartRelationEvaluation_apply, Pi.zero_apply] using h
  by_cases ht : g i ≤ t
  · have hh : (x.val i).val.IsHomogeneous (t - g i) := by
      simpa [Multipliers, ht] using (x.val i).property
    exact hChart (t - g i) ⟨_, hh⟩ hz
  · have hh : (x.val i).val = 0 := by simpa [Multipliers, ht] using (x.val i).property
    rw [hh]
    exact Q.zero_mem

end FrobergFourMixed

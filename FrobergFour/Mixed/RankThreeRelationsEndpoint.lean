module

public import FrobergFour.Mixed.RankThreeSection
public import FrobergFour.Mixed.PfaffianMiddleDegree

/-! # Deformation of a section of a rank-three kernel

The alternating presentation of the zero scheme can also be used for the
relation lifting calculation. The complementary shifts of the extra rows
and the common degree of the auxiliary section coordinates give the bounds
needed to transport the Koszul and conormal relations.
-/

@[expose] public section

noncomputable section

open scoped BigOperators Matrix

namespace FrobergFour.Mixed.RankThree

open Matrix MvPolynomial RingTheory.Sequence
open FrobergFourMixed FrobergFourMixed.PfaffianHomogeneity
open FrobergFour.Pfaffian FrobergFour.PfaffianResolution

variable {K : Type*} [Field K] [CharZero K] {b r : ℕ}

private theorem sectionDegree_sub_weight (N : ℕ)
    (e : Fin (b + 3) → ℕ) (s : Fin b → ℕ)
    (hs : ∀ j, s j ≤ 2 * N) (i : Fin (b + 3) ⊕ Fin b) :
    (sectionGeneratorDegree N e s i : ℤ) + sectionWeight N e s i = N := by
  cases i with
  | inl a => simp [sectionGeneratorDegree, sectionWeight]
  | inr a =>
    have h := hs a
    simp only [sectionGeneratorDegree, sectionWeight, Sum.elim_inr, Nat.cast_sub h, Nat.cast_mul,
      Nat.cast_ofNat]
    ring

private theorem degree_le_det (N : ℕ) (e : Fin (b + 3) → ℕ) (s : Fin b → ℕ)
    (he : ∀ i, e i ≤ 2 * N) (i : Fin (b + 3) ⊕ Fin b) :
    sectionGeneratorDegree N e s i ≤ 2 * N := by
  cases i with
  | inl a => exact he a
  | inr a => exact Nat.sub_le _ _

private theorem use_rankThreeSection_presentation
    (p t : ℕ) (ht : t = 2 * p - 1 ∨ t = 2 * p) (hp : 1 ≤ p)
    (e : Fin (b + 3) → ℕ) (s : Fin b → ℕ)
    (he : ∀ i, e i ≤ p) (hs : ∀ j, s j ≤ p + 1)
    (hspread : ∀ i j, t + s i < 2 * (p + 1) + s j)
    (hdet : (∑ i, e i) = (∑ j, s j) + 2 * (p + 1))
    (B : Matrix (Fin (b + 3)) (Fin (b + 3)) (Poly K 4))
    (A : Matrix (Fin b) (Fin (b + 3)) (Poly K 4))
    (hB : ∀ i j, WeightedDegree 1 (B i j) ((((p + 1 : ℕ) : ℤ) - e i) + (((p + 1 : ℕ) : ℤ) - e j)))
    (hSkew : ∀ i j, B i j = -B j i)
    (hA : MatrixHasShifts A.transpose e s)
    {R : Type*} (ret : R ↪ Fin (b + 3)) (toPrescribed : R ↪ Fin r)
    (hAux : ∀ i ∉ Set.range ret, e i = p ∧ ∀ j, s j = p + 1)
    {d : Fin r → ℕ} (F : (i : Fin r) → Forms K 4 (d i))
    (hDeg : ∀ i, d (toPrescribed i) = e (ret i))
    (hForms : ∀ i, (F (toPrescribed i)).val = sectionCoordinates B A (ret i))
    (hExtra : ∀ i ∉ Set.range toPrescribed, p < d i)
    {P : Prop}
    (useData : ∀ (w : OddIndex (b + 1) → ℕ) (T : Set (OddIndex (b + 1)))
      (target : T ↪ Fin r),
      (∀ i, w i ≤ 2 * (p + 1)) →
      (∀ i, (signedMaximalPfaffians (Poly K 4) (b + 1) (sectionMatrix B A) i).IsHomogeneous (w i)) →
      MatrixHasShifts (sectionMatrix B A) w (fun i => 2 * (p + 1) - w i) →
      (∑ i, (((2 * (p + 1) : ℕ) : ℤ) - 2 * (w i : ℤ))) = (2 * (p + 1) : ℕ) →
      (∀ i : T, d (target i) = w i.val) →
      (∀ i : T, (F (target i)).val =
        signedMaximalPfaffians (Poly K 4) (b + 1) (sectionMatrix B A) i.val) →
      (∀ i ∉ Set.range target, ∀ j ∉ T, t - d i < w j) →
      (∀ i ∉ T, ∀ j, t < w i + (2 * (p + 1) - w j)) →
      (∀ i ∉ T, ∀ j ∉ T, 2 * (p + 1) - 4 < w i + w j) →
      P) : P := by
  classical
  let N := p + 1
  let w (u : OddIndex (b + 1)) := sectionGeneratorDegree N e s (sectionIndex b u)
  let W (u : OddIndex (b + 1)) := sectionWeight N e s (sectionIndex b u)
  let source : Fin (b + 3) ↪ OddIndex (b + 1) :=
    (Function.Embedding.inl : Fin (b + 3) ↪ Fin (b + 3) ⊕ Fin b).trans (sectionIndex b).symm.toEmbedding
  let emb := ret.trans source
  let T := Set.range emb
  let src (i : T) : R := Classical.choose i.property
  have hsrc (i : T) : emb (src i) = i.val := Classical.choose_spec i.property
  have hsrc' (i : R) (h : emb i ∈ T) : src ⟨emb i, h⟩ = i := emb.injective (hsrc _)
  let target : T ↪ Fin r :=
    ⟨fun i => toPrescribed (src i), by
      intro i j h
      exact Subtype.ext ((hsrc i).symm.trans ((congrArg emb (toPrescribed.injective h)).trans (hsrc j)))⟩
  have htarget : Set.range target = Set.range toPrescribed := by
    ext j
    constructor
    · rintro ⟨i, rfl⟩
      exact Set.mem_range_self _
    · rintro ⟨i, rfl⟩
      exact ⟨⟨emb i, Set.mem_range_self _⟩, congrArg toPrescribed (hsrc' i _)⟩
  have hwSource (i : Fin (b + 3)) : w (source i) = e i := by
    simp [w, source, sectionGeneratorDegree]
  have hθe (i : Fin (b + 3)) : e i ≤ 2 * N := by have := he i; dsimp [N]; omega
  have hθs (j : Fin b) : s j ≤ 2 * N := by have := hs j; dsimp [N]; omega
  have hθ (i : OddIndex (b + 1)) : w i ≤ 2 * N := degree_le_det N e s hθe _
  have hwCases (i : OddIndex (b + 1)) : (∃ a, i = source a) ∨
      ∃ j : Fin b, i = (sectionIndex b).symm (.inr j) := by
    cases h : sectionIndex b i with
    | inl a => exact Or.inl ⟨a, (Equiv.eq_symm_apply _).mpr h⟩
    | inr j => exact Or.inr ⟨j, (Equiv.eq_symm_apply _).mpr h⟩
  have hwTarget (j : Fin b) : w ((sectionIndex b).symm (.inr j)) = 2 * N - s j := by
    simp [w, sectionGeneratorDegree]
  have hmin (i : OddIndex (b + 1)) (hi : i ∉ T) : p ≤ w i := by
    rcases hwCases i with ⟨a, rfl⟩ | ⟨j, rfl⟩
    · rw [hwSource]
      exact (hAux a (fun ⟨k, hk⟩ => hi ⟨k, congrArg source hk⟩)).1.ge
    · rw [hwTarget]
      have := hs j
      dsimp [N]
      omega
  have hRelation (i : OddIndex (b + 1)) (hi : i ∉ T) (j : OddIndex (b + 1)) :
      t < w i + (2 * N - w j) := by
    rcases hwCases i with ⟨a, rfl⟩ | ⟨k, rfl⟩
    · obtain ⟨hea, hsa⟩ := hAux a (fun ⟨i, hi'⟩ => hi ⟨i, congrArg source hi'⟩)
      rw [hwSource, hea]
      rcases hwCases j with ⟨a', rfl⟩ | ⟨j', rfl⟩
      · rw [hwSource]
        have := he a'
        dsimp [N]
        omega
      · rw [hwTarget, hsa]
        dsimp [N]
        omega
    · rw [hwTarget]
      have hsk := hs k
      rcases hwCases j with ⟨a', rfl⟩ | ⟨j', rfl⟩
      · rw [hwSource]
        have := he a'
        dsimp [N]
        omega
      · rw [hwTarget]
        have hS := hspread k j'
        have hsj' := hs j'
        dsimp [N]
        omega
  have hBalance : (∑ i : OddIndex (b + 1), ((2 * N : ℕ) - 2 * (w i : ℤ))) = (2 * N : ℕ) := by
    have hW (i : OddIndex (b + 1)) :
        ((2 * N : ℕ) : ℤ) - 2 * (w i : ℤ) = 2 * W i := by
      have h := sectionDegree_sub_weight N e s hθs (sectionIndex b i)
      change (w i : ℤ) + W i = N at h
      push_cast
      omega
    simp_rw [hW]
    rw [← Finset.mul_sum]
    have hsum : (∑ i, W i) = (N : ℤ) := by
      exact (Fintype.sum_equiv (sectionIndex b) W (sectionWeight N e s) (fun _ => rfl)).trans
        (sum_sectionWeight N e s hdet)
    rw [hsum, Nat.cast_mul, Nat.cast_ofNat]
  have hFormDegree (i : T) : d (target i) = w i.val := by
    rw [← hsrc i]
    exact (hDeg _).trans (hwSource _).symm
  have hFormValue (i : T) : (F (target i)).val =
      signedMaximalPfaffians (Poly K 4) (b + 1) (sectionMatrix B A) i.val := by
    rw [← hsrc i]
    exact hForms _
  refine useData w T target hθ ?_ ?_ hBalance hFormDegree hFormValue ?_
    hRelation ?_
  · exact sectionMaximalPfaffians_homogeneous N e s B A hB hSkew hA hθs hdet
  · exact sectionMatrix_hasShifts N e s B A hB hA hθe hθs
  · intro i hi j hj
    rw [htarget] at hi
    have hd := hExtra i hi
    have hminj := hmin j hj
    omega
  · intro i hi j hj
    have hi' := hmin i hi
    have hj' := hmin j hj
    omega

/-- The geometric section data and the rectangular generation result give
the generic vanishing needed by Proposition 4.1. -/
theorem generic_vanish_of_rankThreeSection
    (p t : ℕ) (ht : t = 2 * p - 1 ∨ t = 2 * p) (hp : 1 ≤ p)
    (e : Fin (b + 3) → ℕ) (s : Fin b → ℕ)
    (he : ∀ i, e i ≤ p) (hs : ∀ j, s j ≤ p + 1)
    (hspread : ∀ i j, t + s i < 2 * (p + 1) + s j)
    (hdet : (∑ i, e i) = (∑ j, s j) + 2 * (p + 1))
    (B : Matrix (Fin (b + 3)) (Fin (b + 3)) (Poly K 4))
    (A : Matrix (Fin b) (Fin (b + 3)) (Poly K 4))
    (hB : ∀ i j, WeightedDegree 1 (B i j) ((((p + 1 : ℕ) : ℤ) - e i) + (((p + 1 : ℕ) : ℤ) - e j)))
    (hSkew : ∀ i j, B i j = -B j i)
    (hA : MatrixHasShifts A.transpose e s)
    {R : Type*} (ret : R ↪ Fin (b + 3)) (toPrescribed : R ↪ Fin r)
    (hAux : ∀ i ∉ Set.range ret, e i = p ∧ ∀ j, s j = p + 1)
    {d : Fin r → ℕ} (F : (i : Fin r) → Forms K 4 (d i))
    (hDeg : ∀ i, d (toPrescribed i) = e (ret i))
    (hForms : ∀ i, (F (toPrescribed i)).val = sectionCoordinates B A (ret i))
    (hExtra : ∀ i ∉ Set.range toPrescribed, p < d i)
    (hF : ∀ i, (F i).val ∈ maximalPfaffianIdeal (Poly K 4) (b + 1) (sectionMatrix B A))
    (hDegree : ∀ f : Forms K 4 t,
      f.val ∈ maximalPfaffianIdeal (Poly K 4) (b + 1) (sectionMatrix B A) ↔
        f.val ∈ degreeIdeal K 4 d F)
    (hSection : ∃ u : ℕ, 0 < u ∧ hilbertFunction K 3
      (maximalPfaffianIdeal (Poly K 3) (b + 1) ((sectionMatrix B A).map (coordinateSection 3))) u = 0)
    (hField : IsField (Poly K 3 ⧸
      (maximalPfaffianIdeal (Poly K 4) (b + 1) (sectionMatrix B A)).map (coordinateAtOne 3).toRingHom)) :
    genericHilbertFunction 4 d t = 0 ∨ genericFirstKoszulHomology 4 d t = 0 := by
  refine use_rankThreeSection_presentation p t ht hp e s he hs hspread hdet B A hB hSkew hA
    ret toPrescribed hAux F hDeg hForms hExtra ?_
  intro w T target hθ hPf hM hBalance hFormDegree hFormValue hExtra' hRelation hOmit
  exact generic_vanish_of_pfaffian_middleDegree_of_section (b + 1) (2 * (p + 1)) t
    (sectionMatrix B A) (sectionMatrix_skew B A hSkew) w hPf hM (by omega) (by omega) hθ
    hBalance T target F hFormDegree hFormValue hF hExtra' hRelation hOmit (by omega)
    hDegree hSection hField

/-- A relation on the prescribed forms whose coefficients vanish on the
section is a Koszul boundary in the tested degree. -/
theorem kernelChart_prescribedBoundary
    (p t : ℕ) (ht : t = 2 * p - 1 ∨ t = 2 * p) (hp : 1 ≤ p)
    (e : Fin (b + 3) → ℕ) (s : Fin b → ℕ)
    (he : ∀ i, e i ≤ p) (hs : ∀ j, s j ≤ p + 1)
    (hspread : ∀ i j, t + s i < 2 * (p + 1) + s j)
    (hdet : (∑ i, e i) = (∑ j, s j) + 2 * (p + 1))
    (B : Matrix (Fin (b + 3)) (Fin (b + 3)) (Poly K 4))
    (A : Matrix (Fin b) (Fin (b + 3)) (Poly K 4))
    (hB : ∀ i j, WeightedDegree 1 (B i j) ((((p + 1 : ℕ) : ℤ) - e i) + (((p + 1 : ℕ) : ℤ) - e j)))
    (hSkew : ∀ i j, B i j = -B j i)
    (hA : MatrixHasShifts A.transpose e s)
    {R : Type*} (ret : R ↪ Fin (b + 3)) (toPrescribed : R ↪ Fin r)
    (hAux : ∀ i ∉ Set.range ret, e i = p ∧ ∀ j, s j = p + 1)
    {d : Fin r → ℕ} (F : (i : Fin r) → Forms K 4 (d i))
    (hDeg : ∀ i, d (toPrescribed i) = e (ret i))
    (hForms : ∀ i, (F (toPrescribed i)).val = sectionCoordinates B A (ret i))
    (hExtra : ∀ i ∉ Set.range toPrescribed, p < d i)
    (hF : ∀ i, (F i).val ∈ maximalPfaffianIdeal (Poly K 4) (b + 1) (sectionMatrix B A))
    (hSection : ∃ u : ℕ, 0 < u ∧ hilbertFunction K 3
      (maximalPfaffianIdeal (Poly K 3) (b + 1) ((sectionMatrix B A).map (coordinateSection 3))) u = 0)
    (x : (i : Fin r) → Multipliers K 4 (d i) t)
    (hMul : multiplication F t x = 0)
    (hQ : ∀ i, (x i).val ∈ maximalPfaffianIdeal (Poly K 4) (b + 1) (sectionMatrix B A)) :
    x ∈ (koszulBoundary F t).range := by
  refine use_rankThreeSection_presentation p t ht hp e s he hs hspread hdet B A hB hSkew hA
    ret toPrescribed hAux F hDeg hForms hExtra ?_
  intro w T target _ hPf hM _ hFormDegree hFormValue hExtra' hRelation _
  obtain ⟨u, hu, hz⟩ := hSection
  let M := sectionMatrix B A
  let Q := maximalPfaffianIdeal (Poly K 4) (b + 1) M
  obtain ⟨v, hv, hReg, hReg'⟩ := exists_regularTriples_pfaffian_of_coordinateSection_hilbert_zero
    hu M (sectionMatrix_skew B A hSkew) w hPf hz
  have hPowers (i : Fin 3) : (v i).val ^ 2 ∈ Q ^ 2 := by
    rw [pow_two, pow_two]
    exact Ideal.mul_mem_mul (hv i) (hv i)
  exact pfaffian_relation_mem_boundary_of_coefficients_in_ideal b (2 * (p + 1)) t M
    (sectionMatrix_skew B A hSkew) w hPf hM hReg (hv 0) (hv 1) (hv 2) hReg'
    (hPowers 0) (hPowers 1) (hPowers 2) T target F hFormDegree hFormValue hF hExtra' hRelation
    x hMul hQ

end FrobergFour.Mixed.RankThree

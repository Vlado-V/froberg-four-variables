module

public import FrobergFour.Mixed.StarPlane
public import FrobergFour.Mixed.PfaffianWeights
public import FrobergFour.Mixed.PfaffianGeometryGrading
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.Data.Finset.Sum
public import Mathlib.Data.Fintype.Sum
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Tactic

/-! A finite interpolation specialization for the even alternating block in
Lemma B.3. -/

@[expose] public section

noncomputable section

namespace FrobergFourMixed.EvenAugmentedBlock

open Finset MvPolynomial Matrix
open scoped BigOperators

variable {K : Type*} [Field K]

private theorem exists_prescribed_minors [Infinite K]
    {R C J : Type*} [Fintype J] {V : J → Type*}
    [∀ j, Fintype (V j)] [∀ j, DecidableEq (V j)]
    (row : ∀ j, V j ↪ R) (col : ∀ j, V j ↪ C) :
    ∃ W : Matrix R C K, ∀ j, (W.submatrix (row j) (col j)).det ≠ 0 := by
  classical
  let A : Matrix R C (MvPolynomial (R × C) K) := Matrix.of fun i c => X (i, c)
  let P (j : J) := (A.submatrix (row j) (col j)).det
  have hP (j) : P j ≠ 0 := by
    let a (v : R × C) : K := if ∃ i : V j, v = (row j i, col j i) then 1 else 0
    have heq : (eval a).mapMatrix (A.submatrix (row j) (col j)) = 1 := by
      ext i c
      change eval a (X (row j i, col j c)) = (1 : Matrix (V j) (V j) K) i c
      rw [eval_X, Matrix.one_apply]
      by_cases h : i = c
      · subst c
        simp [a]
      · have hne : ¬∃ v : V j, (row j i, col j c) = (row j v, col j v) := by
          rintro ⟨v, he⟩
          exact h (((row j).injective (congrArg Prod.fst he)).trans
            ((col j).injective (congrArg Prod.snd he)).symm)
        rw [show a (row j i, col j c) = 0 by simp only [a, ite_eq_right hne]]
        simp [h]
    intro hz
    have hev := congrArg (eval a) hz
    change eval a ((A.submatrix (row j) (col j)).det) = eval a 0 at hev
    rw [RingHom.map_det, heq, det_one, map_zero] at hev
    exact one_ne_zero hev
  have hprod : (∏ j, P j) ≠ 0 := prod_ne_zero_iff.mpr (fun j _ => hP j)
  have hex : ∃ a : R × C → K, eval a (∏ j, P j) ≠ 0 := by
    by_contra! h
    apply hprod
    apply MvPolynomial.funext
    intro a
    simpa only [map_zero] using h a
  obtain ⟨a, ha⟩ := hex
  refine ⟨Matrix.of (fun i c => a (i, c)), ?_⟩
  rw [map_prod, prod_ne_zero_iff] at ha
  intro j
  have h := ha j (mem_univ j)
  change eval a ((A.submatrix (row j) (col j)).det) ≠ 0 at h
  rw [RingHom.map_det] at h
  have heq : (eval a).mapMatrix (A.submatrix (row j) (col j)) =
      (Matrix.of (fun i c => a (i, c))).submatrix (row j) (col j) := by
    ext i c
    exact eval_X (f := a) _
  rwa [heq] at h

private theorem scaled_columns_surjective {R C V : Type*}
    [Fintype C] [Fintype V] [DecidableEq V] (W : Matrix R C K)
    (row : V ↪ R) (pick : V ↪ C) (entry : C → K)
    (hentry : ∀ i, entry (pick i) ≠ 0) (hdet : (W.submatrix row pick).det ≠ 0)
    (w : V → K) :
    ∃ a : C → K, (∑ c, a c • (fun i => W (row i) c * entry c)) = w := by
  classical
  let M := W.submatrix row pick
  have hsurj : Function.Surjective M.mulVec :=
    Matrix.mulVec_surjective_iff_isUnit.mpr (Matrix.isUnit_iff_isUnit_det _ |>.mpr
      (isUnit_iff_ne_zero.mpr hdet))
  obtain ⟨x, hx⟩ := hsurj w
  let a (c : C) := ∑ j, if pick j = c then x j / entry c else 0
  refine ⟨a, ?_⟩
  funext i
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, a, Finset.sum_mul]
  calc
    (∑ c : C, ∑ j : V, (if pick j = c then x j / entry c else 0) *
        (W (row i) c * entry c)) =
        ∑ j : V, ∑ c : C, (if pick j = c then x j / entry c else 0) *
          (W (row i) c * entry c) := sum_comm
    _ = ∑ j : V, W (row i) (pick j) * x j := by
      apply sum_congr rfl
      intro j _
      rw [sum_eq_single (pick j)]
      · simp only [ite_true]
        calc
          _ = W (row i) (pick j) * (x j / entry (pick j) * entry (pick j)) := by ring
          _ = _ := by rw [div_mul_cancel₀ _ (hentry j)]
      · intro c _ hc
        simp [hc.symm]
      · simp
    _ = w i := congrFun hx i

private theorem card_filter_fin {n : ℕ} (p : ℕ → Prop) [DecidablePred p] :
    (univ.filter (fun i : Fin n => p i.val)).card = ((range n).filter p).card := by
  let e : Fin n ↪ ℕ := ⟨Fin.val, Fin.val_injective⟩
  have heq : (univ.filter (fun i : Fin n => p i.val)).map e = (range n).filter p := by
    ext i
    simp only [mem_map, mem_filter, mem_univ, true_and, mem_range, e, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨j, hj, rfl⟩
      exact ⟨j.isLt, hj⟩
    · rintro ⟨hi, hp⟩
      exact ⟨⟨i, hi⟩, hp, rfl⟩
  rw [← heq, card_map]

open PfaffianWeights StarInterpolation

variable {l M : ℕ}

abbrev PlaneLabel (l M : ℕ) := Fin l ⊕ Fin M

def omittedPlanes (l M : ℕ) (a : ℕ → ℕ) (c : Fin 6) : Finset (PlaneLabel l M) :=
  (univ.filter (fun i : Fin M => i.val ∈ cyclicOmissions M a c.val)).map Function.Embedding.inr

theorem omittedPlanes_card (a : ℕ → ℕ) (hM : 0 < M) (c : Fin 6) (hc : a c.val ≤ M) :
    (omittedPlanes l M a c).card = a c.val := by
  rw [omittedPlanes, card_map, card_filter_fin (fun i => i ∈ cyclicOmissions M a c.val)]
  have heq : (range M).filter (fun i => i ∈ cyclicOmissions M a c.val) =
      cyclicOmissions M a c.val := by
    ext i
    simp only [mem_filter]
    exact ⟨And.right, fun hi => ⟨cyclicOmissions_subset _ _ _ hM hi, hi⟩⟩
  rw [heq, cyclicOmissions_card M a c.val hc]

def surviving (a : ℕ → ℕ) (N : Finset (PlaneLabel l M)) : Finset (Fin 6) :=
  univ.filter fun c => N ⊆ univ \ omittedPlanes l M a c

theorem surviving_card (a : ℕ → ℕ) (hM : 0 < M)
    (hsum : prefixWeight a 6 ≤ 2 * M) (N : Finset (PlaneLabel l M)) (hN : N.card = 3) :
    2 * N.toLeft.card ≤ (surviving a N).card := by
  classical
  let lose (j : Fin M) : Finset (Fin 6) :=
    univ.filter fun c => j.val ∈ cyclicOmissions M a c.val
  let lost := N.toRight.biUnion lose
  have hlost : lost.card ≤ 2 * N.toRight.card := by
    refine card_biUnion_le.trans ?_
    have hbound : ∀ j ∈ N.toRight, (lose j).card ≤ 2 := by
      intro j _
      change (univ.filter (fun c : Fin 6 => j.val ∈ cyclicOmissions M a c.val)).card ≤ 2
      rw [card_filter_fin (fun c => j.val ∈ cyclicOmissions M a c)]
      exact cyclicOmissions_column_bound M 2 6 a hM hsum j.val
    have h := sum_le_sum hbound
    simpa [mul_comm] using h
  have hEq : surviving a N = univ \ lost := by
    ext c
    simp only [surviving, mem_filter, mem_univ, true_and, mem_sdiff, lost, mem_biUnion,
      lose]
    constructor
    · intro hs
      rintro ⟨j, hj, hlose⟩
      have hm : Sum.inr j ∈ N := mem_toRight.mp hj
      exact (mem_sdiff.mp (hs hm)).2
        (mem_map.mpr ⟨j, mem_filter.mpr ⟨mem_univ _, hlose⟩, rfl⟩)
    · intro hn x hx
      refine mem_sdiff.mpr ⟨mem_univ _, ?_⟩
      intro hmem
      obtain ⟨j, hj, rfl⟩ := mem_map.mp hmem
      exact hn ⟨j, mem_toRight.mpr hx, (mem_filter.mp hj).2⟩
  have hcards := card_toLeft_add_card_toRight (u := N)
  rw [hN] at hcards
  rw [hEq, card_sdiff_of_subset (subset_univ _)]
  simp only [card_univ, Fintype.card_fin]
  omega

private theorem columnFactor_homogeneous (L : PlaneLabel l M → Poly K 4)
    (hL : ∀ i, (L i).IsHomogeneous 1) (a : ℕ → ℕ) (hM : 0 < M)
    (c : Fin 6) (hc : a c.val ≤ M) :
    (∏ i ∈ omittedPlanes l M a c, L i).IsHomogeneous (a c.val) := by
  have hsum : (∑ _i ∈ omittedPlanes l M a c, (1 : ℕ)) = a c.val := by
    simp [omittedPlanes_card a hM c hc]
  have hp := IsHomogeneous.prod (omittedPlanes l M a c) L (fun _ => 1) (fun i _ => hL i)
  rwa [hsum] at hp

/-- The even block of Lemma B.3 has a spanning specialization in degree q.
The two rows for each marked plane have independent shifted multipliers,
equivalently the two columns of a skew block with that plane's equation.
Each of the six additional columns has its prescribed homogeneous degree. -/
theorem exists_spanning_even_block (K : Type*) [Field K] [CharZero K]
    (l M q : ℕ) (a : ℕ → ℕ) (hsize : l + M = q + 3) (hM : 0 < M)
    (ha : ∀ c : Fin 6, a c.val ≤ M) (hweight : prefixWeight a 6 ≤ 2 * M) :
    ∃ L : Fin l → Forms K 4 1,
      ∃ P : (c : Fin 6) → (Fin l × Fin 2) → Forms K 4 (a c.val),
        ∀ target : (Fin l × Fin 2) → Forms K 4 q,
          ∃ g : (c : Fin 6) → Multipliers K 4 (a c.val) q,
            ∃ y : (Fin l × Fin 2) → Multipliers K 4 1 q,
              ∀ u, (target u).val = (L u.1).val * (y u).val +
                ∑ c, (P c u).val * (g c).val := by
  classical
  let : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  let I := PlaneLabel l M
  let S : Finset I := univ
  let roots (i : I) : K := ((finSumFinEquiv i).val : ℕ)
  have hinj : Function.Injective roots :=
    Nat.cast_injective.comp (Fin.val_injective.comp finSumFinEquiv.injective)
  have hS : S.card = q + 3 := by
    simp [S, I, PlaneLabel, hsize]
  let ell (i : I) := evaluationForm 3 (roots i)
  have hell (i : I) : (ell i).IsHomogeneous 1 := evaluationForm_isHomogeneous 3 _
  let D (c : Fin 6) : Poly K 4 := ∏ i ∈ omittedPlanes l M a c, ell i
  have hD (c : Fin 6) : (D c).IsHomogeneous (a c.val) :=
    columnFactor_homogeneous ell hell a hM c (ha c)
  let J := S.powersetCard 3
  let Xn (N : J) := nodeVector 3 roots N.val
  have hN (N : J) : N.val.card = 3 := (mem_powersetCard.mp N.property).2
  let Row (N : J) := N.val.toLeft × Fin 2
  let row (N : J) : Row N ↪ Fin l × Fin 2 :=
    ⟨fun u => (u.1.val, u.2), fun _ _ h =>
      Prod.ext (Subtype.ext (congrArg (fun r : Fin l × Fin 2 => r.1) h))
        (congrArg (fun r : Fin l × Fin 2 => r.2) h)⟩
  let chosen (N : J) : Row N ↪ surviving a N.val := by
    let hCard : Fintype.card (Row N) ≤ Fintype.card (surviving a N.val) := by
      simp only [Row, Fintype.card_prod, Fintype.card_coe, Fintype.card_fin]
      rw [mul_comm]
      exact surviving_card a hM hweight N.val (hN N)
    exact (Fintype.equivFin _).toEmbedding.trans ((Fin.castLEEmb hCard).trans
      (Fintype.equivFin _).symm.toEmbedding)
  let pick (N : J) : Row N ↪ Fin 6 := (chosen N).trans (Function.Embedding.subtype _)
  obtain ⟨W, hW⟩ := exists_prescribed_minors (K := K) row pick
  let P (c : Fin 6) (u : Fin l × Fin 2) : Forms K 4 (a c.val) :=
    ⟨C (W u c) * D c, (hD c).C_mul _⟩
  refine ⟨fun i => ⟨ell (Sum.inl i), hell _⟩, P, ?_⟩
  intro target
  let column (N : J) (c : Fin 6) : Row N → K := fun u => W (row N u) c * eval (Xn N) (D c)
  have hfactor (N : J) (c : Fin 6) :
      eval (Xn N) (D c) ≠ 0 ↔ N.val ⊆ S \ omittedPlanes l M a c := by
    dsimp only [D]
    rw [map_prod, prod_ne_zero_iff]
    constructor
    · intro h i hi
      refine mem_sdiff.mpr ⟨mem_univ _, fun himem => h i himem ?_⟩
      exact (eval_evaluationForm_eq_zero_iff 3 roots hinj N.val (hN N) i).mpr hi
    · intro h i hi hzero
      have himem := (eval_evaluationForm_eq_zero_iff 3 roots hinj N.val (hN N) i).mp hzero
      exact (mem_sdiff.mp (h himem)).2 hi
  have hsupported (N : J) (c : Fin 6) :
      ¬N.val ⊆ S \ omittedPlanes l M a c → column N c = 0 := by
    intro h
    have hzero : eval (Xn N) (D c) = 0 := not_not.mp (fun he => h ((hfactor N c).mp he))
    funext u
    simp [column, hzero]
  have hspan (N : J) (w : Row N → K) :
      ∃ u : Fin 6 → K, (∑ c, u c • column N c) = w := by
    apply scaled_columns_surjective W (row N) (pick N) (fun c => eval (Xn N) (D c))
    · intro j
      apply (hfactor N (pick N j)).mpr
      exact (mem_filter.mp (chosen N j).property).2
    · exact hW N
  let desired (N : J) (u : Row N) := eval (Xn N) (target (row N u)).val
  obtain ⟨f, hf, hzero, hvalues⟩ := cofactor_interpolation ell S (fun N : J => N.val)
    Xn 3 (omittedPlanes l M a) column hell hN Subtype.val_injective
    (fun N i _ => eval_evaluationForm_eq_zero_iff 3 roots hinj N.val (hN N) i)
    hsupported hspan desired
  let g (c : Fin 6) : Multipliers K 4 (a c.val) q := ⟨f c, by
    have hcard : (S \ omittedPlanes l M a c).card = q + 3 - a c.val := by
      rw [card_sdiff_of_subset (subset_univ _), hS, omittedPlanes_card a hM c (ha c)]
    by_cases hc : a c.val ≤ q
    · rw [Multipliers, ite_eq_left hc]
      change (f c).IsHomogeneous (q - a c.val)
      simpa only [hcard, show q + 3 - a c.val - 3 = q - a c.val by omega] using hf c
    · rw [Multipliers, ite_eq_right hc, Submodule.mem_bot]
      exact hzero c (by rw [hcard]; omega)⟩
  let residue (u : Fin l × Fin 2) : Poly K 4 :=
    (target u).val - ∑ c, (P c u).val * (g c).val
  have hresidue (u : Fin l × Fin 2) : (residue u).IsHomogeneous q :=
    (target u).property.sub (IsHomogeneous.sum _ _ _ (fun c _ => (multiplyForm (P c u) (g c)).property))
  have hvanish (u : Fin l × Fin 2) (N : Finset I) (hNS : N ⊆ S)
      (hcard : N.card = 3) (hmark : Sum.inl u.1 ∈ N) :
      eval (nodeVector 3 roots N) (residue u) = 0 := by
    let NN : J := ⟨N, mem_powersetCard.mpr ⟨hNS, hcard⟩⟩
    let uu : Row NN := (⟨u.1, mem_toLeft.mpr hmark⟩, u.2)
    have hv := congrFun (hvalues NN) uu
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, column, desired] at hv
    change (∑ c, eval (Xn NN) (f c) * (W u c * eval (Xn NN) (D c))) =
      eval (Xn NN) (target u).val at hv
    change eval (Xn NN) ((target u).val - ∑ c, (C (W u c) * D c) * f c) = 0
    rw [map_sub, map_sum, ← hv]
    refine sub_eq_zero.mpr (sum_congr rfl ?_)
    intro c _
    simp only [map_mul, eval_C]
    ring
  have hex (u : Fin l × Fin 2) : ∃ y : Multipliers K 4 1 q,
      residue u = ell (Sum.inl u.1) * y.val :=
    marked_plane_division roots hinj S (mem_univ _) hS (hresidue u) (hvanish u)
  choose y hy using hex
  refine ⟨g, y, ?_⟩
  intro u
  exact eq_add_of_sub_eq (hy u)

def alternatingBlocks (L : Fin l → Forms K 4 1) (u v : Fin l × Fin 2) :
    Forms K 4 1 :=
  if u.1 = v.1 then
    if u.2 = v.2 then 0 else if u.2 = 0 then L u.1 else -L u.1
  else 0

theorem alternatingBlocks_skew (L : Fin l → Forms K 4 1) (u v : Fin l × Fin 2) :
    alternatingBlocks L u v = -(alternatingBlocks L v u) := by
  rcases u with ⟨i, a⟩
  rcases v with ⟨j, b⟩
  by_cases h : i = j
  · subst j
    fin_cases a <;> fin_cases b <;> simp [alternatingBlocks]
  · simp [alternatingBlocks, h, Ne.symm h]

/-- Matrix form of the even specialization in Lemma B.3. -/
theorem exists_spanning_even_alternating (K : Type*) [Field K] [CharZero K]
    (l M q : ℕ) (a : ℕ → ℕ) (hsize : l + M = q + 3) (hM : 0 < M)
    (ha : ∀ c : Fin 6, a c.val ≤ M) (hweight : prefixWeight a 6 ≤ 2 * M) :
    ∃ A : Matrix (Fin l × Fin 2) (Fin l × Fin 2) (Forms K 4 1),
      (∀ u v, A u v = -A v u) ∧
      ∃ P : (c : Fin 6) → (Fin l × Fin 2) → Forms K 4 (a c.val),
        ∀ target : (Fin l × Fin 2) → Forms K 4 q,
          ∃ g : (c : Fin 6) → Multipliers K 4 (a c.val) q,
            ∃ y : (Fin l × Fin 2) → Multipliers K 4 1 q,
              ∀ u, (target u).val =
                (∑ v, (A u v).val * (y v).val) + ∑ c, (P c u).val * (g c).val := by
  classical
  obtain ⟨L, P, h⟩ := exists_spanning_even_block K l M q a hsize hM ha hweight
  refine ⟨Matrix.of (alternatingBlocks L), alternatingBlocks_skew L, P, ?_⟩
  intro target
  obtain ⟨g, y, hy⟩ := h target
  let z (v : Fin l × Fin 2) : Multipliers K 4 1 q :=
    if v.2 = 0 then -y (v.1, 1) else y (v.1, 0)
  refine ⟨g, z, ?_⟩
  intro u
  rw [hy u]
  congr 1
  rcases u with ⟨i, b⟩
  rw [Fintype.sum_prod_type, sum_eq_single i]
  · fin_cases b <;> simp [alternatingBlocks, Fin.sum_univ_two, z]
  · intro j _ hj
    simp [alternatingBlocks, Ne.symm hj]
  · simp

/-- The literal even alternating matrix, indexed by its row count, with
the six additional weighted columns. -/
theorem exists_even_augmentation (K : Type*) [Field K] [CharZero K]
    (l M q : ℕ) (a : Fin 6 → ℕ) (hsize : l + M = q + 3) (hM : 0 < M)
    (ha : ∀ c, a c ≤ M) (hweight : (∑ c, a c) ≤ 2 * M) :
    ∃ (A : Matrix (Fin (2 * l)) (Fin (2 * l)) (Poly K 4))
      (P : Matrix (Fin (2 * l)) (Fin 6) (Poly K 4)),
      (∀ i j, A i j = -A j i) ∧ (∀ i j, (A i j).IsHomogeneous 1) ∧
      (∀ i c, (P i c).IsHomogeneous (a c)) ∧
      Function.Surjective (shiftedMatrixMap (Matrix.fromCols A P) (fun _ => 0)
        (Sum.elim (fun _ => 1) a) q) := by
  let a' (i : ℕ) := if h : i < 6 then a ⟨i, h⟩ else 0
  have ha' (c : Fin 6) : a' c.val = a c := dite_eq_left c.isLt
  have hsum : prefixWeight a' 6 = ∑ c, a c := by
    unfold prefixWeight
    rw [← Fin.sum_univ_eq_sum_range a']
    exact Finset.sum_congr rfl (fun c _ => ha' c)
  obtain ⟨B, hB, Q, h⟩ := exists_spanning_even_alternating K l M q a' hsize hM
    (fun c => (ha' c).trans_le (ha c)) (hsum.trans_le hweight)
  let e : Fin (2 * l) ≃ (Fin l × Fin 2) :=
    (finCongr (Nat.mul_comm 2 l)).trans finProdFinEquiv.symm
  let A : Matrix (Fin (2 * l)) (Fin (2 * l)) (Poly K 4) := fun i j => (B (e i) (e j)).val
  let P : Matrix (Fin (2 * l)) (Fin 6) (Poly K 4) := fun i c => (Q c (e i)).val
  have hA (i j) : A i j = -A j i := congrArg Subtype.val (hB (e i) (e j))
  have hAdeg (i j) : (A i j).IsHomogeneous 1 := (B (e i) (e j)).property
  have hPdeg (i c) : (P i c).IsHomogeneous (a c) :=
    ha' c ▸ (Q c (e i)).property
  refine ⟨A, P, hA, hAdeg, hPdeg, ?_⟩
  have hsh : MatrixHasShifts (Matrix.fromCols A P) (fun _ => 0) (Sum.elim (fun _ => 1) a) := by
    intro i j
    cases j with
    | inl j => simpa [Multipliers] using hAdeg i j
    | inr j => simpa [Multipliers] using hPdeg i j
  intro f
  let target (i : Fin l × Fin 2) : Forms K 4 q :=
    ⟨(f (e.symm i)).val, by simpa [Multipliers] using (f (e.symm i)).property⟩
  obtain ⟨g, y, hy⟩ := h target
  let g' (c : Fin 6) : Multipliers K 4 (a c) q :=
    ⟨(g c).val, by rw [← ha' c]; exact (g c).property⟩
  let z : ShiftedForms K 4 (Sum.elim (fun _ : Fin (2 * l) => 1) a) q :=
    fun j => Sum.rec (motive := fun j => Multipliers K 4 (Sum.elim (fun _ => 1) a j) q)
      (fun j => y (e j)) g' j
  refine ⟨z, ?_⟩
  funext i
  apply Subtype.ext
  rw [congrFun (shiftedMatrixMap_val hsh q z) i, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct,
    Fintype.sum_sum_type]
  have hx : (target (e i)).val = (f i).val := by
    change (f (e.symm (e i))).val = (f i).val
    rw [Equiv.symm_apply_apply]
  rw [← hx, hy (e i)]
  congr 1
  exact Fintype.sum_equiv e _ _ (fun j => rfl)

end FrobergFourMixed.EvenAugmentedBlock

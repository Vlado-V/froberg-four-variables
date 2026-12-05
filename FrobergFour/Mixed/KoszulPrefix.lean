module

public import FrobergFour.KoszulFour
public import FrobergFour.Mixed.Multiplication
import Mathlib.Tactic.IntervalCases

/-! Positive-degree scalar Koszul cones pass exactness at the first term to
their predecessors. The proof projects the cycle lifts to pieces of fixed
total degree, where a positive-degree scalar strictly lowers the necessary
induction index. -/

@[expose] public section

noncomputable section

namespace FrobergFour.Mixed

open FrobergFour.KoszulFour FrobergFourMixed Function MvPolynomial
open LinearMap RingTheory.Sequence
open scoped BigOperators Pointwise

variable {K : Type*} [Field K] {n : ℕ}

private structure GradedParts (K : Type*) [Field K] (n : ℕ) (A : Type*)
    [AddCommGroup A] [Module (Poly K n) A] where
  part : ℤ → A →+ A
  zero_negative : ∀ t < 0, ∀ a, part t a = 0
  reconstruct : ∀ a, ∃ N : ℕ, ∀ M ≥ N, ∑ t ∈ Finset.range M, part (t : ℤ) a = a
  mul_part : ∀ (t : ℤ) (a : A) {x : Poly K n} {d : ℕ}, x.IsHomogeneous d →
    part t (x • a) = x • part (t - (d : ℤ)) a

private def polyParts : GradedParts K n (Poly K n) where
  part t := if 0 ≤ t then (homogeneousComponent t.toNat).toAddMonoidHom else 0
  zero_negative t ht a := by simp [show ¬ 0 ≤ t by omega]
  reconstruct a := by
    refine ⟨a.totalDegree + 1, fun M hM => ?_⟩
    simp only [Int.natCast_nonneg, ite_eq_left, Int.toNat_natCast]
    change (∑ i ∈ Finset.range M, homogeneousComponent i a) = a
    calc
      _ = ∑ i ∈ Finset.range (a.totalDegree + 1), homogeneousComponent i a := by
        symm
        apply Finset.sum_subset (Finset.range_mono hM)
        intro i _ hi
        exact homogeneousComponent_eq_zero _ _ (by simpa [Finset.mem_range] using hi)
      _ = _ := sum_homogeneousComponent a
  mul_part t a x d hx := by
    by_cases ht : 0 ≤ t
    · have h := homogeneousComponent_mul_project (K := K) (n := n) (t := t.toNat) ⟨x, hx⟩ a
      change homogeneousComponent t.toNat (x * a) =
        x * (if d ≤ t.toNat then homogeneousComponent (t.toNat - d) a else 0) at h
      simp only [ht, ite_eq_left, smul_eq_mul]
      change homogeneousComponent t.toNat (x * a) =
        x * ((if 0 ≤ t - (d : ℤ) then
          (homogeneousComponent (t - (d : ℤ)).toNat).toAddMonoidHom else 0) a)
      rw [h]
      by_cases hd : d ≤ t.toNat
      · have htd : 0 ≤ t - (d : ℤ) := by omega
        have hnat : (t - (d : ℤ)).toNat = t.toNat - d := by omega
        rw [ite_eq_left hd, ite_eq_left htd, hnat]
        rfl
      · have htd : ¬ 0 ≤ t - (d : ℤ) := by omega
        rw [ite_eq_right hd, ite_eq_right htd]
        rfl
    · have htd : ¬ 0 ≤ t - (d : ℤ) := by omega
      simp only [ite_eq_right ht, ite_eq_right htd, AddMonoidHom.zero_apply, smul_zero]

variable {A B C : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
  [Module (Poly K n) A] [Module (Poly K n) B] [Module (Poly K n) C]

private def GradedParts.shift (P : GradedParts K n A) (d : ℕ) : GradedParts K n A where
  part t := P.part (t - (d : ℤ))
  zero_negative t ht a := P.zero_negative _ (by omega) a
  reconstruct a := by
    obtain ⟨N, hN⟩ := P.reconstruct a
    refine ⟨d + N, fun M hM => ?_⟩
    have hdM : d ≤ M := by omega
    obtain ⟨M', rfl⟩ := Nat.exists_eq_add_of_le hdM
    rw [Finset.sum_range_add]
    have hz : ∑ i ∈ Finset.range d, P.part ((i : ℤ) - d) a = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      exact P.zero_negative _ (by simpa [Finset.mem_range] using hi) a
    rw [hz, zero_add]
    simpa using hN M' (by omega)
  mul_part t a x e hx := by
    rw [P.mul_part _ _ hx, show t - (d : ℤ) - e = t - (e : ℤ) - d by omega]

private def GradedParts.prod (P : GradedParts K n A) (Q : GradedParts K n B) :
    GradedParts K n (A × B) where
  part t := (P.part t).prodMap (Q.part t)
  zero_negative t ht a := Prod.ext (P.zero_negative t ht a.1) (Q.zero_negative t ht a.2)
  reconstruct a := by
    obtain ⟨N, hN⟩ := P.reconstruct a.1
    obtain ⟨M, hM⟩ := Q.reconstruct a.2
    refine ⟨N ⊔ M, fun T hT => ?_⟩
    apply Prod.ext
    · change (AddMonoidHom.fst A B) (∑ t ∈ Finset.range T, _) = _
      rw [map_sum]
      exact hN T ((le_sup_left : N ≤ N ⊔ M).trans hT)
    · change (AddMonoidHom.snd A B) (∑ t ∈ Finset.range T, _) = _
      rw [map_sum]
      exact hM T ((le_sup_right : M ≤ N ⊔ M).trans hT)
  mul_part t a x e hx := Prod.ext (P.mul_part t a.1 hx) (Q.mul_part t a.2 hx)

private def GradedParts.preserves (P : GradedParts K n A) (Q : GradedParts K n B)
    (f : A →ₗ[Poly K n] B) : Prop :=
  ∀ t a, Q.part t (f a) = f (P.part t a)

private theorem preserves_scalar (P : GradedParts K n A)
    {x : Poly K n} {d : ℕ} (hx : x.IsHomogeneous d) :
    (P.shift d).preserves P (x • LinearMap.id : A →ₗ[Poly K n] A) :=
  fun t a => P.mul_part t a hx

private theorem preserves_coneBottom (P : GradedParts K n A) (Q : GradedParts K n B)
    (f : A →ₗ[Poly K n] B) (hf : P.preserves Q f) {x : Poly K n} {d : ℕ}
    (hx : x.IsHomogeneous d) :
    (P.prod (Q.shift d)).preserves Q (coneBottom f x) := by
  intro t a
  rw [coneBottom_apply, map_add, hf, Q.mul_part _ _ hx]
  rfl

private theorem preserves_coneStep (P : GradedParts K n A) (Q : GradedParts K n B)
    (S : GradedParts K n C) (f : A →ₗ[Poly K n] B) (g : B →ₗ[Poly K n] C)
    (hf : P.preserves Q f) (hg : Q.preserves S g) {x : Poly K n} {d : ℕ}
    (hx : x.IsHomogeneous d) :
    (P.prod (Q.shift d)).preserves (Q.prod (S.shift d)) (coneStep f g x) := by
  intro t a
  apply Prod.ext
  · exact preserves_coneBottom P Q f hf hx t a
  · change S.part (t - d) (-g a.2) = -g (Q.part (t - d) a.2)
    rw [map_neg, hg]

private theorem preserves_coneTop (P : GradedParts K n A) (Q : GradedParts K n B)
    (f : A →ₗ[Poly K n] B) (hf : P.preserves Q f) {x : Poly K n} {d : ℕ}
    (hx : x.IsHomogeneous d) :
    (P.shift d).preserves (P.prod (Q.shift d)) (coneTop f x) := by
  intro t a
  apply Prod.ext
  · exact P.mul_part t a hx
  · change Q.part (t - d) (-f a) = -f (P.part (t - d) a)
    rw [map_neg, hf]

/-- First homology exactness descends through a positive-degree scalar cone. -/
private theorem exact_of_cone
    (P : GradedParts K n A) (Q : GradedParts K n B)
    (f : A →ₗ[Poly K n] B) (g : B →ₗ[Poly K n] C)
    (hf : P.preserves Q f)
    (hgf : g.comp f = 0)
    {x : Poly K n} {d : ℕ} (hd : 0 < d) (hx : x.IsHomogeneous d)
    (h : Exact (coneStep f g x) (coneBottom g x)) : Exact f g := by
  have splitCycle (b : B) (hb : g b = 0) :
      ∃ a b', g b' = 0 ∧ f a + x • b' = b := by
    obtain ⟨⟨a, b'⟩, hlift⟩ := (h (b, 0)).mp (by simp [hb])
    exact ⟨a, b', by simpa using congrArg Prod.snd hlift,
      by simpa using congrArg Prod.fst hlift⟩
  have boundaries (t : ℕ) (b : B) (hb : g b = 0) :
      Q.part (t : ℤ) b ∈ LinearMap.range f := by
    induction t using Nat.strong_induction_on generalizing b with
    | h t ih =>
      obtain ⟨a, b', hb', hsum⟩ := splitCycle b hb
      rw [← hsum, map_add, hf, Q.mul_part _ _ hx]
      apply Submodule.add_mem _ (LinearMap.mem_range_self _ _)
      by_cases hdt : d ≤ t
      · rw [← Int.ofNat_sub hdt]
        exact Submodule.smul_mem _ x (ih (t - d) (by omega) b' hb')
      · rw [Q.zero_negative _ (by omega), smul_zero]
        exact Submodule.zero_mem _
  apply LinearMap.exact_of_comp_of_mem_range hgf
  intro b hb
  obtain ⟨N, hN⟩ := Q.reconstruct b
  rw [← hN N le_rfl]
  exact Submodule.sum_mem _ fun t _ => boundaries t b hb

private theorem regular_of_exact_coneStep_coneBottom {R : Type*} [CommRing R]
    {U V W : Type*} [AddCommGroup U] [AddCommGroup V] [AddCommGroup W]
    [Module R U] [Module R V] [Module R W]
    (f : U →ₗ[R] V) (g : V →ₗ[R] W) (x : R)
    (h : Exact (coneStep f g x) (coneBottom g x)) :
    IsSMulRegular (W ⧸ LinearMap.range g) x := by
  apply (isSMulRegular_quotient_iff_mem_of_smul_mem _ _).mpr
  intro c hc
  obtain ⟨b, hb⟩ := hc
  obtain ⟨⟨_, z⟩, hz⟩ := (h (-b, c)).mp (by simp [hb])
  refine ⟨-z, ?_⟩
  simpa only [coneStep_apply, map_neg] using congrArg Prod.snd hz

private theorem regular_of_exact_coneTop_coneBottom {R : Type*} [CommRing R]
    {U V : Type*} [AddCommGroup U] [AddCommGroup V] [Module R U] [Module R V]
    (f : U →ₗ[R] V) (x : R) (h : Exact (coneTop f x) (coneBottom f x)) :
    IsSMulRegular (V ⧸ LinearMap.range f) x := by
  apply (isSMulRegular_quotient_iff_mem_of_smul_mem _ _).mpr
  intro c hc
  obtain ⟨b, hb⟩ := hc
  obtain ⟨z, hz⟩ := (h (-b, c)).mp (by simp [hb])
  refine ⟨-z, ?_⟩
  simpa only [coneTop_apply, map_neg] using congrArg Prod.snd hz

private theorem weaklyRegular_three_of_firstExact {d₀ d₁ d₂ : ℕ}
    (f₀ : Forms K n d₀) (f₁ : Forms K n d₁) (f₂ : Forms K n d₂)
    (hd₁ : 0 < d₁) (hd₂ : 0 < d₂)
    (hthree : Exact (threeD2 f₀.val f₁.val f₂.val) (threeD1 f₀.val f₁.val f₂.val)) :
    IsWeaklyRegular (Poly K n) [f₀.val, f₁.val, f₂.val] := by
  let q₀ := f₀.val
  let q₁ := f₁.val
  let q₂ := f₂.val
  let P₀ := polyParts (K := K) (n := n)
  let P₁ := P₀.shift d₀
  let P₂ := P₁.prod (P₀.shift d₁)
  let P₃ := P₁.shift d₁
  have hs := preserves_scalar P₀ f₀.property
  have h22 : P₃.preserves P₂ (twoD2 q₀ q₁) :=
    preserves_coneTop P₁ P₀ _ hs f₁.property
  have htwo : Exact (twoD2 q₀ q₁) (twoD1 q₀ q₁) :=
    exact_of_cone P₃ P₂ _ _ h22 (two_complex q₀ q₁) hd₂ f₂.property hthree
  have hr2 := regular_of_exact_coneStep_coneBottom (twoD2 q₀ q₁)
    (twoD1 q₀ q₁) q₂ hthree
  have hr1 := regular_of_exact_coneTop_coneBottom (q₀ • (LinearMap.id : Poly K n →ₗ[Poly K n] _))
    q₁ htwo
  have hnz : q₀ ≠ 0 := by
    intro hzero
    obtain ⟨a, ha⟩ := (htwo (1, 0)).mp (by simp [twoD1, hzero])
    have hmul : q₁ * a = 1 := by
      simpa [twoD2, smul_eq_mul] using congrArg Prod.fst ha
    have hconst : MvPolynomial.constantCoeff q₁ = 0 := by
      rw [MvPolynomial.constantCoeff_eq]
      exact f₁.property.coeff_eq_zero (d := 0) (by simpa using hd₁.ne)
    have hcontra := congrArg MvPolynomial.constantCoeff hmul
    simp [hconst] at hcontra
  constructor
  intro j hj
  change j < 3 at hj
  interval_cases j
  · apply (isSMulRegular_quotient_iff_mem_of_smul_mem _ _).mpr
    intro a ha
    change q₀ * a ∈ Ideal.ofList [] • (⊤ : Submodule (Poly K n) (Poly K n)) at ha
    have haz : q₀ * a = 0 := by
      simpa only [Ideal.ofList_nil, Submodule.bot_smul, Submodule.mem_bot] using ha
    rw [(mul_eq_zero.mp haz).resolve_left hnz]
    exact Submodule.zero_mem _
  · rw [isSMulRegular_quotient_iff_mem_of_smul_mem] at hr1 ⊢
    rw [range_scalar_id] at hr1
    change ∀ a : Poly K n, q₁ • a ∈ Ideal.ofList [q₀] • (⊤ : Submodule (Poly K n) _) →
      a ∈ Ideal.ofList [q₀] • (⊤ : Submodule (Poly K n) _)
    simpa only [Ideal.ofList_cons_smul, Ideal.ofList_nil, Submodule.bot_smul, sup_bot_eq] using hr1
  · rw [range_twoD1] at hr2
    exact hr2

/-- First Koszul exactness implies weak regularity for a homogeneous triple of
positive-degree forms. -/
theorem weaklyRegular_of_homogeneous_firstExact_three (e : Fin 3 → ℕ)
    (q : (i : Fin 3) → Forms K n (e i)) (he : ∀ i, 0 < e i)
    (h : Exact (threeD2 (q 0).val (q 1).val (q 2).val)
      (threeD1 (q 0).val (q 1).val (q 2).val)) :
    IsWeaklyRegular (Poly K n) (List.ofFn fun i => (q i).val) := by
  simpa [List.ofFn_succ] using weaklyRegular_three_of_firstExact (q 0) (q 1) (q 2)
    (he 1) (he 2) h

/-- First Koszul exactness of four homogeneous generators of positive degrees
forces regularity at every prefix. -/
theorem weaklyRegular_of_homogeneous_firstExact (e : Fin 4 → ℕ)
    (q : (i : Fin 4) → Forms K n (e i)) (he : ∀ i, 0 < e i)
    (h : Exact (d2 (fun i => (q i).val)) (d1 (fun i => (q i).val))) :
    IsWeaklyRegular (Poly K n) [(q 0).val, (q 1).val, (q 2).val, (q 3).val] := by
  let q₀ := (q 0).val
  let q₁ := (q 1).val
  let q₂ := (q 2).val
  let q₃ := (q 3).val
  let P₀ := polyParts (K := K) (n := n)
  let P₁ := P₀.shift (e 0)
  let P₂ := P₁.prod (P₀.shift (e 1))
  let P₃ := P₁.shift (e 1)
  let P₄ := P₂.prod (P₀.shift (e 2))
  let P₅ := P₃.prod (P₂.shift (e 2))
  have hs := preserves_scalar P₀ (q 0).property
  have h21 : P₂.preserves P₀ (twoD1 q₀ q₁) :=
    preserves_coneBottom P₁ P₀ _ hs (q 1).property
  have h22 : P₃.preserves P₂ (twoD2 q₀ q₁) :=
    preserves_coneTop P₁ P₀ _ hs (q 1).property
  have h32 : P₅.preserves P₄ (threeD2 q₀ q₁ q₂) :=
    preserves_coneStep P₃ P₂ P₀ _ _ h22 h21 (q 2).property
  have hthree : Exact (threeD2 q₀ q₁ q₂) (threeD1 q₀ q₁ q₂) :=
    exact_of_cone P₅ P₄ _ _ h32 (three_complex_bottom q₀ q₁ q₂)
      (he 3) (q 3).property h
  have hr3 := regular_of_exact_coneStep_coneBottom (threeD2 q₀ q₁ q₂)
    (threeD1 q₀ q₁ q₂) q₃ h
  rw [range_threeD1] at hr3
  exact (isWeaklyRegular_append_iff (Poly K n) [q₀,q₁,q₂] [q₃]).mpr
    ⟨weaklyRegular_three_of_firstExact (q 0) (q 1) (q 2) (he 1) (he 2) hthree,
      (isWeaklyRegular_singleton_iff _ _).mpr hr3⟩

private theorem take_ofFn_ideal_eq_span {R : Type*} [CommRing R] {r : ℕ}
    (q : Fin r → R) (i : Fin r) :
    Ideal.ofList ((List.ofFn q).take i.val) =
      Ideal.span {p | ∃ j : Fin r, j.val < i.val ∧ p = q j} := by
  unfold Ideal.ofList
  congr 1
  ext p
  change p ∈ (List.ofFn q).take i.val ↔ _
  rw [List.mem_take_iff_getElem]
  simp only [List.length_ofFn, min_eq_left i.isLt.le]
  constructor
  · rintro ⟨j, hj, hp⟩
    refine ⟨⟨j, hj.trans i.isLt⟩, hj, ?_⟩
    simpa only [List.getElem_ofFn] using hp.symm
  · rintro ⟨j, hj, rfl⟩
    exact ⟨j, hj, by rw [List.getElem_ofFn]⟩

/-- Weak regularity gives the ideal-colon test against each preceding prefix. -/
theorem prefix_colon_of_weaklyRegular {R : Type*} [CommRing R] {r : ℕ} (q : Fin r → R)
    (h : IsWeaklyRegular R (List.ofFn q)) (i : Fin r) (p : R)
    (hp : q i * p ∈ Ideal.span {x | ∃ j : Fin r, j.val < i.val ∧ x = q j}) :
    p ∈ Ideal.span {x | ∃ j : Fin r, j.val < i.val ∧ x = q j} := by
  have hreg := h.regular_mod_prev i.val (by simp)
  rw [isSMulRegular_quotient_iff_mem_of_smul_mem] at hreg
  simp only [List.getElem_ofFn, take_ofFn_ideal_eq_span, smul_eq_mul] at hreg
  change ∀ x : R, q i * x ∈ Ideal.span _ * ⊤ → x ∈ Ideal.span _ * ⊤ at hreg
  simp only [Ideal.mul_top] at hreg
  exact hreg p hp

/-- A positive homogeneous four-tuple with exact first Koszul homology has the
ideal-colon property at every prefix, in particular each shorter list. -/
theorem prefix_colon_of_homogeneous_firstExact (e : Fin 4 → ℕ)
    (q : (i : Fin 4) → Forms K n (e i)) (he : ∀ i, 0 < e i)
    (h : Exact (d2 (fun i => (q i).val)) (d1 (fun i => (q i).val)))
    (i : Fin 4) (p : Poly K n)
    (hp : (q i).val * p ∈ Ideal.span {x | ∃ j : Fin 4, j.val < i.val ∧ x = (q j).val}) :
    p ∈ Ideal.span {x | ∃ j : Fin 4, j.val < i.val ∧ x = (q j).val} := by
  apply prefix_colon_of_weaklyRegular (fun j => (q j).val) _ i p hp
  have hlist : List.ofFn (fun i => (q i).val) =
      [(q 0).val, (q 1).val, (q 2).val, (q 3).val] := by
    simp [List.ofFn_succ]
  rw [hlist]
  exact weaklyRegular_of_homogeneous_firstExact e q he h

/-- A three-generator ideal containing a weakly regular triple has exact
positive Koszul homology. Adding a zero fourth generator splits its
Koszul complex into two copies of the triple complex in adjacent degrees. -/
theorem koszul_three_acyclic_of_regularTriple_in_ideal {R : Type*} [CommRing R]
    (q : Fin 3 → R) {u v w : R}
    (hreg : IsWeaklyRegular R [u, v, w])
    (hu : u ∈ Ideal.span (Set.range q))
    (hv : v ∈ Ideal.span (Set.range q))
    (hw : w ∈ Ideal.span (Set.range q)) :
    Injective (threeD3 (q 0) (q 1) (q 2)) ∧
      Exact (threeD3 (q 0) (q 1) (q 2)) (threeD2 (q 0) (q 1) (q 2)) ∧
      Exact (threeD2 (q 0) (q 1) (q 2)) (threeD1 (q 0) (q 1) (q 2)) := by
  open FrobergFour.Resolution in
  let p : Fin 4 → R := Fin.snoc q 0
  have h0 : p 0 = q 0 := rfl
  have h1 : p 1 = q 1 := rfl
  have h2 : p 2 = q 2 := rfl
  have h3 : p 3 = 0 := rfl
  have hincl : Ideal.span (Set.range q) ≤ Ideal.span (Set.range p) := by
    apply Ideal.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact Ideal.subset_span ⟨i.castSucc, Fin.snoc_castSucc _ _ _⟩
  obtain ⟨_, h43, h32, h21⟩ := ideal_annihilates_positive_homology p
  refine acyclic_of_regularTriple (three_complex_top _ _ _) (three_complex_bottom _ _ _)
    hreg hu hv hw ?_ ?_ ?_
  · intro r hr
    apply Module.mem_annihilator.mpr
    intro a
    apply Subtype.ext
    change r • a.val = 0
    have hz : d3 p (a.val, 0) = 0 := by
      simp [d3, h0, h1, h2, h3]
    obtain ⟨b, hb⟩ := (mem_homologyAnnihilator.mp (h43 (hincl hr))) _ hz
    simpa [d4, h3] using (congrArg Prod.fst hb).symm
  · intro r hr
    apply mem_homologyAnnihilator.mpr
    intro a ha
    have hz : d2 p (a, 0) = 0 := by simp [d2, h0, h1, h2, h3, ha]
    obtain ⟨b, hb⟩ := (mem_homologyAnnihilator.mp (h32 (hincl hr))) _ hz
    exact ⟨b.1, by simpa [d3, h0, h1, h2, h3] using congrArg Prod.fst hb⟩
  · intro r hr
    apply mem_homologyAnnihilator.mpr
    intro a ha
    have hz : d1 p (a, 0) = 0 := by simp [d1, h0, h1, h2, h3, ha]
    obtain ⟨b, hb⟩ := (mem_homologyAnnihilator.mp (h21 (hincl hr))) _ hz
    exact ⟨b.1, by simpa [d2, h0, h1, h2, h3] using congrArg Prod.fst hb⟩

/-- A finite-degree vanishing test proves weak regularity of a ternary
homogeneous triple and gives the colon test at each of its prefixes. -/
theorem weaklyRegular_of_three_hilbertFunction_eq_zero {e : Fin 3 → ℕ}
    (q : (i : Fin 3) → Forms K 3 (e i)) (he : ∀ i, 0 < e i) (t : ℕ)
    (hz : hilbertFunction K 3 (degreeIdeal K 3 e q) t = 0) :
    IsWeaklyRegular (Poly K 3) (List.ofFn fun i => (q i).val) := by
  have hmem (i : Fin 3) : (X i : Poly K 3) ^ t ∈ Ideal.span (Set.range fun j => (q j).val) := by
    exact (hilbertFunction_eq_zero_iff _ _).mp hz ⟨X i ^ t, isHomogeneous_X_pow i t⟩
  have hreg := FrobergFour.RegularWitness.threeCoordinatePowers_isWeaklyRegular (K := K) t t t
  have hex := koszul_three_acyclic_of_regularTriple_in_ideal (fun i => (q i).val)
    hreg (hmem 0) (hmem 1) (hmem 2)
  exact weaklyRegular_of_homogeneous_firstExact_three e q he hex.2.2

end FrobergFour.Mixed

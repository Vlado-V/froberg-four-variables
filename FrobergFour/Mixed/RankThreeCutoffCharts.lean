module

public import FrobergFour.Mixed.RankThreeGeometryFibre
public import FrobergFour.Mixed.RankThreeSection
public import FrobergFour.Mixed.RankThreeGeometryRank
public import FrobergFour.Mixed.RankThreeGlobalSurjectivity
public import FrobergFour.Mixed.PfaffianSplitGeometry

/-! Relating the homogeneous kernel-section presentation to its affine chart
and to the coordinate hyperplane used to prove regularity. -/

@[expose] public section

noncomputable section

open Matrix MvPolynomial
open scoped BigOperators

namespace FrobergFour.Mixed.RankThree

open FrobergFourMixed
open FrobergFour.Pfaffian FrobergFour.PfaffianHomotopy FrobergFour.PfaffianResolution
open RankThreeGeometry

universe u

variable {K F E : Type*} [Field K] [Field F] [Field E] [Algebra K F]
variable {r ι : Type*} [Fintype ι]

omit [Algebra K F] in
private theorem coordinateSection_map_field {n : ℕ} (φ : K →+* F)
    (p : Poly K (n+1)) :
    coordinateSection n (MvPolynomial.map φ p) = MvPolynomial.map φ (coordinateSection n p) := by
  have h : (coordinateSection (K := F) n).toRingHom.comp (MvPolynomial.map φ) =
      (MvPolynomial.map φ).comp (coordinateSection (K := K) n).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.map_C]
      rw [show coordinateSection (K := F) n (C (φ c)) = C (φ c) from (coordinateSection n).commutes _,
        show coordinateSection (K := K) n (C c) = C c from (coordinateSection n).commutes _,
        MvPolynomial.map_C]
    · intro i
      induction i using Fin.cases with
      | zero => simp
      | succ i => simp
  exact DFunLike.congr_fun h p

/-- Restriction to the hyperplane is computed entrywise on a section linear
in its generic coefficients. -/
theorem sectionComponent_coordinateSection {n : ℕ} (M : Matrix r ι (Poly K (n+1)))
    (a : ι → F) (i : r) :
    coordinateSection n (sectionComponent M a i) =
      sectionComponent (M.map (coordinateSection n).toRingHom) a i := by
  simp only [sectionComponent, map_sum, map_mul, coordinateSection_map_field, map_apply]
  apply Finset.sum_congr rfl
  intro j _
  have hc : coordinateSection (K := F) n (C (a j)) = C (a j) :=
    (coordinateSection n).commutes (a j)
  rw [hc]
  rfl

/-- Setting the chart coordinate to one also commutes with the linear
combination defining a section component. -/
theorem sectionComponent_coordinateAtOne {n : ℕ} (M : Matrix r ι (Poly K (n+1)))
    (a : ι → F) (i : r) :
    coordinateAtOne n (sectionComponent M a i) =
      sectionComponent (M.map (coordinateAtOne n).toRingHom) a i := by
  simp only [sectionComponent, map_sum, map_mul, coordinateAtOne_map, map_apply]
  apply Finset.sum_congr rfl
  intro j _
  have hc : coordinateAtOne (K := F) n (C (a j)) = C (a j) :=
    (coordinateAtOne n).commutes (a j)
  rw [hc]
  rfl

theorem sectionIdeal_map_coordinateAtOne {n : ℕ} (M : Matrix r ι (Poly K (n+1)))
    (a : ι → F) :
    (sectionIdeal M a).map (coordinateAtOne n).toRingHom =
      sectionIdeal (M.map (coordinateAtOne n).toRingHom) a := by
  rw [sectionIdeal, Ideal.map_span, ← Set.range_comp, sectionIdeal]
  simp only [Function.comp_def, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    sectionComponent_coordinateAtOne]

variable [Algebra F E] [Algebra K E] [IsScalarTower K F E]

/-- Evaluation of a polynomial section is multiplication by its evaluated
coefficient matrix. -/
theorem sectionComponent_eval {n : ℕ} (M : Matrix r ι (Poly K n))
    (a : ι → F) (z : Fin n → E) (i : r) :
    aeval z (sectionComponent M a i) =
      ((M.map (aeval z : Poly K n →ₐ[K] E).toRingHom) *ᵥ
        (fun j => algebraMap F E (a j))) i := by
  simp only [sectionComponent, Matrix.mulVec, dotProduct, map_sum, map_mul,
    aeval_C, map_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  apply Finset.sum_congr rfl
  intro j _
  rw [show (aeval z : Poly F n →ₐ[F] E) (MvPolynomial.map (algebraMap K F) (M i j)) =
      (aeval z : Poly K n →ₐ[K] E) (M i j) by
    rw [aeval_def, aeval_def, eval₂_map, ← IsScalarTower.algebraMap_eq K F E]]

/-- A normalized point on the hyperplane has a coordinate equal to one.
Three independent linear conditions in the generic section parameters
therefore prevent all section coordinates from vanishing there. -/
theorem no_normalized_section_zero [Fintype r] (M : Matrix r ι (Poly K 3))
    (a : ι → F) (ha : AlgebraicIndependent K a)
    (z : Fin 3 → E) (p : Fin 3) (hp : z p = 1)
    (hr : 3 ≤ (M.map (aeval z : Poly K 3 →ₐ[K] E).toRingHom).rank) :
    ¬ ∀ i, aeval z (sectionComponent M a i) = 0 := by
  intro hz
  have hzero : (M.map (aeval z : Poly K 3 →ₐ[K] E).toRingHom) *ᵥ
      (algebraMap F E ∘ a) = 0 := by
    funext i
    exact (sectionComponent_eval M a z i).symm.trans (hz i)
  have ha' : AlgebraicIndependent K (algebraMap F E ∘ a) :=
    ha.map' (f := IsScalarTower.toAlgHom K F E) (algebraMap F E).injective
  have hAI := sectionPoint_algebraicIndependent M (algebraMap F E ∘ a) ha' z hzero hr
  have heq : (X p : Poly K 3) = 1 := hAI (by rw [aeval_X, hp, map_one])
  have hne : (X p : Poly K 3) ≠ 1 := by
    intro h
    have hc := congrArg (fun Q : Poly K 3 => MvPolynomial.eval (fun _ => 0) Q) h
    simp at hc
  exact hne heq

/-- Once the affine rectangular map splits, the homogeneous Pfaffian ideal
dehomogenizes to the ideal of the section, with no extra row equations. -/
theorem dehomogenized_pfaffianIdeal_eq_sectionIdeal
    [CharZero F] {b : ℕ}
    (B : Matrix (Fin (b+3)) (Fin (b+3)) (Poly F 4))
    (A : Matrix (Fin b) (Fin (b+3)) (Poly F 4))
    (hB : ∀ i j, B i j = -B j i)
    (M : Matrix (Fin (b+3)) ι (Poly K 4)) (a : ι → F)
    (hM : ∀ i, sectionCoordinates B A i = sectionComponent M a i)
    (L : Matrix (Fin b) (Fin (b+3)) (Poly F 3))
    (hL : L * (A.map (coordinateAtOne 3).toRingHom).transpose = 1) :
    (maximalPfaffianIdeal (Poly F 4) (b+1) (sectionMatrix B A)).map
        (coordinateAtOne 3).toRingHom =
      sectionIdeal (M.map (coordinateAtOne 3).toRingHom) a := by
  let g := (coordinateAtOne (K := F) 3).toRingHom
  rw [pfaffianIdeal_map g _ _ (sectionMatrix_skew B A hB), map_sectionMatrix,
    maximalPfaffianIdeal_eq_sectionIdeal_of_leftInverse _ _ (fun i j => by
      simp only [Matrix.map_apply, hB i j, map_neg]) L hL]
  change Ideal.span (Set.range (sectionCoordinates (B.map g) (A.map g))) =
    Ideal.span (Set.range (sectionComponent (M.map (coordinateAtOne 3).toRingHom) a))
  apply congrArg Ideal.span
  apply congrArg Set.range
  funext i
  rw [← map_sectionCoordinates g B A hB, hM]
  exact sectionComponent_coordinateAtOne M a i

/-- The absence of zeros for the linear coefficient sections implies the
absence of zeros for the whole skew presentation on the hyperplane. -/
theorem no_normalized_pfaffian_zero
    [CharZero F] [CharZero E] {b : ℕ}
    (B : Matrix (Fin (b+3)) (Fin (b+3)) (Poly F 4))
    (A : Matrix (Fin b) (Fin (b+3)) (Poly F 4))
    (hB : ∀ i j, B i j = -B j i)
    (M : Matrix (Fin (b+3)) ι (Poly K 4)) (a : ι → F)
    (ha : AlgebraicIndependent K a)
    (hM : ∀ i, sectionCoordinates B A i = sectionComponent M a i)
    (z : Fin 3 → E) (p : Fin 3) (hp : z p = 1)
    (hr : let T := M.map (coordinateSection 3).toRingHom
      3 ≤ (T.map (aeval z : Poly K 3 →ₐ[K] E).toRingHom).rank) :
    ¬ ∀ i, signedMaximalPfaffians E (b+1)
      (((sectionMatrix B A).map (coordinateSection 3).toRingHom).map
        (aeval z : Poly F 3 →ₐ[F] E).toRingHom) i = 0 := by
  intro hz
  apply no_normalized_section_zero (M.map (coordinateSection 3).toRingHom) a ha z p hp hr
  intro i
  let T := sectionMatrix B A
  let g := (coordinateSection (K := F) 3).toRingHom
  let ev := (aeval z : Poly F 3 →ₐ[F] E).toRingHom
  have hS : ∀ j k, T j k = -T k j := sectionMatrix_skew B A hB
  have hS' : ∀ j k, T.map g j k = -(T.map g k j) := by
    intro j k
    simp only [Matrix.map_apply, hS j k, map_neg]
  have he : aeval z (coordinateSection 3 (sectionCoordinates B A i)) =
      signedMaximalPfaffians E (b+1) ((T.map g).map ev) ((sectionIndex b).symm (Sum.inl i)) := by
    change ev (g (signedMaximalPfaffians (Poly F 4) (b+1) T
      ((sectionIndex b).symm (Sum.inl i)))) = _
    rw [map_signedMaximalPfaffians (Poly F 4) g (b+1) T hS]
    change ev (signedMaximalPfaffians (Poly F 3) (b+1) (T.map g)
      ((sectionIndex b).symm (Sum.inl i))) = _
    rw [map_signedMaximalPfaffians (Poly F 3) ev (b+1) (T.map g) hS']
    rfl
  rw [← sectionComponent_coordinateSection M a i, ← hM i, he]
  exact hz _

/-- The affine section field and the empty hyperplane section of the
homogeneous presentation, derived from the two coefficient matrix
conditions. -/
theorem kernelSection_chart_geometry
    {L : Type u} [Field L] [CharZero L] [Algebra K L] {b : ℕ}
    (B : Matrix (Fin (b+3)) (Fin (b+3)) (Poly L 4))
    (A : Matrix (Fin b) (Fin (b+3)) (Poly L 4))
    (hB : ∀ i j, B i j = -B j i)
    (M : Matrix (Fin (b+3)) ι (Poly K 4)) (a : ι → L)
    (ha : AlgebraicIndependent K a)
    (hM : ∀ i, sectionCoordinates B A i = sectionComponent M a i)
    (d : OddIndex (b+1) → ℕ) (hd : ∀ i, 0 < d i)
    (hdegree : ∀ i, (signedMaximalPfaffians (Poly L 4) (b+1) (sectionMatrix B A) i).IsHomogeneous
      (d i))
    {rsh : Fin b → ℕ} {csh : Fin (b+3) → ℕ} {q : ℕ}
    (hA : MatrixHasShifts A rsh csh)
    (honto : Function.Surjective (shiftedMatrixMap A rsh csh q))
    (hrow : ∀ i, rsh i ≤ q)
    (hRank : ∀ (P : Type u) [Field P] [Algebra L P] [CharZero P]
      (p : Fin 3) (z : Fin 3 → P), z p = 1 →
      let _ : Algebra K P := ((algebraMap L P).comp (algebraMap K L)).toAlgebra
      let T := M.map (coordinateSection 3).toRingHom
      3 ≤ (T.map (aeval z : Poly K 3 →ₐ[K] P).toRingHom).rank)
    (hDomain : let J := sectionIdeal (M.map (coordinateAtOne 3).toRingHom) a
      J ≠ ⊤ → IsDomain (Poly L 3 ⧸ J)) :
    (∃ t : ℕ, 0 < t ∧ hilbertFunction L 3
      (maximalPfaffianIdeal (Poly L 3) (b+1) ((sectionMatrix B A).map (coordinateSection 3))) t = 0) ∧
    IsField (Poly L 3 ⧸ (maximalPfaffianIdeal (Poly L 4) (b+1) (sectionMatrix B A)).map
      (coordinateAtOne 3).toRingHom) := by
  classical
  refine pfaffianChart_geometry_of_no_projective_zero (sectionMatrix B A)
    (sectionMatrix_skew B A hB) d hd hdegree ?_ ?_
  · intro P _ _ _ p z hz
    let _ : Algebra K P := ((algebraMap L P).comp (algebraMap K L)).toAlgebra
    let _ : IsScalarTower K L P := IsScalarTower.of_algebraMap_eq' rfl
    exact no_normalized_pfaffian_zero B A hB M a ha hM z p hz (hRank P p z hz)
  · intro X hfin hnt
    let g := (coordinateAtOne (K := L) 3).toRingHom
    let l : Forms L 4 1 := ⟨MvPolynomial.X 0, isHomogeneous_X L 0⟩
    have hl : g l.val = 1 := coordinateAtOne_X_zero 3
    obtain ⟨R, hR⟩ := FrobergFourMixed.RankThree.presentation_chart_split hA honto hrow l g hl
    have hleft : R.transpose * (A.map g).transpose = 1 := by
      rw [← Matrix.transpose_mul, hR, Matrix.transpose_one]
    have hJ := dehomogenized_pfaffianIdeal_eq_sectionIdeal B A hB M a hM _ hleft
    let J := sectionIdeal (M.map (coordinateAtOne 3).toRingHom) a
    let e : X ≃ₐ[L] (Poly L 3 ⧸ J) := Ideal.quotientEquivAlgOfEq L hJ
    let _ : Module.Finite L X := hfin
    let _ : Nontrivial X := hnt
    have hne : J ≠ ⊤ := Ideal.Quotient.nontrivial_iff.mp e.injective.nontrivial
    let _ : IsDomain (Poly L 3 ⧸ J) := hDomain hne
    let _ : IsDomain X := e.toRingEquiv.toMulEquiv.isDomain _
    let _ : IsArtinianRing X := IsArtinianRing.of_finite L X
    exact IsArtinianRing.isField_of_isDomain _

section Generic

universe v

variable {G T : Type*} [Field G] [Field T] [Algebra G T]

/-- A section evaluated after coordinate restriction agrees with evaluation
at the point with the omitted coordinate restored as zero. -/
theorem aeval_coordinateSection (z : Fin 3 → T) :
    (aeval z : Poly G 3 →ₐ[G] T).comp (coordinateSection 3) =
      aeval (Fin.cases 0 z) := by
  apply MvPolynomial.algHom_ext
  intro i
  induction i using Fin.cases with
  | zero => simp
  | succ i => simp

/-- Dehomogenization agrees with evaluation at the point with the
distinguished coordinate restored as one. -/
theorem aeval_coordinateAtOne (z : Fin 3 → T) :
    (aeval z : Poly G 3 →ₐ[G] T).comp (coordinateAtOne 3) =
      aeval (Fin.cases 1 z) := by
  apply MvPolynomial.algHom_ext
  intro i
  induction i using Fin.cases with
  | zero => simp
  | succ i => simp

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 500000 in
/-- The actual generic coefficient field supplies the domain condition for
the affine zero scheme. Rank at normalized four-variable points handles
both the affine chart and the hyperplane restriction. -/
theorem generic_kernelSection_chart_geometry
    {G : Type u} [Field G] [CharZero G] {σ : Type v} [Fintype σ] {b : ℕ}
    (M : Matrix (Fin (b+3)) σ (Poly G 4))
    (hRank : ∀ (P : Type (max u v)) [Field P] [Algebra G P] (p : Fin 4) (z : Fin 4 → P),
      z p = 1 → 3 ≤ (M.map (aeval z : Poly G 4 →ₐ[G] P).toRingHom).rank) :
    let L := FractionRing (MvPolynomial σ G)
    let a := algebraMap (MvPolynomial σ G) L ∘ X
    ∀ (B : Matrix (Fin (b+3)) (Fin (b+3)) (Poly L 4))
      (A : Matrix (Fin b) (Fin (b+3)) (Poly L 4))
      (_hB : ∀ i j, B i j = -B j i)
      (_hM : ∀ i, sectionCoordinates B A i = sectionComponent M a i)
      (d : OddIndex (b+1) → ℕ) (_hd : ∀ i, 0 < d i)
      (_hdegree : ∀ i,
        (signedMaximalPfaffians (Poly L 4) (b+1) (sectionMatrix B A) i).IsHomogeneous (d i))
      {rsh : Fin b → ℕ} {csh : Fin (b+3) → ℕ} {q : ℕ}
      (_hA : MatrixHasShifts A rsh csh)
      (_honto : Function.Surjective (shiftedMatrixMap A rsh csh q))
      (_hrow : ∀ i, rsh i ≤ q),
      (∃ t : ℕ, 0 < t ∧ hilbertFunction L 3
        (maximalPfaffianIdeal (Poly L 3) (b+1) ((sectionMatrix B A).map (coordinateSection 3))) t = 0) ∧
      IsField (Poly L 3 ⧸ (maximalPfaffianIdeal (Poly L 4) (b+1) (sectionMatrix B A)).map
        (coordinateAtOne 3).toRingHom) := by
  intro L a B A hB hM d hd hdegree rsh csh q hA honto hrow
  have ha : AlgebraicIndependent G a :=
    (MvPolynomial.algebraicIndependent_X σ G).map'
      (f := IsScalarTower.toAlgHom G (MvPolynomial σ G) L)
      (IsFractionRing.injective (MvPolynomial σ G) L)
  refine kernelSection_chart_geometry B A hB M a ha hM d hd hdegree hA honto hrow ?_ ?_
  · intro P _ _ _ p z hz
    let algebraGP : Algebra G P := ((algebraMap L P).comp (algebraMap G L)).toAlgebra
    let _ : Algebra G P := algebraGP
    change 3 ≤ ((M.map (coordinateSection 3).toRingHom).map
      (aeval z : Poly G 3 →ₐ[G] P).toRingHom).rank
    have he : ((aeval z : Poly G 3 →ₐ[G] P).comp (coordinateSection 3)).toRingHom =
      (aeval (Fin.cases 0 z) : Poly G 4 →ₐ[G] P).toRingHom :=
      congrArg AlgHom.toRingHom (aeval_coordinateSection z)
    rw [Matrix.map_map]
    change 3 ≤ (M.map ((aeval z : Poly G 3 →ₐ[G] P).comp (coordinateSection 3)).toRingHom).rank
    rw [he]
    have hp : Fin.cases (motive := fun _ => P) 0 z p.succ = (1 : P) := by
      simpa only [Fin.cases_succ] using hz
    have hr' := @hRank P _ algebraGP p.succ (Fin.cases (motive := fun _ => P) 0 z) hp
    exact hr'
  · intro J hJ
    refine genericSectionFibre_isDomain (M.map (coordinateAtOne 3).toRingHom) ?_ hJ
    intro P _ _ z
    have he : ((aeval z : Poly G 3 →ₐ[G] P).comp (coordinateAtOne 3)).toRingHom =
      (aeval (Fin.cases 1 z) : Poly G 4 →ₐ[G] P).toRingHom :=
      congrArg AlgHom.toRingHom (aeval_coordinateAtOne z)
    rw [Matrix.map_map]
    change 3 ≤ (M.map ((aeval z : Poly G 3 →ₐ[G] P).comp (coordinateAtOne 3)).toRingHom).rank
    rw [he]
    have hp : Fin.cases (motive := fun _ => P) 1 z 0 = (1 : P) := rfl
    have hr' := hRank P 0 (Fin.cases (motive := fun _ => P) 1 z) hp
    exact hr'

end Generic

end FrobergFour.Mixed.RankThree

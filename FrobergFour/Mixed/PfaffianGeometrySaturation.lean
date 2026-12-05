module

public import FrobergFour.ResolutionPfaffianSquare
public import FrobergFour.ResolutionSquareIdeal

/-! Regular hyperplane reduction of the actual Pfaffian ideal and its
square. Exactness after reduction lifts a relation and removes the
hyperplane factor by cancellation. -/

@[expose] public section

noncomputable section

open scoped BigOperators Matrix

namespace FrobergFourMixed

open FrobergFour.Pfaffian FrobergFour.PfaffianHomotopy
open FrobergFour.PfaffianResolution FrobergFour.Resolution
open Function Matrix RingTheory.Sequence

variable {R S : Type*} [CommRing R] [CommRing S]
  [Algebra ℚ R] [Algebra ℚ S] [IsDomain R]

omit [Algebra ℚ R] [Algebra ℚ S] [IsDomain R] in
private theorem skew_of_map (φ : R →+* S) {ι : Type*}
    (M : Matrix ι ι R) (hM : ∀ i j, M i j = -M j i) :
    ∀ i j, M.map φ i j = -M.map φ j i :=
  fun i j => (congrArg φ (hM i j)).trans (map_neg φ _)

/-- A hyperplane nonzerodivisor for the Pfaffian quotient, proved by the
actual Pfaffian exactness of its image ring. -/
theorem maximalPfaffian_mem_of_hyperplane_mul
    (φ : R →+* S) (hφ : Surjective φ) {H q : R}
    (hH : H ≠ 0) (hKer : RingHom.ker φ = Ideal.span {H})
    (d : ℕ) (M : Matrix (Fin (2*d+1)) (Fin (2*d+1)) R)
    (hM : ∀ i j, M i j = -M j i)
    {a b c : S} (hreg : IsWeaklyRegular S [a,b,c])
    (ha : a ∈ maximalPfaffianIdeal S d (M.map φ))
    (hb : b ∈ maximalPfaffianIdeal S d (M.map φ))
    (hc : c ∈ maximalPfaffianIdeal S d (M.map φ))
    (hq : H * q ∈ maximalPfaffianIdeal R d M) :
    q ∈ maximalPfaffianIdeal R d M := by
  classical
  let p := signedMaximalPfaffians R d M
  let pbar := signedMaximalPfaffians S d (M.map φ)
  have hp (i : Fin (2*d+1)) : φ (p i) = pbar i :=
    map_signedMaximalPfaffians R φ d M hM i
  have hHφ : φ H = 0 := by
    apply RingHom.mem_ker.mp
    rw [hKer]
    exact Ideal.subset_span (Set.mem_singleton H)
  obtain ⟨x, hx⟩ := Ideal.mem_span_range_iff_exists_fun.mp hq
  have hzero : rowMap S pbar (φ ∘ x) = 0 := by
    have hh := congrArg φ hx
    change φ (∑ i, x i * p i) = φ (H * q) at hh
    simp only [map_sum, map_mul, hp, hHφ, zero_mul] at hh
    change (∑ i, pbar i * φ (x i)) = 0
    simpa only [mul_comm (pbar _)] using hh
  have hex := (pfaffianComplex_acyclic_of_regularTriple S d (M.map φ)
    (skew_of_map φ M hM) hreg ha hb hc).2.2
  obtain ⟨ybar, hybar⟩ := (hex _).mp hzero
  choose y hy using fun i => hφ (ybar i)
  let z := x - M.mulVecLin y
  have hz (i : Fin (2*d+1)) : φ (z i) = 0 := by
    have hm := RingHom.map_mulVec φ M y i
    change (M.map φ) *ᵥ ybar = φ ∘ x at hybar
    have hcomp : φ ∘ y = ybar := funext hy
    rw [hcomp, hybar] at hm
    change φ (x i - (M *ᵥ y) i) = 0
    simp only [map_sub, hm, Function.comp_apply, sub_self]
  have hDiv (i : Fin (2*d+1)) : H ∣ z i := by
    apply Ideal.mem_span_singleton.mp
    exact hKer ▸ RingHom.mem_ker.mpr (hz i)
  choose u hu using hDiv
  have hRowx : rowMap R p x = H*q := by
    change (∑ i, p i * x i) = H*q
    simpa only [mul_comm (p _)] using hx
  have hRowz : rowMap R p z = H*q := by
    change rowMap R p (x - M.mulVecLin y) = H * q
    rw [map_sub, hRowx]
    change H*q - ((rowMap R p).comp M.mulVecLin) y = H*q
    rw [rowMap_comp_matrix R d M hM, LinearMap.zero_apply, sub_zero]
  have hzu : z = H • u := funext hu
  rw [hzu, map_smul] at hRowz
  have hQuot : rowMap R p u = q := mul_left_cancel₀ hH hRowz
  apply Ideal.mem_span_range_iff_exists_fun.mpr
  refine ⟨u, ?_⟩
  change (∑ i, p i * u i) = q at hQuot
  simpa only [mul_comm (p _)] using hQuot

/-- A hyperplane nonzerodivisor for the square of the Pfaffian ideal. -/
theorem maximalPfaffianSquare_mem_of_hyperplane_mul
    (φ : R →+* S) (hφ : Surjective φ) {H q : R}
    (hH : H ≠ 0) (hKer : RingHom.ker φ = Ideal.span {H})
    (d : ℕ) (M : Matrix (Fin (2*(d+1)+1)) (Fin (2*(d+1)+1)) R)
    (hM : ∀ i j, M i j = -M j i)
    {a b c a' b' c' : S}
    (hreg : IsWeaklyRegular S [a,b,c])
    (ha : a ∈ maximalPfaffianIdeal S (d+1) (M.map φ))
    (hb : b ∈ maximalPfaffianIdeal S (d+1) (M.map φ))
    (hc : c ∈ maximalPfaffianIdeal S (d+1) (M.map φ))
    (hreg' : IsWeaklyRegular S [a',b',c'])
    (ha' : a' ∈ (maximalPfaffianIdeal S (d+1) (M.map φ))^2)
    (hb' : b' ∈ (maximalPfaffianIdeal S (d+1) (M.map φ))^2)
    (hc' : c' ∈ (maximalPfaffianIdeal S (d+1) (M.map φ))^2)
    (hq : H * q ∈ (maximalPfaffianIdeal R (d+1) M)^2) :
    q ∈ (maximalPfaffianIdeal R (d+1) M)^2 := by
  classical
  let n := 2*(d+1)+1
  let p := signedMaximalPfaffians R (d+1) M
  let Mbar := M.map φ
  let pbar := signedMaximalPfaffians S (d+1) Mbar
  have hp : φ ∘ p = pbar := funext (map_signedMaximalPfaffians R φ (d+1) M hM)
  have hMbar : ∀ i j, Mbar i j = -Mbar j i := skew_of_map φ M hM
  have ht : Mᵀ = -M := by
    apply Matrix.ext
    intro i j
    exact hM j i
  have htbar : Mbarᵀ = -Mbar := by
    apply Matrix.ext
    intro i j
    exact hMbar j i
  have hHφ : φ H = 0 := by
    apply RingHom.mem_ker.mp
    rw [hKer]
    exact Ideal.subset_span (Set.mem_singleton H)
  have hQR : H*q ∈ (squareAugmentation p).range := by
    rw [squareAugmentation_range p _ (invNat_two_add R)]
    exact hq
  obtain ⟨B, hB⟩ := hQR
  let Bbar : symmetricMatrices S n := ⟨B.val.map φ, by
    change (B.val.map φ)ᵀ = B.val.map φ
    apply Matrix.ext
    intro i j
    exact congrArg φ (congrFun (congrFun B.property i) j)⟩
  have hAug : squareAugmentation pbar Bbar = 0 := by
    have hh := congrArg φ hB
    change φ (p ⬝ᵥ (B.val *ᵥ p)) = φ (H*q) at hh
    have hmul : φ ∘ (B.val *ᵥ p) = B.val.map φ *ᵥ (φ ∘ p) :=
      funext (RingHom.map_mulVec φ B.val p)
    rw [RingHom.map_dotProduct, hmul, hp, map_mul, hHφ,
      zero_mul] at hh
    exact hh
  have hex := (pfaffianSquare_complex_acyclic_of_regularTriples S d Mbar hMbar
    hreg ha hb hc hreg' ha' hb' hc').2.2
  obtain ⟨C, hC⟩ := (hex Bbar).mp hAug
  obtain ⟨Cbar, rfl⟩ := (scalarMatrices S (2*(d+1))).mkQ_surjective C
  choose lift hlift using fun i j => hφ (Cbar i j)
  let A : Matrix (Fin n) (Fin n) R := Matrix.of lift
  have hAsign : A.map φ = Cbar := Matrix.ext hlift
  have hDiff : (squareDifferential M A).map φ = B.val.map φ := by
    have hh := congrArg Subtype.val hC
    change squareDifferential Mbar Cbar = B.val.map φ at hh
    change (A * M - M * Aᵀ).map φ = _
    rw [Matrix.map_sub, Matrix.map_mul, Matrix.map_mul, Matrix.transpose_map, hAsign]
    · exact hh
    · exact map_sub φ
  let T := B.val - squareDifferential M A
  have hT : Tᵀ = T := by
    change (B.val - squareDifferential M A)ᵀ = _
    rw [transpose_sub, show B.valᵀ = B.val from B.property, squareDifferential_symmetric M A ht]
  have hTzero : T.map φ = 0 := by simp [T, Matrix.map_sub, hDiff]
  have hDiv (i j : Fin n) : H ∣ T i j := by
    apply Ideal.mem_span_singleton.mp
    rw [← hKer]
    exact RingHom.mem_ker.mpr (congrFun (congrFun hTzero i) j)
  choose liftT hLiftT using hDiv
  let U : Matrix (Fin n) (Fin n) R := Matrix.of liftT
  have hU (i j : Fin n) : T i j = H * U i j := hLiftT i j
  have hUsym : Uᵀ = U := by
    apply Matrix.ext
    intro i j
    change U j i = U i j
    apply mul_left_cancel₀ hH
    rw [← hU j i, ← hU i j]
    exact congrFun (congrFun hT i) j
  let U' : symmetricMatrices R n := ⟨U, hUsym⟩
  let T' : symmetricMatrices R n := ⟨T, hT⟩
  have hTU : T' = H • U' := by
    apply Subtype.ext
    apply Matrix.ext
    exact hU
  have hMiddle := squareAugmentation_comp_middle M p ht
    (signedMaximalPfaffians_kernel R (d+1) M hM)
    (signedMaximalPfaffians_vecMul R (d+1) M hM)
  have hAugT : squareAugmentation p T' = H*q := by
    change squareAugmentation p (B - squareMiddleMap M ht ((scalarMatrices R (2*(d+1))).mkQ A)) =
      H*q
    rw [map_sub, hB]
    change H*q - ((squareAugmentation p).comp (squareMiddleMap M ht))
      ((scalarMatrices R (2*(d+1))).mkQ A) = H*q
    rw [hMiddle, LinearMap.zero_apply, sub_zero]
  rw [hTU, map_smul] at hAugT
  have hq' : squareAugmentation p U' = q := mul_left_cancel₀ hH hAugT
  rw [← hq']
  exact squareAugmentation_mem_idealSquare p U'

end FrobergFourMixed

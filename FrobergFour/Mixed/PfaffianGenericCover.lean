module

public import FrobergFour.Mixed.PfaffianGenericField

/-! Generic chart covers can be verified after evaluation in an arbitrary
field extension, at constants algebraically independent over the ground field. -/

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace FrobergFourMixed

open Matrix MvPolynomial
open FrobergFour.Pfaffian FrobergFour.PfaffianHomotopy FrobergFour.PfaffianResolution
open FrobergFour.LocalizationQuotientBaseChange

universe u
variable {K : Type u} [Field K] [CharZero K]
variable {I U : Type} {d r : ℕ} {Pivot : Type*}

set_option maxHeartbeats 1000000 in
/-- If each Pfaffian zero over a field with independent constants has a
nonzero selected principal minor, those principal minors generate the
unit ideal in the actual fraction-field quotient. -/
theorem weightedPfaffianFibre_pivots_cover
    (tail : I → MvPolynomial U K)
    (V : Matrix (Fin (2*d+1)) (Fin (2*d+1)) (MvPolynomial I K))
    (p : Pivot → Fin r → Fin (2*d+1)) (hV : ∀ i j, V i j = -V j i)
    (hpoint : ∀ (E : Type u) [Field E] [Algebra K E] [CharZero E]
      (a : I → E) (_ : AlgebraicIndependent K a) (x : U → E),
      let M := V.map (eval₂Hom (algebraMap K E) (fun i => a i + aeval x (tail i)))
      (∀ i, signedMaximalPfaffians E d M i = 0) →
      ∃ c, (M.submatrix (p c) (p c)).det ≠ 0) :
    Ideal.span (Set.range (fun c =>
      weightedGenericPivot tail V ((V.submatrix (p c) (p c)).det))) = ⊤ := by
  let J := weightedSourceIdeal tail V
  let B := MvPolynomial I K
  let F := FractionRing B
  let Q := Target F J
  let g := fun c => weightedGenericPivot tail V ((V.submatrix (p c) (p c)).det)
  change Ideal.span (Set.range g) = ⊤
  by_contra htop
  obtain ⟨P, hP, hle⟩ := Ideal.exists_le_maximal _ htop
  let _ := hP
  let E := Q ⧸ P
  let _ : Field E := Ideal.Quotient.field P
  let q : Q →+* E := Ideal.Quotient.mk P
  let qF : MvPolynomial U F →+* Q := Ideal.Quotient.mk (extendedIdeal F J)
  let ρ : MvPolynomial U B →+* E :=
    (q.comp qF).comp (MvPolynomial.map (algebraMap B F))
  let β : B →+* E := (algebraMap F E).comp (algebraMap B F)
  have hρC (b : B) : ρ (C b) = β b := by
    change q (qF (MvPolynomial.map (algebraMap B F) (C b))) = β b
    rw [MvPolynomial.map_C]
    rfl
  let _ : Algebra K E := (β.comp C).toAlgebra
  let _ : CharZero E := charZero_of_injective_algebraMap (algebraMap K E).injective
  let βₐ : B →ₐ[K] E := { β with commutes' := fun _ => rfl }
  let a : I → E := fun i => β (X i)
  have ha : AlgebraicIndependent K a := by
    have hinj : Function.Injective β :=
      (algebraMap F E).injective.comp (IsFractionRing.injective B F)
    exact (algebraicIndependent_X _ _).map' (f := βₐ) hinj
  let x : U → E := fun j => ρ (X j)
  have htail (z : MvPolynomial U K) : ρ (MvPolynomial.map C z) = aeval x z := by
    have h : ρ.comp (MvPolynomial.map C) = (aeval x).toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro k
        change ρ (MvPolynomial.map C (C k)) = aeval x (C k)
        rw [MvPolynomial.map_C, hρC, aeval_C]
        exact (βₐ.commutes k)
      · intro j
        change ρ (MvPolynomial.map C (X j)) = aeval x (X j)
        rw [MvPolynomial.map_X, aeval_X]
    exact RingHom.congr_fun h z
  let v := fun i => a i + aeval x (tail i)
  let ev := eval₂Hom (algebraMap K E) v
  let shift := (affineCoefficientChange tail).toRingHom
  have hweighted : (ρ.comp shift).comp C = ev := by
    apply MvPolynomial.ringHom_ext
    · intro k
      change ρ (affineCoefficientTranslation tail (C (C k))) = ev (C k)
      rw [show affineCoefficientTranslation tail (C (C k)) = C (C k) from by
        simp [affineCoefficientTranslation], hρC, eval₂Hom_C]
      rfl
    · intro i
      change ρ (affineCoefficientTranslation tail (C (X i))) = ev (X i)
      rw [affineCoefficientTranslation_C_X, map_add, hρC, htail]
      change v i = eval₂Hom (algebraMap K E) v (X i)
      exact (eval₂Hom_X' (algebraMap K E) v i).symm
  let M := V.map ev
  have hEval : (affinePfaffianMatrix tail V).map ρ = M := by
    funext i j
    exact RingHom.congr_fun hweighted (V i j)
  have hA : ∀ i j, affinePfaffianMatrix tail V i j = -affinePfaffianMatrix tail V j i := by
    intro i j
    change shift (C (V i j)) = -shift (C (V j i))
    rw [hV i j, map_neg, map_neg]
  have hp : ∀ i, signedMaximalPfaffians E d M i = 0 := by
    intro i
    let f := signedMaximalPfaffians _ d (affinePfaffianMatrix tail V) i
    have hf : f ∈ J := Ideal.subset_span ⟨i, rfl⟩
    have hz : qF (MvPolynomial.map (algebraMap B F) f) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem _ hf)
    have hz' : ρ f = 0 := by
      change q (qF (MvPolynomial.map (algebraMap B F) f)) = 0
      rw [hz, map_zero]
    change ρ (signedMaximalPfaffians _ d (affinePfaffianMatrix tail V) i) = 0 at hz'
    rw [map_signedMaximalPfaffians _ ρ d _ hA i] at hz'
    change signedMaximalPfaffians E d ((affinePfaffianMatrix tail V).map ρ) i = 0 at hz'
    rwa [hEval] at hz'
  obtain ⟨c, hc⟩ := hpoint E a ha x hp
  have hmem : g c ∈ P := hle (Ideal.subset_span ⟨c, rfl⟩)
  have hz : q (g c) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hmem
  apply hc
  let N := V.submatrix (p c) (p c)
  change ρ (shift (C N.det)) = 0 at hz
  have hz' : ev N.det = 0 := (RingHom.congr_fun hweighted N.det).symm.trans hz
  rw [RingHom.map_det] at hz'
  exact hz'

end FrobergFourMixed

module

public import FrobergFour.PfaffianResolution
public import Mathlib.RingTheory.MvPolynomial.Ideal

/-! In an affine chart the constant coefficients of the allowed entries
can be shifted by the higher spatial monomials, independently in every
entry. The Pfaffian ideals and their chart elements transport under this
polynomial coordinate change. -/

@[expose] public section

noncomputable section

namespace FrobergFourMixed

open Matrix MvPolynomial
open FrobergFour.Pfaffian FrobergFour.PfaffianHomotopy FrobergFour.PfaffianResolution

variable {R I U : Type*} [CommRing R]

abbrev AffinePfaffianRing (I U R : Type*) [CommRing R] :=
  MvPolynomial U (MvPolynomial I R)

/-- The coefficient-coordinate substitution with the spatial variables fixed. -/
def affineCoefficientTranslation (tail : I → MvPolynomial U R) :
    AffinePfaffianRing I U R →+* AffinePfaffianRing I U R :=
  eval₂Hom (eval₂Hom (C.comp C)
    (fun i => C (X i) + MvPolynomial.map C (tail i))) X

@[simp] theorem affineCoefficientTranslation_X
    (tail : I → MvPolynomial U R) (u : U) :
    affineCoefficientTranslation tail (X u) = X u := by
  simp [affineCoefficientTranslation]

@[simp] theorem affineCoefficientTranslation_C_X
    (tail : I → MvPolynomial U R) (i : I) :
    affineCoefficientTranslation tail (C (X i)) = C (X i) + MvPolynomial.map C (tail i) := by
  simp [affineCoefficientTranslation]

@[simp] theorem affineCoefficientTranslation_map_C
    (tail : I → MvPolynomial U R) (p : MvPolynomial U R) :
    affineCoefficientTranslation tail (MvPolynomial.map C p) = MvPolynomial.map C p := by
  have h : (affineCoefficientTranslation tail).comp (MvPolynomial.map C) =
      MvPolynomial.map C := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [affineCoefficientTranslation]
    · intro x
      simp
  exact RingHom.congr_fun h p

theorem affineCoefficientTranslation_inv
    (tail : I → MvPolynomial U R) :
    (affineCoefficientTranslation (fun i => -tail i)).comp
        (affineCoefficientTranslation tail) = RingHom.id _ := by
  apply MvPolynomial.ringHom_ext
  · have h : ((affineCoefficientTranslation (fun i => -tail i)).comp
        (affineCoefficientTranslation tail)).comp C = C := by
      apply MvPolynomial.ringHom_ext
      · intro r
        simp [affineCoefficientTranslation]
      · intro i
        simp only [RingHom.comp_apply, affineCoefficientTranslation_C_X, map_add,
          affineCoefficientTranslation_map_C, map_neg]
        simp [add_assoc]
    intro p
    exact RingHom.congr_fun h p
  · intro u
    simp

/-- Translation by the independently weighted spatial tails is an
automorphism before localizing the coefficient ring. -/
def affineCoefficientChange (tail : I → MvPolynomial U R) :
    AffinePfaffianRing I U R ≃+* AffinePfaffianRing I U R :=
  RingEquiv.ofRingHom (affineCoefficientTranslation tail)
    (affineCoefficientTranslation (fun i => -tail i))
    (by simpa only [neg_neg] using affineCoefficientTranslation_inv (fun i => -tail i))
    (affineCoefficientTranslation_inv tail)

section Pfaffians

variable [Algebra ℚ R]

/-- The evaluated family obtained from a matrix of independent value
coordinates, allowing any prescribed zero positions in the matrix. -/
def affinePfaffianMatrix {d : ℕ} (tail : I → MvPolynomial U R)
    (V : Matrix (Fin (2 * d + 1)) (Fin (2 * d + 1)) (MvPolynomial I R)) :
    Matrix (Fin (2 * d + 1)) (Fin (2 * d + 1)) (AffinePfaffianRing I U R) :=
  (V.map C).map (affineCoefficientChange tail)

omit [Algebra ℚ R] in
theorem affinePfaffianMatrix_entry {d : ℕ} (tail : I → MvPolynomial U R)
    (V : Matrix (Fin (2 * d + 1)) (Fin (2 * d + 1)) (MvPolynomial I R))
    (i j : Fin (2 * d + 1)) (c : I) (h : V i j = X c) :
    affinePfaffianMatrix tail V i j = C (X c) + MvPolynomial.map C (tail c) := by
  change affineCoefficientTranslation tail (C (V i j)) = _
  rw [h, affineCoefficientTranslation_C_X]

theorem pfaffianIdeal_map {A B : Type*} [CommRing A] [CommRing B]
    [Algebra ℚ A] [Algebra ℚ B]
    (f : A →+* B) (d : ℕ) (V : Matrix (Fin (2 * d + 1)) (Fin (2 * d + 1)) A)
    (hV : ∀ i j, V i j = -V j i) :
    (maximalPfaffianIdeal A d V).map f = maximalPfaffianIdeal B d (V.map f) := by
  rw [maximalPfaffianIdeal, Ideal.map_span, ← Set.range_comp]
  congr 1
  exact congrArg Set.range (funext (map_signedMaximalPfaffians A f d V hV))

/-- The affine weighted Pfaffian ideal is the translation of the independent
value-coordinate ideal after adjoining the spatial variables. -/
theorem affinePfaffianIdeal_eq_map {d : ℕ} (tail : I → MvPolynomial U R)
    (V : Matrix (Fin (2 * d + 1)) (Fin (2 * d + 1)) (MvPolynomial I R))
    (hV : ∀ i j, V i j = -V j i) :
    maximalPfaffianIdeal (AffinePfaffianRing I U R) d (affinePfaffianMatrix tail V) =
      ((maximalPfaffianIdeal (MvPolynomial I R) d V).map C).map
        (affineCoefficientChange tail).toRingHom := by
  rw [pfaffianIdeal_map C d V hV]
  exact (pfaffianIdeal_map _ d (V.map C)
    (fun i j => (congrArg C (hV i j)).trans (map_neg C _))).symm

/-- The incidence coordinate rings are isomorphic. This argument works
for the full alternating pattern and for the signed zero-block pattern. -/
def affinePfaffianQuotientEquiv {d : ℕ} (tail : I → MvPolynomial U R)
    (V : Matrix (Fin (2 * d + 1)) (Fin (2 * d + 1)) (MvPolynomial I R))
    (hV : ∀ i j, V i j = -V j i) :
    (AffinePfaffianRing I U R ⧸ (maximalPfaffianIdeal (MvPolynomial I R) d V).map C) ≃+*
      (AffinePfaffianRing I U R ⧸
        maximalPfaffianIdeal (AffinePfaffianRing I U R) d (affinePfaffianMatrix tail V)) :=
  Ideal.quotientEquiv _ _ (affineCoefficientChange tail) (affinePfaffianIdeal_eq_map tail V hV)

end Pfaffians

end FrobergFourMixed

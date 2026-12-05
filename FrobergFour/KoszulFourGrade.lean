module

public import FrobergFour.KoszulFour
public import FrobergFour.ResolutionAcyclicityFour

/-!
# Four-generator Koszul exactness from a regular sequence in its ideal

The generators themselves are arbitrary. The scalar homotopies of the actual
Koszul complex show that their ideal annihilates positive homology, so a
weakly regular four-sequence anywhere in that ideal forces exactness by the
proved length-four acyclicity criterion. In particular, containing four
coordinate powers suffices in a four-variable polynomial ring.
-/

@[expose] public section

noncomputable section
namespace FrobergFour.KoszulFourGrade

open Function LinearMap RingTheory.Sequence
open FrobergFour.KoszulFour

variable {R : Type*} [CommRing R]

/-- A regular four-sequence contained in the generated ideal forces acyclicity
of the actual Koszul complex of `q`. No self-regularity hypothesis on `q` is used. -/
theorem acyclic_of_regularSequence_in_ideal (q : Fin 4 → R) {x y z w : R}
    (hreg : IsWeaklyRegular R [x,y,z,w])
    (hx : x ∈ Ideal.span (Set.range q)) (hy : y ∈ Ideal.span (Set.range q))
    (hz : z ∈ Ideal.span (Set.range q)) (hw : w ∈ Ideal.span (Set.range q)) :
    Injective (d4 q) ∧ Exact (d4 q) (d3 q) ∧ Exact (d3 q) (d2 q) ∧ Exact (d2 q) (d1 q) := by
  obtain ⟨h34,h23,h12⟩ := differentials_comp q
  obtain ⟨h₄,h₃,h₂,h₁⟩ := ideal_annihilates_positive_homology q
  exact FrobergFour.Resolution.acyclic_of_regularQuadruple h34 h23 h12
    hreg hx hy hz hw h₄ h₃ h₂ h₁

/-- The same ideal-grade criterion in the ordinary `1,4,6,4,1` coordinates. -/
theorem coordinate_acyclic_of_regularSequence_in_ideal (q : Fin 4 → R) {x y z w : R}
    (hreg : IsWeaklyRegular R [x,y,z,w])
    (hx : x ∈ Ideal.span (Set.range q)) (hy : y ∈ Ideal.span (Set.range q))
    (hz : z ∈ Ideal.span (Set.range q)) (hw : w ∈ Ideal.span (Set.range q)) :
    Injective (coordinateD4 q) ∧ Exact (coordinateD4 q) (coordinateD3 q) ∧
      Exact (coordinateD3 q) (coordinateD2 q) ∧ Exact (coordinateD2 q) (coordinateD1 q) := by
  obtain ⟨h4,h43,h32,h21⟩ := acyclic_of_regularSequence_in_ideal q hreg hx hy hz hw
  refine ⟨coordinates3.injective.comp h4, ?_, ?_, ?_⟩
  · simpa only [coordinateD4, coordinateD3, LinearEquiv.refl_symm,
      LinearEquiv.refl_toLinearMap, LinearMap.comp_id] using
      exact_transport (LinearEquiv.refl R R) coordinates3 coordinates2 h43
  · exact exact_transport coordinates3 coordinates2 coordinates1 h32
  · simpa only [coordinateD1, coordinateD2, LinearEquiv.refl_toLinearMap,
      LinearMap.id_comp] using
      exact_transport coordinates2 coordinates1 (LinearEquiv.refl R R) h21

/-- Actual membership of four coordinate powers implies Koszul exactness of
an arbitrary four-tuple, over every commutative coefficient ring. -/
theorem acyclic_of_coordinatePowers_mem (K : Type*) [CommRing K]
    (q : Fin 4 → MvPolynomial (Fin 4) K) (e : Fin 4 → ℕ)
    (hmem : ∀ i, (MvPolynomial.X i : MvPolynomial (Fin 4) K)^e i ∈ Ideal.span (Set.range q)) :
    Injective (d4 q) ∧ Exact (d4 q) (d3 q) ∧ Exact (d3 q) (d2 q) ∧ Exact (d2 q) (d1 q) := by
  apply acyclic_of_regularSequence_in_ideal q
    (x := MvPolynomial.X 0 ^ e 0) (y := MvPolynomial.X 1 ^ e 1)
    (z := MvPolynomial.X 2 ^ e 2) (w := MvPolynomial.X 3 ^ e 3)
  · simpa using FrobergFour.RegularWitness.coordinatePowers_isWeaklyRegular
      (K := K) [0,1,2,3] (by decide) e
  · exact hmem 0
  · exact hmem 1
  · exact hmem 2
  · exact hmem 3

/-- The coordinate version needed for homogeneous matrix transfer. The input
is genuine ideal membership of the four displayed coordinate powers. -/
theorem coordinate_acyclic_of_coordinatePowers_mem (K : Type*) [CommRing K]
    (q : Fin 4 → MvPolynomial (Fin 4) K) (e : Fin 4 → ℕ)
    (hmem : ∀ i, (MvPolynomial.X i : MvPolynomial (Fin 4) K)^e i ∈ Ideal.span (Set.range q)) :
    Injective (coordinateD4 q) ∧ Exact (coordinateD4 q) (coordinateD3 q) ∧
      Exact (coordinateD3 q) (coordinateD2 q) ∧ Exact (coordinateD2 q) (coordinateD1 q) := by
  apply coordinate_acyclic_of_regularSequence_in_ideal q
    (x := MvPolynomial.X 0 ^ e 0) (y := MvPolynomial.X 1 ^ e 1)
    (z := MvPolynomial.X 2 ^ e 2) (w := MvPolynomial.X 3 ^ e 3)
  · simpa using FrobergFour.RegularWitness.coordinatePowers_isWeaklyRegular
      (K := K) [0,1,2,3] (by decide) e
  · exact hmem 0
  · exact hmem 1
  · exact hmem 2
  · exact hmem 3

end FrobergFour.KoszulFourGrade

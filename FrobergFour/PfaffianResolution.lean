module

public import FrobergFour.PfaffianHomotopy
public import FrobergFour.ResolutionAcyclicity

/-!
Exactness of the actual odd alternating Pfaffian complex follows from a weakly
regular triple in its maximal-Pfaffian ideal. The homology annihilators are
proved from the explicit exterior cofactor homotopies; exactness is not an
input to this result.
-/

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace FrobergFour.PfaffianResolution

open FrobergFour.Pfaffian FrobergFour.PfaffianHomotopy
open FrobergFour.Resolution Function RingTheory.Sequence

variable (R : Type*) [CommRing R] [Algebra ℚ R]

/-- The ideal of signed maximal Pfaffians of an odd matrix. -/
def maximalPfaffianIdeal (d : ℕ)
    (B : Matrix (Fin (2*d+1)) (Fin (2*d+1)) R) : Ideal R :=
  Ideal.span (Set.range (signedMaximalPfaffians R d B))

/-- The Pfaffian ideal kills the kernel at the initial ground-ring term. -/
theorem maximalPfaffianIdeal_le_annihilator_ker (d : ℕ)
    (B : Matrix (Fin (2*d+1)) (Fin (2*d+1)) R) :
    maximalPfaffianIdeal R d B ≤
      Module.annihilator R (LinearMap.ker (columnMap R (signedMaximalPfaffians R d B))) := by
  exact span_le_annihilator_ker_vector (signedMaximalPfaffians R d B)

/-- Explicit cofactor homotopies kill the upper-middle homology. -/
theorem maximalPfaffianIdeal_le_upper_homology (m : ℕ)
    (B : Matrix (Fin (2*(m+1)+1)) (Fin (2*(m+1)+1)) R)
    (hB : ∀ i j, B i j = -B j i) :
    maximalPfaffianIdeal R (m+1) B ≤
      homologyAnnihilator (columnMap R (signedMaximalPfaffians R (m+1) B)) B.mulVecLin := by
  apply span_le_homologyAnnihilator
  intro i
  exact mem_homologyAnnihilator_of_homotopy
    (rowMap R (Pi.single i 1)) (cofactorMatrix R m B i).mulVecLin
    (scalarHomotopy_at_column R m B hB i)

/-- Explicit cofactor homotopies kill the lower-middle homology. -/
theorem maximalPfaffianIdeal_le_lower_homology (m : ℕ)
    (B : Matrix (Fin (2*(m+1)+1)) (Fin (2*(m+1)+1)) R)
    (hB : ∀ i j, B i j = -B j i) :
    maximalPfaffianIdeal R (m+1) B ≤
      homologyAnnihilator B.mulVecLin (rowMap R (signedMaximalPfaffians R (m+1) B)) := by
  apply span_le_homologyAnnihilator
  intro i
  exact mem_homologyAnnihilator_of_homotopy
    (cofactorMatrix R m B i).mulVecLin (columnMap R (Pi.single i 1))
    (scalarHomotopy_at_row R m B hB i)

/-- A regular triple in the Pfaffian ideal makes the genuine Pfaffian complex
acyclic in its three positive degrees. This includes every odd size at least three. -/
theorem pfaffianComplex_acyclic_of_regularTriple_succ (m : ℕ)
    (B : Matrix (Fin (2*(m+1)+1)) (Fin (2*(m+1)+1)) R)
    (hB : ∀ i j, B i j = -B j i)
    {x y z : R} (hreg : IsWeaklyRegular R [x,y,z])
    (hx : x ∈ maximalPfaffianIdeal R (m+1) B)
    (hy : y ∈ maximalPfaffianIdeal R (m+1) B)
    (hz : z ∈ maximalPfaffianIdeal R (m+1) B) :
    Injective (columnMap R (signedMaximalPfaffians R (m+1) B)) ∧
      Exact (columnMap R (signedMaximalPfaffians R (m+1) B)) B.mulVecLin ∧
      Exact B.mulVecLin (rowMap R (signedMaximalPfaffians R (m+1) B)) := by
  exact acyclic_of_regularTriple (matrix_comp_columnMap R (m+1) B hB)
    (rowMap_comp_matrix R (m+1) B hB) hreg hx hy hz
    (maximalPfaffianIdeal_le_annihilator_ker R (m+1) B)
    (maximalPfaffianIdeal_le_upper_homology R m B hB)
    (maximalPfaffianIdeal_le_lower_homology R m B hB)

/-- At size one the empty Pfaffian is one, so both end maps are
isomorphisms and the middle map is zero. No regular-sequence hypothesis is needed. -/
theorem pfaffianComplex_acyclic_zero
    (B : Matrix (Fin (2*0+1)) (Fin (2*0+1)) R)
    (hB : ∀ i j, B i j = -B j i) :
    Injective (columnMap R (signedMaximalPfaffians R 0 B)) ∧
      Exact (columnMap R (signedMaximalPfaffians R 0 B)) B.mulVecLin ∧
      Exact B.mulVecLin (rowMap R (signedMaximalPfaffians R 0 B)) := by
  have : Subsingleton (Fin (2*0+1)) := by
    change Subsingleton (Fin 1)
    infer_instance
  have hp (i : Fin (2*0+1)) : signedMaximalPfaffians R 0 B i = 1 := by
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    simp [signedMaximalPfaffians, pfaffian_zero]
  have hcol (a : R) (i : Fin (2*0+1)) :
      columnMap R (signedMaximalPfaffians R 0 B) a i = a := by
    change a * signedMaximalPfaffians R 0 B i = a
    rw [hp, mul_one]
  have hrow (v : Fin (2*0+1) → R) :
      rowMap R (signedMaximalPfaffians R 0 B) v = v 0 := by
    simp [rowMap, dotProduct, hp]
  refine ⟨?_, ?_, ?_⟩
  · intro a b hab
    have hh := congrFun hab 0
    simpa only [hcol] using hh
  · intro v
    constructor
    · intro _
      refine ⟨v 0, ?_⟩
      funext i
      rw [hcol]
      exact congrArg v (Subsingleton.elim _ _)
    · rintro ⟨a, rfl⟩
      exact LinearMap.congr_fun (matrix_comp_columnMap R 0 B hB) a
  · intro v
    constructor
    · intro hv
      have hv0 : v 0 = 0 := (hrow v).symm.trans hv
      have hvzero : v = 0 := by
        funext i
        have hi : i = 0 := Subsingleton.elim _ _
        simpa only [hi, Pi.zero_apply] using hv0
      refine ⟨0, ?_⟩
      simp [hvzero]
    · rintro ⟨a, rfl⟩
      exact LinearMap.congr_fun (rowMap_comp_matrix R 0 B hB) a

/-- The odd alternating Pfaffian complex is exact in every positive degree
whenever its maximal-Pfaffian ideal contains a weakly regular triple.
This statement also covers the empty maximal Pfaffian at matrix size one. -/
theorem pfaffianComplex_acyclic_of_regularTriple (d : ℕ)
    (B : Matrix (Fin (2*d+1)) (Fin (2*d+1)) R)
    (hB : ∀ i j, B i j = -B j i)
    {x y z : R} (hreg : IsWeaklyRegular R [x,y,z])
    (hx : x ∈ maximalPfaffianIdeal R d B)
    (hy : y ∈ maximalPfaffianIdeal R d B)
    (hz : z ∈ maximalPfaffianIdeal R d B) :
    Injective (columnMap R (signedMaximalPfaffians R d B)) ∧
      Exact (columnMap R (signedMaximalPfaffians R d B)) B.mulVecLin ∧
      Exact B.mulVecLin (rowMap R (signedMaximalPfaffians R d B)) := by
  cases d with
  | zero => exact pfaffianComplex_acyclic_zero R B hB
  | succ m => exact pfaffianComplex_acyclic_of_regularTriple_succ R m B hB hreg hx hy hz

end FrobergFour.PfaffianResolution

module

public import FrobergFour.Mixed.CurveIncidenceGraded

/-! The total rank defect of multiplication by the moving generators on the plane curve. -/

@[expose] public section

noncomputable section

namespace FrobergFour.Mixed

open Matrix Module

/-- For each moved generator, count the missing cofactor conditions imposed by the
covector and add these dimensions over the moving family. -/
def gradedDirectionDefect {K A E J w : Type*} [Field K] [Field E] [Algebra K E]
    [CommRing A] [Algebra K A] [Fintype J] [Fintype w]
    (G : ℕ → Submodule K A) [GradedAlgebra G]
    {ι κ : J → Type*} [∀ j, Fintype (ι j)] [∀ j, Fintype (κ j)]
    {e b : J → ℕ} {t : ℕ} (hg : ∀ j, e j + b j = t)
    (bu : ∀ j, Basis (ι j) K (G (e j))) (bc : ∀ j, Basis (κ j) K (G (b j)))
    (bw : Basis w K (G t)) (point : w → E) : ℕ :=
  ∑ i, (Fintype.card (κ i) -
    (pointConstraintMatrix (basisMultiplicationTable (gradedBilinearProduct G (hg i))
      (bu i) (bc i) bw) point).rank)

end FrobergFour.Mixed

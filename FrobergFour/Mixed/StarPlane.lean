module

public import FrobergFour.Mixed.StarInterpolation
public import FrobergFour.Mixed.Multiplication
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic

/-! Restricting the Vandermonde star configuration to a marked plane. -/

@[expose] public section

noncomputable section

namespace FrobergFourMixed.StarInterpolation

open Finset MvPolynomial

variable {K I : Type*} [Field K]

def planeCoordinates (a : K) : Fin 4 → Poly K 3 :=
  ![-C a * X 0, X 0 - C a * X 1, X 1 - C a * X 2, X 2]

/-- Substitution by the coefficients of a univariate polynomial multiplied
by the linear factor with root a. -/
def planeRestriction (a : K) : Poly K 4 →ₐ[K] Poly K 3 :=
  MvPolynomial.aeval (planeCoordinates a)

def planeLift (a : K) : Poly K 3 →ₐ[K] Poly K 4 :=
  MvPolynomial.aeval ![X 1 + C a * X 2 + C (a ^ 2) * X 3, X 2 + C a * X 3, X 3]

theorem planeCoordinates_homogeneous (a : K) (i : Fin 4) :
    (planeCoordinates a i).IsHomogeneous 1 := by
  fin_cases i
  · simpa [planeCoordinates, neg_mul] using ((isHomogeneous_X K (0 : Fin 3)).C_mul a).neg
  · exact (isHomogeneous_X K 0).sub ((isHomogeneous_X K 1).C_mul a)
  · exact (isHomogeneous_X K 1).sub ((isHomogeneous_X K 2).C_mul a)
  · exact isHomogeneous_X K 2

theorem planeRestriction_homogeneous (a : K) {q : ℕ} {f : Poly K 4}
    (hf : f.IsHomogeneous q) : (planeRestriction a f).IsHomogeneous q := by
  simpa only [planeRestriction, one_mul] using
    hf.aeval (planeCoordinates a) (planeCoordinates_homogeneous a)

private theorem planeLift_restriction_sub_self (a : K) (i : Fin 4) :
    planeLift a (planeRestriction a (X i)) - X i =
      if i = 0 then -evaluationForm 3 a else 0 := by
  fin_cases i <;>
    simp [planeLift, planeRestriction, planeCoordinates, evaluationForm, Fin.sum_univ_four] <;>
    ring

/-- A polynomial restricting to zero is a multiple of the marked plane
equation, by lifting the explicit substitution modulo its principal ideal. -/
theorem dvd_of_planeRestriction_eq_zero (a : K) {f : Poly K 4}
    (hf : planeRestriction a f = 0) : evaluationForm 3 a ∣ f := by
  let L := evaluationForm 3 a
  let J := Ideal.span ({L} : Set (Poly K 4))
  let q := Ideal.Quotient.mkₐ K J
  have hcomp : q.comp ((planeLift a).comp (planeRestriction a)) = q := by
    ext i
    change q (planeLift a (planeRestriction a (X i))) = q (X i)
    apply sub_eq_zero.mp
    rw [← map_sub, planeLift_restriction_sub_self]
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    split_ifs
    · exact J.neg_mem (Ideal.subset_span (Set.mem_singleton L))
    · exact J.zero_mem
  have hq := DFunLike.congr_fun hcomp f
  change q (planeLift a (planeRestriction a f)) = q f at hq
  rw [hf, map_zero, map_zero] at hq
  exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hq.symm)

section NodeRestriction

variable [DecidableEq I]

private theorem nodePolynomial_insert (a : I → K) (N : Finset I) {i : I} (hi : i ∉ N) :
    nodePolynomial a (insert i N) =
      (Polynomial.X - Polynomial.C (a i)) * nodePolynomial a N := by
  exact prod_insert hi

private theorem eval_planeCoordinates_nodeVector (a : I → K) (N : Finset I) (i : I)
    (hi : i ∉ N) (hN : N.card = 2) :
    (fun j => eval (nodeVector 2 a N) (planeCoordinates (a i) j)) =
      nodeVector 3 a (insert i N) := by
  have hcoeff : (nodePolynomial a N).coeff 3 = 0 := by
    apply Polynomial.coeff_eq_zero_of_natDegree_lt
    rw [nodePolynomial_natDegree, hN]
    decide
  funext j
  fin_cases j <;>
    simp [planeCoordinates, nodeVector, nodePolynomial_insert a N hi, sub_mul,
      Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X_mul, hcoeff]

theorem eval_planeRestriction_nodeVector (a : I → K) (N : Finset I) (i : I)
    (hi : i ∉ N) (hN : N.card = 2) (f : Poly K 4) :
    eval (nodeVector 2 a N) (planeRestriction (a i) f) =
      eval (nodeVector 3 a (insert i N)) f := by
  have hcomp :
      (MvPolynomial.aeval (nodeVector 2 a N)).comp (planeRestriction (a i)) =
        MvPolynomial.aeval (nodeVector 3 a (insert i N)) := by
    ext j
    simp only [AlgHom.comp_apply, planeRestriction, MvPolynomial.aeval_X]
    exact congrFun (eval_planeCoordinates_nodeVector a N i hi hN) j
  exact DFunLike.congr_fun hcomp f

/-- A homogeneous form vanishing on all triple nodes of a marked plane has
a homogeneous cofactor for its plane equation. The degree-zero case uses
the zero module of multipliers. -/
theorem marked_plane_division (a : I → K) (ha : Function.Injective a) (S : Finset I)
    {i : I} (hi : i ∈ S) {q : ℕ} (hS : S.card = q + 3) {f : Poly K 4}
    (hf : f.IsHomogeneous q)
    (hz : ∀ N ⊆ S, N.card = 3 → i ∈ N → eval (nodeVector 3 a N) f = 0) :
    ∃ g : Multipliers K 4 1 q, f = evaluationForm 3 (a i) * g.val := by
  have hsize : (S.erase i).card = q + 2 := by
    rw [card_erase_of_mem hi, hS]
    omega
  have hdeg : (S.erase i).card - 2 = q := by omega
  have hres : planeRestriction (a i) f = 0 := by
    let e := evaluateFormsEquiv 2 a (S.erase i) (by omega) ha
    let g : Forms K 3 ((S.erase i).card - 2) :=
      ⟨planeRestriction (a i) f, hdeg.symm ▸ planeRestriction_homogeneous (a i) hf⟩
    have hg : g = 0 := by
      apply e.injective
      funext N
      have hN : N.val ⊆ S.erase i ∧ N.val.card = 2 := mem_powersetCard.mp N.property
      have hnot : i ∉ N.val := fun himem => (mem_erase.mp (hN.1 himem)).1 rfl
      have hs : insert i N.val ⊆ S := insert_subset_iff.mpr
        ⟨hi, hN.1.trans (erase_subset _ _)⟩
      have hcard : (insert i N.val).card = 3 := by rw [card_insert_of_notMem hnot, hN.2]
      rw [map_zero]
      change eval (nodeVector 2 a N.val) (planeRestriction (a i) f) = 0
      rw [eval_planeRestriction_nodeVector a N.val i hnot hN.2 f]
      exact hz _ hs hcard (mem_insert_self _ _)
    exact congrArg Subtype.val hg
  obtain ⟨g, hg⟩ := dvd_of_planeRestriction_eq_zero (a i) hres
  refine ⟨projectMultiplier 1 q g, ?_⟩
  let L : Forms K 4 1 := ⟨evaluationForm 3 (a i), evaluationForm_isHomogeneous 3 (a i)⟩
  calc
    f = homogeneousComponent q f := (homogeneousComponent_eq_self hf).symm
    _ = homogeneousComponent q (L.val * g) := congrArg (homogeneousComponent q) hg
    _ = L.val * (projectMultiplier 1 q g).val := homogeneousComponent_mul_project L g

end NodeRestriction

end FrobergFourMixed.StarInterpolation

module

public import FrobergFour.Mixed.RankThreeSection
public import FrobergFour.Mixed.PfaffianConormal

/-! Relations on the conormal classes of an ideal's generators are the
reductions modulo that ideal of its first syzygies. -/

@[expose] public section

noncomputable section

open scoped BigOperators Matrix

namespace FrobergFour.Mixed.RankThree

open FrobergFour.PfaffianHomotopy FrobergFour.Mixed FrobergFour.Pfaffian
open Matrix

theorem chartConormal_eq_presentation_range {R E I J : Type*}
    [CommRing R] [CommRing E] [Fintype I] [Fintype J]
    (p : I → R) (M : Matrix I J R)
    (Q : Ideal R) (hQ : Q = Ideal.span (Set.range p))
    (e : R ⧸ Q ≃+* E)
    (hex : Function.Exact M.mulVecLin (rowMap R p)) :
    chartConormalSubmodule Q e (fun i => ⟨p i, hQ ▸ Ideal.subset_span ⟨i, rfl⟩⟩) =
      (M.map (e.toRingHom.comp (Ideal.Quotient.mk Q))).mulVecLin.range := by
  classical
  let φ := e.toRingHom.comp (Ideal.Quotient.mk Q)
  have hsur : Function.Surjective φ := e.surjective.comp Ideal.Quotient.mk_surjective
  have hφ (x : R) (hx : x ∈ Q) : φ x = 0 := by
    change e (Ideal.Quotient.mk Q x) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr hx, map_zero]
  let P (i : I) : Q := ⟨p i, hQ ▸ Ideal.subset_span ⟨i, rfl⟩⟩
  ext x
  constructor
  · intro hx
    choose a ha using fun i => hsur (x i)
    have hax : φ ∘ a = x := funext ha
    have haSquare : (∑ i, a i * p i) ∈ Q ^ 2 := by
      apply (chartConormalSubmodule_mem_iff_mk Q e P a).mp
      change φ ∘ a ∈ chartConormalSubmodule Q e P
      rwa [hax]
    rw [pow_two, ← Ideal.smul_eq_mul] at haSquare
    have haSpan : (∑ i, a i * p i) ∈ Q • Submodule.span R (Set.range p) := by
      simpa only [hQ] using haSquare
    obtain ⟨v, hv, hvSum⟩ :=
      (Submodule.mem_ideal_smul_span_iff_exists_sum Q p _).mp haSpan
    rw [Finsupp.sum_fintype v (fun i c => c • p i) (fun i => zero_smul _ (p i))] at hvSum
    have hrow : rowMap R p (a - (v : I → R)) = 0 := by
      rw [map_sub, sub_eq_zero]
      change (∑ i, p i * a i) = ∑ i, p i * v i
      simpa only [smul_eq_mul, mul_comm (p _)] using hvSum.symm
    obtain ⟨y, hy⟩ := (hex _).mp hrow
    refine ⟨φ ∘ y, ?_⟩
    funext i
    change (M.map φ *ᵥ (φ ∘ y)) i = x i
    rw [← RingHom.map_mulVec]
    change φ (M.mulVecLin y i) = x i
    rw [hy, Pi.sub_apply, map_sub, hφ _ (hv i), sub_zero, ha]
  · rintro ⟨y, rfl⟩
    choose a ha using fun i => hsur (y i)
    have hay : φ ∘ a = y := funext ha
    have hmap : (M.map φ).mulVecLin y = φ ∘ M.mulVecLin a := by
      funext i
      rw [← hay]
      exact (RingHom.map_mulVec φ M a i).symm
    change (M.map φ).mulVecLin y ∈ chartConormalSubmodule Q e P
    rw [hmap]
    apply (chartConormalSubmodule_mem_iff_mk Q e P _).mpr
    have hzero := (hex _).mpr ⟨a, rfl⟩
    change (∑ i, p i * M.mulVecLin a i) = 0 at hzero
    change (∑ i, M.mulVecLin a i * p i) ∈ Q ^ 2
    simpa only [mul_comm _ (p _), hzero] using (show (0 : R) ∈ Q ^ 2 from (Q ^ 2).zero_mem)

/-- Replacing a list of equations by polynomial linear combinations
acts on conormal relations by the evaluated coefficient matrix. -/
theorem chartConormal_columnSubstitution_iff {R E I J : Type*}
    [CommRing R] [CommRing E] [Fintype I] [Fintype J]
    (Q : Ideal R) (e : R ⧸ Q ≃+* E) (p : I → Q) (f : J → Q)
    (C : Matrix I J R) (hC : ∀ j, (f j : R) = ∑ i, C i j * (p i : R))
    (u : J → E) :
    u ∈ chartConormalSubmodule Q e f ↔
      (C.map (e.toRingHom.comp (Ideal.Quotient.mk Q)) *ᵥ u) ∈ chartConormalSubmodule Q e p := by
  classical
  let φ := e.toRingHom.comp (Ideal.Quotient.mk Q)
  have hsur : Function.Surjective φ := e.surjective.comp Ideal.Quotient.mk_surjective
  choose a ha using fun j => hsur (u j)
  have ha' : φ ∘ a = u := funext ha
  have hc : (C.map φ *ᵥ u) = φ ∘ (C *ᵥ a) := by
    rw [← ha']
    funext i
    exact (RingHom.map_mulVec φ C a i).symm
  change u ∈ chartConormalSubmodule Q e f ↔ (C.map φ *ᵥ u) ∈ chartConormalSubmodule Q e p
  rw [hc, ← ha']
  refine (chartConormalSubmodule_mem_iff_mk Q e f a).trans ?_
  apply Iff.trans _ (chartConormalSubmodule_mem_iff_mk Q e p (C *ᵥ a)).symm
  have hprod : (∑ j, a j * (f j : R)) = ∑ i, (C *ᵥ a) i * (p i : R) := by
    simp only [hC, Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [hprod]

theorem sectionMatrix_map {R S : Type*} [CommRing R] [CommRing S] {b : ℕ}
    (φ : R →+* S) (B : Matrix (Fin (b + 3)) (Fin (b + 3)) R)
    (A : Matrix (Fin b) (Fin (b + 3)) R) :
    (sectionMatrix B A).map φ = sectionMatrix (B.map φ) (A.map φ) := by
  ext i j
  simp only [sectionMatrix, Matrix.map_apply, Matrix.submatrix_apply]
  cases sectionIndex b i <;> cases sectionIndex b j <;>
    simp [fromBlocks, Matrix.map_apply, transpose_apply]

end FrobergFour.Mixed.RankThree

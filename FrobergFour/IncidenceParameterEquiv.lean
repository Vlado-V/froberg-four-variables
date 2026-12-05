module

public import FrobergFour.IncidenceReindex
public import Mathlib.Algebra.MvPolynomial.Equiv

/- Reused from the earlier equal-degree Fröberg development by Vlado Vojdanovski. -/

@[expose] public section

/-!
The signed parameter repartition is an actual polynomial-ring isomorphism.

The earlier independence proof needed only injectivity of the upper-entry
reindexing. Here we prove surjectivity as well, so coefficient and quotient
localizations can be transported through the full coordinate change.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace FrobergFour.Incidence.GenericRank

theorem blockEndpoints_surjective (r s : ℕ) (u v : Fin (r+s)) (huv : u < v) :
    ∃ p : EntryIndex r s, blockEndpoints r s p = (u, v) := by
  cases hu : finSumFinEquiv.symm u with
  | inl i =>
    have hi : finSumFinEquiv (Sum.inl i) = u := by
      rw [← hu, Equiv.apply_symm_apply]
    cases hv : finSumFinEquiv.symm v with
    | inl j =>
      have hj : finSumFinEquiv (Sum.inl j) = v := by
        rw [← hv, Equiv.apply_symm_apply]
      have hij : i < j := by
        rw [← hi, ← hj] at huv
        exact huv
      refine ⟨Sum.inl (Sum.inl ⟨(i, j), hij⟩), ?_⟩
      exact Prod.ext hi hj
    | inr j =>
      have hj : finSumFinEquiv (Sum.inr j) = v := by
        rw [← hv, Equiv.apply_symm_apply]
      exact ⟨Sum.inl (Sum.inr (i, j)), Prod.ext hi hj⟩
  | inr i =>
    have hi : finSumFinEquiv (Sum.inr i) = u := by
      rw [← hu, Equiv.apply_symm_apply]
    cases hv : finSumFinEquiv.symm v with
    | inl j =>
      have hj : finSumFinEquiv (Sum.inl j) = v := by
        rw [← hv, Equiv.apply_symm_apply]
      rw [← hi, ← hj] at huv
      simp only [finSumFinEquiv_apply_right, finSumFinEquiv_apply_left, Fin.lt_def,
        Fin.val_natAdd, Fin.val_castAdd] at huv
      have hjbound := j.isLt
      omega
    | inr j =>
      have hj : finSumFinEquiv (Sum.inr j) = v := by
        rw [← hv, Equiv.apply_symm_apply]
      have hij : i < j := by
        rw [← hi, ← hj] at huv
        simpa only [finSumFinEquiv_apply_right, Fin.lt_def, Fin.val_natAdd,
          Nat.add_lt_add_iff_left] using huv
      exact ⟨Sum.inr ⟨(i, j), hij⟩, Prod.ext hi hj⟩

theorem globalUpper_surjective {r s n : ℕ} (e : Fin (r+s) ≃ Fin n) :
    Function.Surjective (globalUpper e) := by
  intro p
  have hne : e.symm p.val.1 ≠ e.symm p.val.2 :=
    e.symm.injective.ne (ne_of_lt p.property)
  rcases lt_trichotomy (e.symm p.val.1) (e.symm p.val.2) with hlt | heq | hgt
  · obtain ⟨b, hb⟩ := blockEndpoints_surjective r s _ _ hlt
    refine ⟨b, ?_⟩
    apply Subtype.ext
    simp only [globalUpper, hb, Equiv.apply_symm_apply,
      sortedUpper, p.property, dite_true]
  · exact (hne heq).elim
  · obtain ⟨b, hb⟩ := blockEndpoints_surjective r s _ _ hgt
    refine ⟨b, ?_⟩
    apply Subtype.ext
    simp only [globalUpper, hb, Equiv.apply_symm_apply,
      sortedUpper, not_lt_of_gt p.property, dite_false]

/-- Every independent upper entry occurs exactly once in a block partition. -/
def globalUpperEquiv {r s n : ℕ} (e : Fin (r+s) ≃ Fin n) : EntryIndex r s ≃ Upper n :=
  Equiv.ofBijective (globalUpper e) ⟨globalUpper_injective e, globalUpper_surjective e⟩

def parameterEquiv {r s n : ℕ} (e : Fin (r+s) ≃ Fin n) :
    Parameter r s ≃ (Upper n × Fin 4) :=
  Equiv.prodCongr (globalUpperEquiv e) (Equiv.refl _)

/-- Repartitioning all four coefficients per entry is a signed polynomial
coordinate isomorphism, not just a map of algebraically independent sets. -/
def repartitionPolynomialEquiv (k : Type*) [CommRing k] {r s n : ℕ}
    (e : Fin (r+s) ≃ Fin n) :
    MvPolynomial (Parameter r s) k ≃ₐ[k] MvPolynomial (Upper n × Fin 4) k :=
  (Incidence.signCoordinates (fun p : Parameter r s => repartitionSign e p.1)).trans
    (MvPolynomial.renameEquiv k (parameterEquiv e))

@[simp] theorem repartitionPolynomialEquiv_X (k : Type*) [CommRing k] {r s n : ℕ}
    (e : Fin (r+s) ≃ Fin n) (p : Parameter r s) :
    repartitionPolynomialEquiv k e (MvPolynomial.X p) =
      repartitionCoefficients (fun q => (MvPolynomial.X q : MvPolynomial (Upper n × Fin 4) k)) e p := by
  rcases p with ⟨p, t⟩
  cases hs : repartitionSign e p <;>
    simp [repartitionPolynomialEquiv, Incidence.signCoordinates, repartitionCoefficients,
      hs, parameterEquiv, globalUpperEquiv]

end FrobergFour.Incidence.GenericRank

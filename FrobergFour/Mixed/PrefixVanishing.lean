module

public import FrobergFour.Mixed.GenericFibre
public import FrobergFour.Mixed.HighDegree
public import Mathlib.Algebra.Polynomial.Degree.Support
import Lean.Elab.Tactic.Omega

/-! The first-zero comparison obtained by adjoining a pure power in a new
variable to a tuple of forms in fewer variables. -/

@[expose] public section

noncomputable section

namespace FrobergFourMixed

open MvPolynomial

variable {K : Type*} [Field K] {n r s : ℕ}

def liftForms {d : Fin s → ℕ} (f : (i : Fin s) → Forms K n (d i)) (i : Fin s) :
    Forms K (n+1) (d i) :=
  ⟨rename Fin.succ (f i).val, (f i).property.rename_isHomogeneous⟩

private theorem rename_mem_liftForms {d : Fin s → ℕ}
    (f : (i : Fin s) → Forms K n (d i)) {p : Poly K n}
    (hp : p ∈ degreeIdeal K n d f) :
    rename Fin.succ p ∈ degreeIdeal K (n+1) d (liftForms f) := by
  have h : degreeIdeal K n d f ≤
      (degreeIdeal K (n+1) d (liftForms f)).comap (rename Fin.succ).toRingHom := by
    apply Ideal.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact Ideal.subset_span ⟨i, rfl⟩
  exact h hp

/-- If the old quotient is zero in degree \(b\), the lifted tuple augmented
by \(X_0^k\) vanishes in degree \(b+k-1\). -/
theorem hilbertFunction_liftForms_pow_zero
    {d : Fin s → ℕ} (f : (i : Fin s) → Forms K n (d i)) (b k : ℕ)
    (hb : hilbertFunction K n (degreeIdeal K n d f) b = 0) :
    hilbertFunction K (n+1)
      (degreeIdeal K (n+1) d (liftForms f) ⊔ Ideal.span {X 0 ^ k}) (b+k-1) = 0 := by
  let t := b+k-1
  let J := degreeIdeal K (n+1) d (liftForms f)
  let P := Ideal.span ({X 0 ^ k} : Set (Poly K (n+1)))
  let φ := finSuccEquiv K n
  have hconst (p : Poly K n) : φ (rename Fin.succ p) = Polynomial.C p := by
    have h : φ.toAlgHom.comp (rename Fin.succ) = Polynomial.CAlgHom := by
      apply MvPolynomial.algHom_ext
      intro i
      rw [AlgHom.comp_apply, rename_X]
      exact finSuccEquiv_X_succ (R := K) (j := i)
    exact DFunLike.congr_fun h p
  have hvar : φ (X 0) = Polynomial.X := finSuccEquiv_X_zero
  apply (hilbertFunction_eq_zero_iff _ _).mpr
  intro p
  let Q := φ p.val
  have hnat : Q.natDegree ≤ t := by
    by_cases hp : p.val = 0
    · simp [Q, hp]
    · change (finSuccEquiv K n p.val).natDegree ≤ t
      rw [natDegree_finSuccEquiv]
      exact (degreeOf_le_totalDegree p.val 0).trans_eq (p.property.totalDegree hp)
  have hrepr : p.val =
      ∑ i ∈ Q.support, rename Fin.succ (Q.coeff i) * X 0 ^ i := by
    apply φ.injective
    simp only [map_sum, map_mul, map_pow, hconst, hvar]
    exact Q.as_sum_support_C_mul_X_pow
  change p.val ∈ J ⊔ P
  rw [hrepr]
  apply Ideal.sum_mem
  intro i hi
  by_cases hki : k ≤ i
  · have hpow : (X 0 : Poly K (n+1)) ^ i ∈ P := by
      rw [← Nat.add_sub_of_le hki, pow_add]
      exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)
    exact Ideal.mul_mem_left _ _ ((le_sup_right : P ≤ J ⊔ P) hpow)
  · have hit : i ≤ t := (Polynomial.le_natDegree_of_mem_supp i hi).trans hnat
    have hbt : b ≤ t-i := by dsimp [t]; omega
    have hQ : (Q.coeff i).IsHomogeneous (t-i) :=
      p.property.finSuccEquiv_coeff_isHomogeneous i (t-i) (Nat.add_sub_of_le hit)
    have hzero := hilbertFunction_zero_of_le (degreeIdeal K n d f) hbt hb
    have hmem : Q.coeff i ∈ degreeIdeal K n d f :=
      (hilbertFunction_eq_zero_iff _ _).mp hzero ⟨Q.coeff i, hQ⟩
    exact Ideal.mul_mem_right _ _ ((le_sup_left : J ≤ J ⊔ P) (rename_mem_liftForms f hmem))

/-- The full generic list vanishes at the pure-power comparison degree for
any independently chosen prefix and an additional generator outside it. -/
theorem genericHilbertFunction_prefix_lift_pow_zero
    (D : Fin r → ℕ) (ι : Fin s ↪ Fin r) (j : Fin r) (hj : j ∉ Set.range ι)
    (b : ℕ)
    (hb : genericHilbertFunction n (fun i => D (ι i)) b = 0) :
    genericHilbertFunction (n+1) D (b+D j-1) = 0 := by
  classical
  let d : Fin s → ℕ := fun i => D (ι i)
  obtain ⟨P, hP, hopen⟩ := genericHilbertFunction_principal_open.{0} (n := n) d b
  obtain ⟨a, ha⟩ := exists_eval₂_rat_ne_zero (K := ℚ) hP
  let f := coefficientForms ℚ n d a
  have hzero := hilbertFunction_liftForms_pow_zero f b (D j) ((hopen ℚ a ha).trans hb)
  let u : Forms ℚ (n+1) (D j) :=
    ⟨X 0 ^ D j, by
      change ((X 0 : Poly ℚ (n+1)) ^ D j).IsHomogeneous (D j)
      simpa only [one_mul] using (isHomogeneous_X ℚ (0 : Fin (n+1))).pow (D j)⟩
  let g (i : Fin r) : Forms ℚ (n+1) (D i) :=
    if hi : i = j then formOfDegreeEq (congrArg D hi.symm) u
    else if hi' : i ∈ Set.range ι then
      formOfDegreeEq (congrArg D (Classical.choose_spec hi')) (liftForms f (Classical.choose hi'))
    else 0
  have hprefix (i : Fin s) : (g (ι i)).val = (liftForms f i).val := by
    have hne : ι i ≠ j := fun h => hj ⟨i, h⟩
    let hi : ι i ∈ Set.range ι := ⟨i, rfl⟩
    simp only [g, dite_eq_right hne, dite_eq_left hi]
    change (liftForms f (Classical.choose hi)).val = (liftForms f i).val
    rw [ι.injective (Classical.choose_spec hi)]
  have hlast : (g j).val = u.val := by simp [g, formOfDegreeEq]
  have hI : degreeIdeal ℚ (n+1) d (liftForms f) ⊔ Ideal.span {X 0 ^ D j} ≤
      degreeIdeal ℚ (n+1) D g := by
    apply sup_le
    · apply Ideal.span_le.mpr
      rintro _ ⟨i, rfl⟩
      exact Ideal.subset_span ⟨ι i, hprefix i⟩
    · rw [Ideal.span_singleton_le_iff_mem]
      exact Ideal.subset_span ⟨j, hlast⟩
  have hfull := (hilbertFunction_eq_zero_iff (degreeIdeal ℚ (n+1) D g) _).mpr
    (fun p => hI ((hilbertFunction_eq_zero_iff _ _).mp hzero p))
  exact Nat.eq_zero_of_le_zero ((genericHilbertFunction_le_tuple g _).trans_eq hfull)

end FrobergFourMixed

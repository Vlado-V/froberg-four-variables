module

public import FrobergFour.IncidenceGenericRank
public import Mathlib.Data.Sym.Sym2

/- Reused from the earlier equal-degree Fröberg development by Vlado Vojdanovski. -/

@[expose] public section

/-!
Coefficient independence under a principal-coordinate partition.

Reordering an alternating matrix permutes its independent upper entries
and changes some signs. The polynomial coordinate changes below prove
that this preserves coefficient independence; no genericity statement is
postulated after repartitioning.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace FrobergFour.Incidence

open MvPolynomial

/-- Negating an arbitrary subset of independent polynomial variables is
an involutive polynomial coordinate change. -/
def signCoordinates {k ι : Type*} [CommRing k] (sign : ι → Bool) :
    MvPolynomial ι k ≃ₐ[k] MvPolynomial ι k :=
  AlgEquiv.ofAlgHom (aeval fun i => if sign i then -X i else X i)
    (aeval fun i => if sign i then -X i else X i)
    (by ext i; cases h : sign i <;> simp [h])
    (by ext i; cases h : sign i <;> simp [h])

theorem independent_signed {k E ι : Type*} [CommRing k] [CommRing E] [Algebra k E]
    (v : ι → E) (hv : AlgebraicIndependent k v) (sign : ι → Bool) :
    AlgebraicIndependent k (fun i => if sign i then -v i else v i) := by
  apply algebraicIndependent_iff_injective_aeval.mpr
  have h : aeval (fun i => if sign i then -v i else v i) =
      (aeval v).comp (signCoordinates (k := k) sign).toAlgHom := by
    ext i
    cases hs : sign i <;> simp [signCoordinates, hs]
  rw [h]
  exact (algebraicIndependent_iff_injective_aeval.mp hv).comp
    (signCoordinates sign).injective

namespace GenericRank

/-- Endpoints of a block upper entry, before moving to numerical indices. -/
def blockEndpointsSum (r s : ℕ) : EntryIndex r s →
    (Fin r ⊕ Fin s) × (Fin r ⊕ Fin s)
  | Sum.inl (Sum.inl p) => (Sum.inl p.val.1, Sum.inl p.val.2)
  | Sum.inl (Sum.inr p) => (Sum.inl p.1, Sum.inr p.2)
  | Sum.inr p => (Sum.inr p.val.1, Sum.inr p.val.2)

theorem blockEndpointsSum_injective (r s : ℕ) :
    Function.Injective (blockEndpointsSum r s) := by
  intro i j hij
  rcases i with (i | i) | i <;> rcases j with (j | j) | j <;>
    simp [blockEndpointsSum] at hij
  · exact congrArg (fun p => Sum.inl (Sum.inl p)) (Subtype.ext (Prod.ext hij.1 hij.2))
  · exact congrArg (fun p => Sum.inl (Sum.inr p)) (Prod.ext hij.1 hij.2)
  · exact congrArg Sum.inr (Subtype.ext (Prod.ext hij.1 hij.2))

def blockEndpoints (r s : ℕ) (p : EntryIndex r s) : Fin (r+s) × Fin (r+s) :=
  Prod.map finSumFinEquiv finSumFinEquiv (blockEndpointsSum r s p)

theorem blockEndpoints_injective (r s : ℕ) : Function.Injective (blockEndpoints r s) := by
  intro i j h
  apply blockEndpointsSum_injective r s
  have hh := congrArg (Prod.map finSumFinEquiv.symm finSumFinEquiv.symm) h
  simpa only [blockEndpoints, Prod.map_map, Equiv.symm_comp_self, Prod.map_id, id_eq] using hh

theorem blockEndpoints_lt (r s : ℕ) (p : EntryIndex r s) :
    (blockEndpoints r s p).1 < (blockEndpoints r s p).2 := by
  rcases p with (p | p) | p
  · simp only [blockEndpoints, blockEndpointsSum, Prod.map_fst, Prod.map_snd,
      finSumFinEquiv_apply_left, Fin.lt_def, Fin.val_castAdd]
    exact p.property
  · have hi := p.1.isLt
    simp only [blockEndpoints, blockEndpointsSum, Prod.map_fst, Prod.map_snd,
      finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, Fin.lt_def,
      Fin.val_castAdd, Fin.val_natAdd]
    omega
  · simp only [blockEndpoints, blockEndpointsSum, Prod.map_fst, Prod.map_snd,
      finSumFinEquiv_apply_right, Fin.lt_def, Fin.val_natAdd]
    exact Nat.add_lt_add_left p.property r

/-- The globally ordered upper pair underlying a pair of distinct indices. -/
def sortedUpper {n : ℕ} (i j : Fin n) (hne : i ≠ j) : Upper n :=
  if h : i < j then ⟨(i, j), h⟩ else ⟨(j, i), by
    change j < i
    exact lt_of_le_of_ne (le_of_not_gt h) (Ne.symm hne)⟩

theorem sortedUpper_sym2 {n : ℕ} (i j : Fin n) (hne : i ≠ j) :
    s((sortedUpper i j hne).val.1, (sortedUpper i j hne).val.2) = s(i, j) := by
  unfold sortedUpper
  split_ifs <;> simp

/-- The upper-entry parameter selected after an arbitrary coordinate
permutation, with the orientation sign recorded separately. -/
def globalUpper {r s n : ℕ} (e : Fin (r+s) ≃ Fin n) (p : EntryIndex r s) : Upper n :=
  sortedUpper (e (blockEndpoints r s p).1) (e (blockEndpoints r s p).2)
    (e.injective.ne (ne_of_lt (blockEndpoints_lt r s p)))

theorem globalUpper_injective {r s n : ℕ} (e : Fin (r+s) ≃ Fin n) :
    Function.Injective (globalUpper e) := by
  intro i j hij
  have heq := congrArg (fun p : Upper n => s(p.val.1, p.val.2)) hij
  rw [globalUpper, sortedUpper_sym2, globalUpper, sortedUpper_sym2] at heq
  rcases Sym2.eq_iff.mp heq with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · exact blockEndpoints_injective r s (Prod.ext (e.injective h₁) (e.injective h₂))
  · have hi := blockEndpoints_lt r s i
    have hj := blockEndpoints_lt r s j
    rw [e.injective h₁, e.injective h₂] at hi
    exact (lt_asymm hi hj).elim

def repartitionSign {r s n : ℕ} (e : Fin (r+s) ≃ Fin n) (p : EntryIndex r s) : Bool :=
  decide (¬e (blockEndpoints r s p).1 < e (blockEndpoints r s p).2)

def repartitionCoefficients {E : Type*} [CommRing E] {r s n : ℕ}
    (a : Upper n × Fin 4 → E) (e : Fin (r+s) ≃ Fin n) : Parameter r s → E :=
  fun p => if repartitionSign e p.1 then -a (globalUpper e p.1, p.2)
    else a (globalUpper e p.1, p.2)

/-- Repartitioning the actual alternating coefficient family preserves
algebraic independence, including every sign change. -/
theorem repartitionCoefficients_independent {k E : Type*} [Field k] [Field E]
    [Algebra k E] {r s n : ℕ} (a : Upper n × Fin 4 → E)
    (ha : AlgebraicIndependent k a) (e : Fin (r+s) ≃ Fin n) :
    AlgebraicIndependent k (repartitionCoefficients a e) := by
  have hinj : Function.Injective (fun p : Parameter r s => (globalUpper e p.1, p.2)) := by
    intro p q hpq
    apply Prod.ext
    · exact globalUpper_injective e (congrArg Prod.fst hpq)
    · exact congrArg (fun z : Upper n × Fin 4 => z.2) hpq
  exact independent_signed (fun p : Parameter r s => a (globalUpper e p.1, p.2))
    (ha.comp _ hinj) (fun p => repartitionSign e p.1)

section Ring

variable {E : Type*} [CommRing E]

/-- The actual universal alternating matrix evaluated at an affine point. -/
def universalValue (n : ℕ) (a : Upper n × Fin 4 → E) (x : Fin 3 → E) :
    Matrix (Fin n) (Fin n) E :=
  alternatingFromUpper n (fun p => linearValue a x p)

theorem map_universalValue {F : Type*} [CommRing F] (f : E →+* F)
    (n : ℕ) (a : Upper n × Fin 4 → E) (x : Fin 3 → E) :
    (universalValue n a x).map f =
      universalValue n (fun p => f (a p)) (fun i => f (x i)) := by
  funext i j
  by_cases hij : i < j <;> by_cases hji : j < i <;>
    simp [universalValue, alternatingFromUpper, hij, hji, linearValue, linearTail]

theorem repartition_linearValue {r s n : ℕ} (a : Upper n × Fin 4 → E)
    (e : Fin (r+s) ≃ Fin n) (x : Fin 3 → E) (p : EntryIndex r s) :
    linearValue (repartitionCoefficients a e) x p =
      if repartitionSign e p then -linearValue a x (globalUpper e p)
      else linearValue a x (globalUpper e p) := by
  cases h : repartitionSign e p <;>
    simp [linearValue, linearTail, repartitionCoefficients, h, Finset.sum_neg_distrib,
      add_comm]

theorem universalValue_blockEndpoints {r s n : ℕ} (a : Upper n × Fin 4 → E)
    (e : Fin (r+s) ≃ Fin n) (x : Fin 3 → E) (p : EntryIndex r s) :
    universalValue n a x (e (blockEndpoints r s p).1) (e (blockEndpoints r s p).2) =
      linearValue (repartitionCoefficients a e) x p := by
  rw [repartition_linearValue]
  have hne : e (blockEndpoints r s p).1 ≠ e (blockEndpoints r s p).2 :=
    e.injective.ne (ne_of_lt (blockEndpoints_lt r s p))
  by_cases h : e (blockEndpoints r s p).1 < e (blockEndpoints r s p).2
  · simp [universalValue, alternatingFromUpper, globalUpper, sortedUpper,
      repartitionSign, h]
  · have hr : e (blockEndpoints r s p).2 < e (blockEndpoints r s p).1 :=
      lt_of_le_of_ne (le_of_not_gt h) (Ne.symm hne)
    simp [universalValue, alternatingFromUpper, globalUpper, sortedUpper,
      repartitionSign, h, hr]

/-- The coefficient permutation and signs recover the actual reindexed
matrix, rather than a merely isomorphic independent family. -/
theorem universalValue_repartition {r s n : ℕ} (a : Upper n × Fin 4 → E)
    (e : Fin (r+s) ≃ Fin n) (x : Fin 3 → E) :
    (universalValue n a x).submatrix (finSumFinEquiv.trans e) (finSumFinEquiv.trans e) =
      Matrix.fromBlocks (pivot r s (repartitionCoefficients a e) x)
        (offBlock r s (repartitionCoefficients a e) x)
        (-(offBlock r s (repartitionCoefficients a e) x).transpose)
        (residual r s (repartitionCoefficients a e) x) := by
  have hskew (i j : Fin n) : universalValue n a x i j = -universalValue n a x j i :=
    congrArg (fun M => M j i) (alternatingFromUpper_transpose n _)
  funext i j
  cases i with
  | inl i =>
    cases j with
    | inl j =>
      change universalValue n a x (e (finSumFinEquiv (Sum.inl i)))
        (e (finSumFinEquiv (Sum.inl j))) = pivot r s (repartitionCoefficients a e) x i j
      rcases lt_trichotomy i j with hij | rfl | hji
      · rw [pivot, alternatingFromUpper, dite_eq_left hij]
        exact universalValue_blockEndpoints a e x (Sum.inl (Sum.inl ⟨(i, j), hij⟩))
      · simp [universalValue, pivot, alternatingFromUpper]
      · rw [hskew]
        have h := universalValue_blockEndpoints a e x (Sum.inl (Sum.inl ⟨(j, i), hji⟩))
        change universalValue n a x (e (finSumFinEquiv (Sum.inl j)))
          (e (finSumFinEquiv (Sum.inl i))) = _ at h
        rw [h]
        simp [pivot, alternatingFromUpper, hji, not_lt_of_gt hji]
    | inr j =>
      exact universalValue_blockEndpoints a e x (Sum.inl (Sum.inr (i, j)))
  | inr i =>
    cases j with
    | inl j =>
      change universalValue n a x (e (finSumFinEquiv (Sum.inr i)))
        (e (finSumFinEquiv (Sum.inl j))) =
          -offBlock r s (repartitionCoefficients a e) x j i
      rw [hskew]
      exact congrArg Neg.neg (universalValue_blockEndpoints a e x (Sum.inl (Sum.inr (j, i))))
    | inr j =>
      change universalValue n a x (e (finSumFinEquiv (Sum.inr i)))
        (e (finSumFinEquiv (Sum.inr j))) = residual r s (repartitionCoefficients a e) x i j
      rcases lt_trichotomy i j with hij | rfl | hji
      · rw [residual, alternatingFromUpper, dite_eq_left hij]
        exact universalValue_blockEndpoints a e x (Sum.inr ⟨(i, j), hij⟩)
      · simp [universalValue, residual, alternatingFromUpper]
      · rw [hskew]
        have h := universalValue_blockEndpoints a e x (Sum.inr ⟨(j, i), hji⟩)
        change universalValue n a x (e (finSumFinEquiv (Sum.inr j)))
          (e (finSumFinEquiv (Sum.inr i))) = _ at h
        rw [h]
        simp [residual, alternatingFromUpper, hji, not_lt_of_gt hji]

end Ring

variable {E : Type*} [Field E]

/-- Lower-rank avoidance now applies to the original universal upper-entry
parameters after any principal-coordinate partition. -/
theorem universalValue_rank_gt_partition {k : Type*} [Field k] [Algebra k E]
    {r s n : ℕ} (a : Upper n × Fin 4 → E) (ha : AlgebraicIndependent k a)
    (e : Fin (r+s) ≃ Fin n) (x : Fin 3 → E) (q : Fin 5 ↪ Fin s)
    (hq : StrictMono q)
    [Invertible (pivot r s (repartitionCoefficients a e) x)] :
    r < (universalValue n a x).rank := by
  have h := no_rank_drop r s (repartitionCoefficients a e)
    (repartitionCoefficients_independent a ha e) x q hq
  rw [← universalValue_repartition a e x,
    Matrix.rank_submatrix _ (finSumFinEquiv.trans e) (finSumFinEquiv.trans e)] at h
  exact lt_of_not_ge h

end GenericRank
end FrobergFour.Incidence

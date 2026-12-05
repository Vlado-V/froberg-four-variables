module

public import FrobergFour.IncidenceTranscendence

/- Reused from the earlier equal-degree Fröberg development by Vlado Vojdanovski. -/

@[expose] public section

/-!
Lower-rank avoidance for an actual universal alternating block family.

All upper pivot entries, off-diagonal entries, and upper residual entries
have four independently indexed coefficients. The theorem below rules out
a Schur chart with at least five residual coordinates at any affine point.
It uses coefficient independence, not a geometric dimension hypothesis.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace FrobergFour.Incidence.GenericRank

open scoped BigOperators

abbrev Upper (r : ℕ) := {p : Fin r × Fin r // p.1 < p.2}
abbrev EntryIndex (r s : ℕ) := (Upper r ⊕ (Fin r × Fin s)) ⊕ Upper s
abbrev Parameter (r s : ℕ) := EntryIndex r s × Fin 4

section Ring

variable {E : Type*} [CommRing E]

/-- Evaluation of the three nonconstant terms on `x₃=1`. -/
def linearTail {ι : Type*} (a : ι × Fin 4 → E) (x : Fin 3 → E) (i : ι) : E :=
  ∑ t : Fin 3, a (i, t.castSucc) * x t

/-- Evaluation of a genuine universal four-coefficient linear entry. -/
def linearValue {ι : Type*} (a : ι × Fin 4 → E) (x : Fin 3 → E) (i : ι) : E :=
  a (i, 3) + linearTail a x i

/-- Fill an alternating matrix from its independent upper entries. -/
def alternatingFromUpper (r : ℕ) (v : Upper r → E) : Matrix (Fin r) (Fin r) E :=
  fun i j => if h : i < j then v ⟨(i, j), h⟩
    else if h : j < i then -v ⟨(j, i), h⟩ else 0

theorem alternatingFromUpper_transpose (r : ℕ) (v : Upper r → E) :
    (alternatingFromUpper r v).transpose = -alternatingFromUpper r v := by
  funext i j
  rcases lt_trichotomy i j with hij | rfl | hji
  · simp [alternatingFromUpper, hij, not_lt_of_gt hij]
  · simp [alternatingFromUpper]
  · simp [alternatingFromUpper, hji, not_lt_of_gt hji]

def pivot (r s : ℕ) (a : Parameter r s → E) (x : Fin 3 → E) :
    Matrix (Fin r) (Fin r) E :=
  alternatingFromUpper r (fun p => linearValue a x (Sum.inl (Sum.inl p)))

def offBlock (r s : ℕ) (a : Parameter r s → E) (x : Fin 3 → E) :
    Matrix (Fin r) (Fin s) E :=
  fun i j => linearValue a x (Sum.inl (Sum.inr (i, j)))

def residual (r s : ℕ) (a : Parameter r s → E) (x : Fin 3 → E) :
    Matrix (Fin s) (Fin s) E :=
  alternatingFromUpper s (fun p => linearValue a x (Sum.inr p))

/-- Four independent residual entries in one row, using five distinct
residual coordinates in their inherited order. -/
def selected (r s : ℕ) (q : Fin 5 ↪ Fin s) (hq : StrictMono q) : Fin 4 → Parameter r s :=
  fun i => (Sum.inr ⟨(q 0, q i.succ), hq (Fin.succ_pos i)⟩, 3)

theorem selected_injective (r s : ℕ) (q : Fin 5 ↪ Fin s) (hq : StrictMono q) :
    Function.Injective (selected r s q hq) := by
  intro i j hij
  have hp := congrArg (fun p : Parameter r s => p.1) hij
  have he := Sum.inr.inj hp
  have he' := congrArg (fun p : Upper s => p.val.2) he
  exact Fin.succ_injective _ (q.injective he')

end Ring

variable {k E : Type*} [Field k] [Field E] [Algebra k E]

/-- A universal alternating family cannot meet a rank chart whose residual
block has five or more coordinates. The statement holds in every field
containing its independent coefficient parameters. -/
theorem no_rank_drop (r s : ℕ) (a : Parameter r s → E)
    (ha : AlgebraicIndependent k a) (x : Fin 3 → E)
    (q : Fin 5 ↪ Fin s) (hq : StrictMono q)
    [Invertible (pivot r s a x)] :
    ¬ (Matrix.fromBlocks (pivot r s a x) (offBlock r s a x)
      (-(offBlock r s a x).transpose) (residual r s a x)).rank ≤ r := by
  let pick := selected r s q hq
  let F := IntermediateField.adjoin k (a '' (Set.range pick)ᶜ)
  let G := IntermediateField.adjoin F (Set.range x)
  have hpick : Function.Injective pick := selected_injective r s q hq
  have hAIset : AlgebraicIndependent F (fun i : Set.range pick => a i) :=
    independent_over_disjoint_coefficientField a ha disjoint_compl_left
  have hAI : AlgebraicIndependent F (fun i => a (pick i)) := by
    exact hAIset.comp (fun i => (⟨pick i, ⟨i, rfl⟩⟩ : Set.range pick))
      (fun i j h => hpick (congrArg Subtype.val h))
  have hcoef (p : Parameter r s) (hp : p ∉ Set.range pick) : a p ∈ G := by
    have hf : a p ∈ F := IntermediateField.subset_adjoin k _ ⟨p, hp, rfl⟩
    exact G.algebraMap_mem ⟨a p, hf⟩
  have hlow (i : EntryIndex r s) (t : Fin 3) : a (i, t.castSucc) ∈ G := by
    apply hcoef
    rintro ⟨j, hj⟩
    have ht := congrArg (fun p : Parameter r s => p.2) hj
    change (3 : Fin 4) = t.castSucc at ht
    have hv := congrArg Fin.val ht
    have hb := t.isLt
    simp only [Fin.val_castSucc] at hv
    omega
  have hx (t : Fin 3) : x t ∈ G :=
    IntermediateField.subset_adjoin F _ ⟨t, rfl⟩
  have htail (i : EntryIndex r s) : linearTail a x i ∈ G := by
    apply G.sum_mem
    intro t _
    exact G.mul_mem (hlow i t) (hx t)
  have hpivotEntry (p : Upper r) (t : Fin 4) :
      a (Sum.inl (Sum.inl p), t) ∈ G := by
    apply hcoef
    rintro ⟨j, hj⟩
    have h := congrArg (fun p : Parameter r s => p.1) hj
    simp [pick, selected] at h
  have hoffEntry (i : Fin r) (j : Fin s) (t : Fin 4) :
      a (Sum.inl (Sum.inr (i, j)), t) ∈ G := by
    apply hcoef
    rintro ⟨j', hj⟩
    have h := congrArg (fun p : Parameter r s => p.1) hj
    simp [pick, selected] at h
  have hA : ∀ i j, pivot r s a x i j ∈ G := by
    intro i j
    unfold pivot alternatingFromUpper
    split_ifs
    · exact G.add_mem (hpivotEntry _ _) (htail _)
    · exact G.neg_mem (G.add_mem (hpivotEntry _ _) (htail _))
    · exact G.zero_mem
  have hB : ∀ i j, offBlock r s a x i j ∈ G := by
    intro i j
    exact G.add_mem (hoffEntry i j 3) (htail _)
  have hD (i : Fin 4) :
      residual r s a x (q 0) (q i.succ) =
        a (pick i) + linearTail a x (pick i).1 := by
    unfold residual alternatingFromUpper
    rw [dite_eq_left (hq (Fin.succ_pos i))]
    rfl
  have h := no_rank_drop_of_four_independent_residual_coefficients
    (k := F) (fun i => a (pick i)) x hAI (pivot r s a x) (offBlock r s a x)
    (residual r s a x) (fun i => (q 0, q i.succ))
    (fun i => linearTail a x (pick i).1)
    (alternatingFromUpper_transpose _ _) hA hB (fun i => htail _) hD
  simpa only [Fintype.card_fin] using h

end FrobergFour.Incidence.GenericRank

module

public import FrobergFour.Mixed.ProjectedAugmentation
public import FrobergFour.Mixed.PfaffianPivotCoefficients
public import FrobergFour.Mixed.SignedPfaffianValue

/-! Independent coefficients for the homogeneous entries and the extra
columns of a weighted Pfaffian augmentation. -/

@[expose] public section

noncomputable section

namespace FrobergFourMixed

open MvPolynomial Matrix
open FrobergFour.Incidence.GenericRank
open scoped BigOperators

namespace PfaffianCoefficientFamily

variable {K L V I J : Type*} [Field K] [Field L] {n : ℕ}

/-- The first parameter block belongs to the independent skew entries.
The second belongs to the added columns on the projected rows. -/
abbrev Parameter (n : ℕ) (d : V → ℕ) (e : I → J → ℕ) :=
  WeightedCoefficientIndex n d ⊕ (Σ i : I, Σ j : J, Sym (Fin n) (e i j))

def entryEmbedding (d : V → ℕ) (e : I → J → ℕ) :
    WeightedCoefficientIndex n d ↪ Parameter n d e :=
  Function.Embedding.inl

variable (K n)

def rawEntry (d : V → ℕ) (e : I → J → ℕ) (i : V) :
    MvPolynomial (Fin n) (MvPolynomial (Parameter n d e) K) :=
  ∑ s : Sym (Fin n) (d i), monomial (monomialExponent n (d i) s) (X (.inl ⟨i, s⟩))

def rawExtra (d : V → ℕ) (e : I → J → ℕ) :
    Matrix I J (MvPolynomial (Fin n) (MvPolynomial (Parameter n d e) K)) :=
  fun i j => ∑ s : Sym (Fin n) (e i j),
    monomial (monomialExponent n (e i j) s) (X (.inr ⟨i, j, s⟩))

variable {K n}

def specialization (d : V → ℕ) (e : I → J → ℕ)
    (u : (i : V) → Forms L n (d i)) (p : (i : I) → (j : J) → Forms L n (e i j)) :
    Parameter n d e → L
  | .inl ⟨i, s⟩ => (formsBasis L n (d i)).equivFun (u i) s
  | .inr ⟨i, j, s⟩ => (formsBasis L n (e i j)).equivFun (p i j) s

private theorem sum_form_coeff (a : ℕ) (p : Forms L n a) :
    (∑ s : Sym (Fin n) a,
      monomial (monomialExponent n a s) ((formsBasis L n a).equivFun p s)) = p.val := by
  have h := congrArg (Forms L n a).subtype ((formsBasis L n a).sum_equivFun p)
  rw [map_sum] at h
  simp only [map_smul, Submodule.subtype_apply, formsBasis_val, smul_monomial, smul_eq_mul,
    mul_one] at h
  exact h

@[simp] theorem rawEntry_specialize (d : V → ℕ) (e : I → J → ℕ) (f : K →+* L)
    (u : (i : V) → Forms L n (d i)) (p : (i : I) → (j : J) → Forms L n (e i j)) (i : V) :
    MvPolynomial.map (eval₂Hom f (specialization d e u p)) (rawEntry K n d e i) = (u i).val := by
  simpa only [rawEntry, map_sum, map_monomial, eval₂Hom_X', specialization] using
    sum_form_coeff (d i) (u i)

@[simp] theorem rawExtra_specialize (d : V → ℕ) (e : I → J → ℕ) (f : K →+* L)
    (u : (i : V) → Forms L n (d i)) (p : (i : I) → (j : J) → Forms L n (e i j)) (i : I) (j : J) :
    MvPolynomial.map (eval₂Hom f (specialization d e u p)) (rawExtra K n d e i j) = (p i j).val := by
  simpa only [rawExtra, map_sum, map_monomial, eval₂Hom_X', specialization] using
    sum_form_coeff (e i j) (p i j)

theorem rawEntry_map_homogeneous (d : V → ℕ) (e : I → J → ℕ)
    {R : Type*} [CommRing R] (f : MvPolynomial (Parameter n d e) K →+* R) (i : V) :
    (MvPolynomial.map f (rawEntry K n d e i)).IsHomogeneous (d i) := by
  rw [rawEntry, map_sum]
  apply IsHomogeneous.sum
  intro s _
  rw [map_monomial]
  exact isHomogeneous_monomial _ ((Sym.equivNatSum (Fin n) (d i) s).property)

theorem rawExtra_map_homogeneous (d : V → ℕ) (e : I → J → ℕ)
    {R : Type*} [CommRing R] (f : MvPolynomial (Parameter n d e) K →+* R) (i : I) (j : J) :
    (MvPolynomial.map f (rawExtra K n d e i j)).IsHomogeneous (e i j) := by
  rw [rawExtra, map_sum]
  apply IsHomogeneous.sum
  intro s _
  rw [map_monomial]
  exact isHomogeneous_monomial _ ((Sym.equivNatSum (Fin n) (e i j) s).property)

variable (K n)

/-- The full alternating pattern with independent coefficients in the upper entries. -/
def rawFull {r : ℕ} (d : Upper r → ℕ) (e : I → J → ℕ) :=
  alternatingFromUpper r (rawEntry K n d e)

/-- The signed alternating pattern has no variables in the zero block. -/
def rawSigned {h : ℕ} (d : SignedValueIndex h → ℕ) (e : I → J → ℕ) :=
  signedMatrix h (rawEntry K n d e)

variable {K n}

theorem rawFull_map {r : ℕ} {R : Type*} [CommRing R]
    (d : Upper r → ℕ) (e : I → J → ℕ)
    (f : MvPolynomial (Parameter n d e) K →+* R) :
    (rawFull K n d e).map (MvPolynomial.map f) =
      alternatingFromUpper r (fun i => MvPolynomial.map f (rawEntry K n d e i)) :=
  map_alternatingFromUpper _ _ _

theorem rawSigned_map {h : ℕ} {R : Type*} [CommRing R]
    (d : SignedValueIndex h → ℕ) (e : I → J → ℕ)
    (f : MvPolynomial (Parameter n d e) K →+* R) :
    (rawSigned K n d e).map (MvPolynomial.map f) =
      signedMatrix h (fun i => MvPolynomial.map f (rawEntry K n d e i)) :=
  map_signedMatrix _ _ _

theorem rawFull_map_specialize {r : ℕ} (d : Upper r → ℕ) (e : I → J → ℕ)
    (f : K →+* L) (u : (i : Upper r) → Forms L n (d i))
    (p : (i : I) → (j : J) → Forms L n (e i j)) :
    (rawFull K n d e).map (MvPolynomial.map (eval₂Hom f (specialization d e u p))) =
      alternatingFromUpper r (fun i => (u i).val) := by
  rw [rawFull_map]
  simp only [rawEntry_specialize]

theorem rawSigned_map_specialize {h : ℕ} (d : SignedValueIndex h → ℕ) (e : I → J → ℕ)
    (f : K →+* L) (u : (i : SignedValueIndex h) → Forms L n (d i))
    (p : (i : I) → (j : J) → Forms L n (e i j)) :
    (rawSigned K n d e).map (MvPolynomial.map (eval₂Hom f (specialization d e u p))) =
      signedMatrix h (fun i => (u i).val) := by
  rw [rawSigned_map]
  simp only [rawEntry_specialize]

theorem rawExtra_map_specialize (d : V → ℕ) (e : I → J → ℕ)
    (f : K →+* L) (u : (i : V) → Forms L n (d i))
    (p : (i : I) → (j : J) → Forms L n (e i j)) :
    (rawExtra K n d e).map (MvPolynomial.map (eval₂Hom f (specialization d e u p))) =
      fun i j => (p i j).val := by
  apply Matrix.ext
  intro i j
  exact rawExtra_specialize d e f u p i j

theorem full_hasShifts {r : ℕ} {F : Type*} [Field F]
    (a : Fin r → ℕ) (θ : ℕ) (ha : ∀ i j, i < j → a i + a j ≤ θ)
    (d : Upper r → ℕ) (hd : ∀ p, d p = θ - a p.val.1 - a p.val.2)
    (u : (i : Upper r) → Forms F n (d i)) :
    MatrixHasShifts (alternatingFromUpper r (fun i => (u i).val)) a (fun i => θ - a i) := by
  intro i j
  rcases lt_trichotomy i j with hij | rfl | hji
  · simp only [alternatingFromUpper, dite_eq_left hij, Multipliers,
      ite_eq_left (show a i ≤ θ - a j by have := ha i j hij; omega)]
    have he : d ⟨(i,j),hij⟩ = θ - a j - a i := (hd _).trans (by dsimp; omega)
    exact (congrArg (fun l => (u ⟨(i,j),hij⟩).val.IsHomogeneous l) he).mp (u _).property
  · simpa only [alternatingFromUpper, dite_eq_right (lt_irrefl i)] using
      (Submodule.zero_mem (Multipliers F n (a i) (θ - a i)))
  · simp only [alternatingFromUpper, dite_eq_right (not_lt_of_gt hji), dite_eq_left hji, Multipliers,
      ite_eq_left (show a i ≤ θ - a j by have := ha j i hji; omega)]
    exact (congrArg (fun l => (-(u ⟨(j,i),hji⟩).val).IsHomogeneous l) (hd _)).mp
      ((show (u ⟨(j,i),hji⟩).val.IsHomogeneous _ from (u _).property).neg)

theorem rawExtra_hasShifts {F : Type*} [Field F]
    (d : V → ℕ) (a : I → ℕ) (b : J → ℕ) (hab : ∀ i j, a i ≤ b j)
    (f : MvPolynomial (Parameter n d (fun i j => b j - a i)) K →+* F) :
    MatrixHasShifts ((rawExtra K n d (fun i j => b j - a i)).map (MvPolynomial.map f)) a b := by
  intro i j
  rw [Multipliers, ite_eq_left (hab i j)]
  exact rawExtra_map_homogeneous d (fun i j => b j - a i) f i j

theorem fromCols_map {A B : Type*} {J' : Type*}
    (M : Matrix I J A) (P : Matrix I J' A) (f : A → B) :
    (Matrix.fromCols M P).map f = Matrix.fromCols (M.map f) (P.map f) := by
  ext i j
  rcases j with j | j <;> rfl

variable [Fintype I] [Fintype J]

/-- The full projected rank of a degreewise augmentation is preserved in
any coefficient field containing its independent parameter ring. -/
theorem projectedSurjective_of_specialization
    {U F : Type*} [Fintype U] [Field F] [Infinite L]
    (ρ : I → U) (a b : U → ℕ) (φc : J → ℕ) (q : ℕ) (d : V → ℕ)
    (e : I → J → ℕ)
    (M : Matrix U U (MvPolynomial (Fin n) (MvPolynomial (Parameter n d e) K)))
    (f : K →+* L) (u : (i : V) → Forms L n (d i))
    (p : (i : I) → (j : J) → Forms L n (e i j))
    (φ : MvPolynomial (Parameter n d e) K →+* F) (hinj : Function.Injective φ)
    (hMs : MatrixHasShifts (M.map (MvPolynomial.map (eval₂Hom f (specialization d e u p)))) a b)
    (hMg : MatrixHasShifts (M.map (MvPolynomial.map φ)) a b)
    (hPs : MatrixHasShifts (fun i j => (p i j).val) (a ∘ ρ) φc)
    (hPg : MatrixHasShifts ((rawExtra K n d e).map (MvPolynomial.map φ)) (a ∘ ρ) φc)
    (hS : Function.Surjective (shiftedMatrixMap
      (Matrix.fromCols ((M.map (MvPolynomial.map
          (eval₂Hom f (specialization d e u p)))).submatrix ρ id)
        (fun i j => (p i j).val)) (a ∘ ρ) (Sum.elim b φc) q)) :
    Function.Surjective (shiftedMatrixMap
      (Matrix.fromCols ((M.map (MvPolynomial.map φ)).submatrix ρ id)
        ((rawExtra K n d e).map (MvPolynomial.map φ))) (a ∘ ρ) (Sum.elim b φc) q) := by
  let M' := Matrix.fromCols (M.submatrix ρ id) (rawExtra K n d e)
  have hse : M'.map (MvPolynomial.map (eval₂Hom f (specialization d e u p))) =
      Matrix.fromCols ((M.map (MvPolynomial.map (eval₂Hom f
        (specialization d e u p)))).submatrix ρ id) (fun i j => (p i j).val) := by
    rw [fromCols_map, rawExtra_map_specialize]
    rfl
  have hge : M'.map (MvPolynomial.map φ) =
      Matrix.fromCols ((M.map (MvPolynomial.map φ)).submatrix ρ id)
        ((rawExtra K n d e).map (MvPolynomial.map φ)) := fromCols_map _ _ _
  have hs : MatrixHasShifts (M'.map (MvPolynomial.map
      (eval₂Hom f (specialization d e u p)))) (a ∘ ρ) (Sum.elim b φc) := by
    rw [hse]
    exact matrixHasShifts_fromCols (fun i j => hMs (ρ i) j) hPs
  have hg : MatrixHasShifts (M'.map (MvPolynomial.map φ)) (a ∘ ρ) (Sum.elim b φc) := by
    rw [hge]
    exact matrixHasShifts_fromCols (fun i j => hMg (ρ i) j) hPg
  rw [← hge]
  exact shiftedSurjective_of_injective_coefficient_map M' _ _ q f
    (specialization d e u p) φ hinj hs hg (hse ▸ hS)

theorem projectedFull_surjective
    {r : ℕ} {F : Type*} [Field F] [Infinite L]
    (ρ : I → Fin r) (a : Fin r → ℕ) (θ : ℕ) (c : J → ℕ) (q : ℕ)
    (ha : ∀ i j, i < j → a i + a j ≤ θ)
    (hc : ∀ i j, a (ρ i) ≤ c j)
    (f : K →+* L)
    (u : (i : Upper r) → Forms L n (θ - a i.val.1 - a i.val.2))
    (p : (i : I) → (j : J) → Forms L n (c j - a (ρ i)))
    (φ : MvPolynomial (Parameter n (fun i : Upper r => θ - a i.val.1 - a i.val.2)
      (fun i j => c j - a (ρ i))) K →+* F) (hinj : Function.Injective φ)
    (hS : Function.Surjective (shiftedMatrixMap
      (Matrix.fromCols ((alternatingFromUpper r (fun i => (u i).val)).submatrix ρ id)
        (fun i j => (p i j).val)) (a ∘ ρ) (Sum.elim (fun i => θ - a i) c) q)) :
    Function.Surjective (shiftedMatrixMap (Matrix.fromCols
      (((rawFull K n (fun i : Upper r => θ - a i.val.1 - a i.val.2)
        (fun i j => c j - a (ρ i))).map (MvPolynomial.map φ)).submatrix ρ id)
      ((rawExtra K n (fun i : Upper r => θ - a i.val.1 - a i.val.2)
        (fun i j => c j - a (ρ i))).map (MvPolynomial.map φ)))
      (a ∘ ρ) (Sum.elim (fun i => θ - a i) c) q) := by
  let d (i : Upper r) := θ - a i.val.1 - a i.val.2
  let e (i : I) (j : J) := c j - a (ρ i)
  let M := rawFull K n d e
  have hMs : MatrixHasShifts (M.map (MvPolynomial.map (eval₂Hom f (specialization d e u p))))
      a (fun i => θ - a i) := by
    rw [show M = rawFull K n d e from rfl, rawFull_map_specialize]
    exact full_hasShifts a θ ha d (fun _ => rfl) u
  have hMg : MatrixHasShifts (M.map (MvPolynomial.map φ)) a (fun i => θ - a i) := by
    rw [show M = rawFull K n d e from rfl, rawFull_map]
    exact full_hasShifts a θ ha d (fun _ => rfl)
      (fun i => ⟨_, rawEntry_map_homogeneous d e φ i⟩)
  have hPs : MatrixHasShifts (fun i j => (p i j).val) (a ∘ ρ) c := by
    intro i j
    simpa only [Multipliers, Function.comp_apply, ite_eq_left (hc i j)] using (p i j).property
  apply projectedSurjective_of_specialization ρ a (fun i => θ - a i) c q d e M f u p φ hinj
    hMs hMg hPs (rawExtra_hasShifts d (a ∘ ρ) c hc φ)
  rw [show M = rawFull K n d e from rfl, rawFull_map_specialize]
  exact hS

end PfaffianCoefficientFamily

end FrobergFourMixed

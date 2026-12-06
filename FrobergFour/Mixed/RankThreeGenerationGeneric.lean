module

public import FrobergFour.Mixed.RankThreeGenerationColumns
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import FrobergFour.Mixed.ProjectedAugmentation

/-! The projected linear relations and added forms use distinct parameters
of the original rectangular matrix and of the independent replacement matrix. -/

@[expose] public section

noncomputable section

namespace FrobergFourMixed.RankThree

open Matrix MvPolynomial
open scoped BigOperators

variable {ι L T V : Type*}

/-- Coefficients of the rectangular presentation and the replacement matrix. -/
abbrev AuxiliaryParameters (a : V → ℕ) (w : T → ℕ) (ι : Type*) (L : Type*) :=
  CrossBlock.CrossCoeffIndex 4 (fun _ : L => 0) a ⊕
    CrossBlock.CrossCoeffIndex 4 (fun _ : ι => 0) w

def columnMonomials {x y : ℕ} (h : x = y) :
    MultiplierMonomial 4 0 x ≃ MultiplierMonomial 4 0 y :=
  Equiv.cast (congrArg (MultiplierMonomial 4 0) h)

private theorem columnMonomials_exponent {x y : ℕ} (h : x = y) (m : MultiplierMonomial 4 0 x) :
    monomialExponent 4 (y - 0) (columnMonomials h m).val = monomialExponent 4 (x - 0) m.val := by
  subst y
  rfl

def auxiliaryParameter (a : V → ℕ) (w : T → ℕ) (aux : ι ↪ V)
    (haux : ∀ i, a (aux i) = 1) :
    CrossBlock.CrossCoeffIndex 4 (fun _ : ι => 0) (Sum.elim (fun _ : L => 1) w) →
      AuxiliaryParameters a w ι L
  | ⟨(i, .inl j), m⟩ => .inl ⟨(j, aux i), columnMonomials (haux i).symm m⟩
  | ⟨(i, .inr j), m⟩ => .inr ⟨(i, j), m⟩

/-- Taking the transposed auxiliary part of the defining matrix identifies
each coefficient with one distinct original matrix parameter. -/
def auxiliaryParametersEmbedding (a : V → ℕ) (w : T → ℕ) (aux : ι ↪ V)
    (haux : ∀ i, a (aux i) = 1) :
    CrossBlock.CrossCoeffIndex 4 (fun _ : ι => 0) (Sum.elim (fun _ : L => 1) w) ↪
      AuxiliaryParameters a w ι L where
  toFun := auxiliaryParameter a w aux haux
  inj' := by
    rintro ⟨⟨i, j⟩, m⟩ ⟨⟨i', j'⟩, m'⟩ h
    cases j with
    | inl j =>
      cases j' with
      | inr j' => cases h
      | inl j' =>
        have he : (⟨(j, aux i), columnMonomials (haux i).symm m⟩ :
            CrossBlock.CrossCoeffIndex 4 (fun _ : L => 0) a) =
              ⟨(j', aux i'), columnMonomials (haux i').symm m'⟩ := Sum.inl.inj h
        have hi : i = i' := aux.injective (congrArg (fun x => x.1.2) he)
        have hj : j = j' := congrArg (fun x => x.1.1) he
        subst i'
        subst j'
        have hm := eq_of_heq (Sigma.ext_iff.mp he).2
        rw [(columnMonomials (haux i).symm).injective hm]
    | inr j =>
      cases j' with
      | inl j' => cases h
      | inr j' =>
        have he : (⟨(i, j), m⟩ : CrossBlock.CrossCoeffIndex 4 (fun _ : ι => 0) w) =
          ⟨(i', j'), m'⟩ := Sum.inr.inj h
        cases he
        rfl

variable {σ : Type*}

/-- The generic auxiliary block is the transpose restriction of the original
matrix together with the independent replacement columns. -/
theorem embeddedAuxiliaryMatrix_eq (a : V → ℕ) (w : T → ℕ) (aux : ι ↪ V)
    (haux : ∀ i, a (aux i) = 1) (e : AuxiliaryParameters a w ι L ↪ σ) :
    CrossBlock.embeddedUniversalCross ((auxiliaryParametersEmbedding a w aux haux).trans e) =
      Matrix.fromCols
        ((CrossBlock.embeddedUniversalCross (v := 4) (a := fun _ : L => 0) (b := a)
          (Function.Embedding.inl.trans e)).transpose.submatrix aux id)
        (CrossBlock.embeddedUniversalCross (v := 4) (a := fun _ : ι => 0) (b := w)
          (Function.Embedding.inr.trans e)) := by
  classical
  apply Matrix.ext
  intro i j
  cases j with
  | inr j =>
    simp [CrossBlock.embeddedUniversalCross, CrossBlock.universalCross,
      auxiliaryParametersEmbedding, auxiliaryParameter]
    rfl
  | inl j =>
    simp only [CrossBlock.embeddedUniversalCross, Matrix.map_apply, Matrix.fromCols_apply_inl,
      Matrix.submatrix_apply, Matrix.transpose_apply, id_eq, CrossBlock.universalCross, map_sum,
      map_monomial, rename_X, RingHom.coe_coe, AlgHom.toRingHom_eq_coe]
    refine Fintype.sum_equiv (columnMonomials (haux i).symm) _ _ ?_
    intro m
    rw [columnMonomials_exponent]
    rfl

/-- The given selected columns of the combined generic presentation generate
the auxiliary coordinate space in their common cofactor degree. -/
theorem generic_auxiliary_columns_surjective {F J : Type*} [Field F] [Fintype ι]
    [Fintype J] [DecidableEq J] [Nonempty ι]
    (φ₀ : MvPolynomial σ ℚ →+* F) (hφ : Function.Injective φ₀)
    (a : V → ℕ) (w : T → ℕ) (aux : ι ↪ V)
    (haux : ∀ i, a (aux i) = 1) (e : AuxiliaryParameters a w ι L ↪ σ)
    (select : J ↪ L ⊕ T) (q : ℕ) (hcard : Fintype.card J = Fintype.card ι + 3)
    (hb : ∀ j, 1 ≤ Sum.elim (fun _ : L => 1) w (select j))
    (htotal : (∑ j, Sum.elim (fun _ : L => 1) w (select j)) ≤ q + 3) :
    let φ := MvPolynomial.map φ₀
    let A₂ := ((CrossBlock.embeddedUniversalCross (v := 4) (a := fun _ : L => 0) (b := a)
      (Function.Embedding.inl.trans e)).map φ).transpose.submatrix aux id
    let B := (CrossBlock.embeddedUniversalCross (v := 4) (a := fun _ : ι => 0) (b := w)
      (Function.Embedding.inr.trans e)).map φ
    let M := (Matrix.fromCols A₂ B).submatrix id select
    let b' := Sum.elim (fun _ : L => 1) w ∘ select
    MatrixHasShifts M (fun _ => 0) b' ∧
      Function.Surjective (shiftedMatrixMap M (fun _ => 0) b' q) := by
  intro φ A₂ B M b'
  let e' := (auxiliaryParametersEmbedding a w aux haux).trans e
  have hM : (CrossBlock.embeddedUniversalCross e').map φ = Matrix.fromCols A₂ B := by
    rw [show CrossBlock.embeddedUniversalCross e' = _ from
      embeddedAuxiliaryMatrix_eq a w aux haux e]
    apply Matrix.ext
    intro i j
    cases j <;> rfl
  refine ⟨?_, ?_⟩
  · intro i j
    change (Matrix.fromCols A₂ B) i (select j) ∈ Multipliers F 4 0 (b' j)
    rw [← hM]
    exact CrossBlock.embeddedUniversalCross_hasShifts e' _ i (select j)
  · let eS := (selectedColumnCoefficients (ι := ι) (Sum.elim (fun _ : L => 1) w) select).trans e'
    let U := CrossBlock.embeddedUniversalCross eS
    obtain ⟨W, hW, hS⟩ := rectangular_generates b' q hcard hb htotal
    obtain ⟨x, hx⟩ := CrossBlock.embeddedUniversalCross_specializes eS W hW
    have hS' : Function.Surjective
        (shiftedMatrixMap (U.map (MvPolynomial.map (eval₂Hom (algebraMap ℚ ℚ) x)))
          (fun _ => 0) b' q) := by
      rw [show U.map (MvPolynomial.map (eval₂Hom (algebraMap ℚ ℚ) x)) = W from hx]
      exact hS
    have hg := shiftedSurjective_of_injective_coefficient_map U (fun _ => 0) b' q
      (algebraMap ℚ ℚ) x φ₀ hφ
      (CrossBlock.embeddedUniversalCross_hasShifts eS _)
      (CrossBlock.embeddedUniversalCross_hasShifts eS _) hS'
    change Function.Surjective (shiftedMatrixMap (U.map φ) (fun _ => 0) b' q) at hg
    have hh : U.map φ = M := by
      rw [show U = (CrossBlock.embeddedUniversalCross e').submatrix id select from
        embeddedUniversalCross_select_columns (Sum.elim (fun _ : L => 1) w) select e']
      apply Matrix.ext
      intro i j
      exact congrFun (congrFun hM i) (select j)
    rwa [hh] at hg

/-- The normalized row shifts of the defining matrix can be given
as an identically zero function, without changing its coefficient index. -/
theorem generic_auxiliary_columns_surjective_of_zero_rows {F J : Type*} [Field F]
    [Fintype ι] [Fintype J] [DecidableEq J] [Nonempty ι]
    (φ₀ : MvPolynomial σ ℚ →+* F) (hφ : Function.Injective φ₀)
    (s : L → ℕ) (hs : ∀ j, s j = 0) (a : V → ℕ) (w : T → ℕ)
    (aux : ι ↪ V) (haux : ∀ i, a (aux i) = 1)
    (e : (CrossBlock.CrossCoeffIndex 4 s a ⊕
      CrossBlock.CrossCoeffIndex 4 (fun _ : ι => 0) w) ↪ σ)
    (select : J ↪ L ⊕ T) (q : ℕ) (hcard : Fintype.card J = Fintype.card ι + 3)
    (hb : ∀ j, 1 ≤ Sum.elim (fun _ : L => 1) w (select j))
    (htotal : (∑ j, Sum.elim (fun _ : L => 1) w (select j)) ≤ q + 3) :
    let φ := MvPolynomial.map φ₀
    let A₂ := ((CrossBlock.embeddedUniversalCross (v := 4) (a := s) (b := a)
      (Function.Embedding.inl.trans e)).map φ).transpose.submatrix aux id
    let B := (CrossBlock.embeddedUniversalCross (v := 4) (a := fun _ : ι => 0) (b := w)
      (Function.Embedding.inr.trans e)).map φ
    let M := (Matrix.fromCols A₂ B).submatrix id select
    let b' := Sum.elim (fun _ : L => 1) w ∘ select
    MatrixHasShifts M (fun _ => 0) b' ∧
      Function.Surjective (shiftedMatrixMap M (fun _ => 0) b' q) := by
  have he : s = fun _ => 0 := funext hs
  subst s
  exact generic_auxiliary_columns_surjective φ₀ hφ a w aux haux e select q hcard hb htotal

end FrobergFourMixed.RankThree

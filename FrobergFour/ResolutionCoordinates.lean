module

public import FrobergFour.ResolutionSquare
public import Mathlib.Data.Sym.Card
public import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.Tactic

/-! # Free coordinates for the terms of the square complex -/

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace FrobergFour.Resolution

open Matrix
open scoped Matrix

variable (R : Type*) [CommRing R]

def skewMatrices (n : ℕ) : Submodule R (Matrix (Fin n) (Fin n) R) where
  carrier := {A | Aᵀ = -A}
  zero_mem' := by simp
  add_mem' := by
    intro A B hA hB
    change Aᵀ = -A at hA
    change Bᵀ = -B at hB
    change (A+B)ᵀ = -(A+B)
    rw [transpose_add, hA, hB]
    module
  smul_mem' := by
    intro r A hA
    change Aᵀ = -A at hA
    change (r • A)ᵀ = -(r • A)
    rw [transpose_smul, hA, smul_neg]

def symmetricMatrices (n : ℕ) : Submodule R (Matrix (Fin n) (Fin n) R) where
  carrier := {A | Aᵀ = A}
  zero_mem' := by simp
  add_mem' := by
    intro A B hA hB
    change Aᵀ = A at hA
    change Bᵀ = B at hB
    change (A+B)ᵀ = A+B
    rw [transpose_add, hA, hB]
  smul_mem' := by
    intro r A hA
    change Aᵀ = A at hA
    change (r • A)ᵀ = r • A
    rw [transpose_smul, hA]

abbrev SkewIndex (n : ℕ) := {ij : Fin n × Fin n // ij.1 < ij.2}
abbrev SymmetricIndex (n : ℕ) := {ij : Fin n × Fin n // ij.1 ≤ ij.2}

variable {R}

def skewMatrix {n : ℕ} (a : SkewIndex n → R) : Matrix (Fin n) (Fin n) R :=
  fun i j => if hij : i < j then a ⟨(i,j), hij⟩
    else if hji : j < i then -a ⟨(j,i), hji⟩ else 0

theorem skewMatrix_skew {n : ℕ} (a : SkewIndex n → R) :
    (skewMatrix a)ᵀ = -skewMatrix a := by
  ext i j
  rcases lt_trichotomy i j with h | rfl | h
  · simp [skewMatrix, h, not_lt_of_ge h.le]
  · simp [skewMatrix]
  · simp [skewMatrix, h, not_lt_of_ge h.le]

def skewAssembly (n : ℕ) : (SkewIndex n → R) →ₗ[R] skewMatrices R n where
  toFun a := ⟨skewMatrix a, skewMatrix_skew a⟩
  map_add' a b := by
    apply Subtype.ext
    ext i j
    change skewMatrix (a+b) i j = skewMatrix a i j + skewMatrix b i j
    by_cases hij : i < j <;> by_cases hji : j < i <;> simp [skewMatrix, hij, hji, add_comm]
  map_smul' r a := by
    apply Subtype.ext
    ext i j
    change skewMatrix (r • a) i j = r • skewMatrix a i j
    by_cases hij : i < j <;> by_cases hji : j < i <;> simp [skewMatrix, hij, hji]

theorem skew_diagonal_zero {n : ℕ} (A : skewMatrices R n)
    (c : R) (hc : c + c = 1) (i : Fin n) : (A : Matrix _ _ R) i i = 0 := by
  have hh : (A : Matrix _ _ R) i i = -(A : Matrix _ _ R) i i :=
    congrFun (congrFun A.property i) i
  have hh' : (A : Matrix _ _ R) i i + (A : Matrix _ _ R) i i = 0 :=
    eq_neg_iff_add_eq_zero.mp hh
  calc
    (A : Matrix _ _ R) i i = (c + c) * (A : Matrix _ _ R) i i := by rw [hc, one_mul]
    _ = c * ((A : Matrix _ _ R) i i + (A : Matrix _ _ R) i i) := by ring
    _ = 0 := by rw [hh', mul_zero]

def skewCoordinates (n : ℕ) (c : R) (hc : c + c = 1) :
    skewMatrices R n ≃ₗ[R] (SkewIndex n → R) where
  toFun A ij := (A : Matrix _ _ R) ij.val.1 ij.val.2
  invFun := skewAssembly n
  left_inv A := by
    apply Subtype.ext
    ext i j
    rcases lt_trichotomy i j with hij | rfl | hji
    · simp [skewAssembly, skewMatrix, hij]
    · simpa [skewAssembly, skewMatrix] using (skew_diagonal_zero A c hc i).symm
    · have hs : (A : Matrix _ _ R) j i = -(A : Matrix _ _ R) i j :=
        congrFun (congrFun A.property i) j
      simp [skewAssembly, skewMatrix, hji, not_lt_of_ge hji.le, hs]
  right_inv a := by funext ij; simp [skewAssembly, skewMatrix, ij.property]
  map_add' A B := rfl
  map_smul' r A := rfl

def symmetricMatrix {n : ℕ} (a : SymmetricIndex n → R) : Matrix (Fin n) (Fin n) R :=
  fun i j => if hij : i ≤ j then a ⟨(i,j), hij⟩ else a ⟨(j,i), (lt_of_not_ge hij).le⟩

omit [CommRing R] in
theorem symmetricMatrix_symmetric {n : ℕ} (a : SymmetricIndex n → R) :
    (symmetricMatrix a)ᵀ = symmetricMatrix a := by
  ext i j
  rcases lt_trichotomy i j with h | rfl | h
  · simp [symmetricMatrix, h.le, not_le_of_gt h]
  · rfl
  · simp [symmetricMatrix, h.le, not_le_of_gt h]

def symmetricAssembly (n : ℕ) : (SymmetricIndex n → R) →ₗ[R] symmetricMatrices R n where
  toFun a := ⟨symmetricMatrix a, symmetricMatrix_symmetric a⟩
  map_add' a b := by
    apply Subtype.ext
    ext i j
    change symmetricMatrix (a+b) i j = symmetricMatrix a i j + symmetricMatrix b i j
    by_cases hij : i ≤ j <;> simp [symmetricMatrix, hij]
  map_smul' r a := by
    apply Subtype.ext
    ext i j
    change symmetricMatrix (r • a) i j = r • symmetricMatrix a i j
    by_cases hij : i ≤ j <;> simp [symmetricMatrix, hij]

def symmetricCoordinates (n : ℕ) :
    symmetricMatrices R n ≃ₗ[R] (SymmetricIndex n → R) where
  toFun A ij := (A : Matrix _ _ R) ij.val.1 ij.val.2
  invFun := symmetricAssembly n
  left_inv A := by
    apply Subtype.ext
    ext i j
    by_cases hij : i ≤ j
    · simp [symmetricAssembly, symmetricMatrix, hij]
    · have hs : (A : Matrix _ _ R) j i = (A : Matrix _ _ R) i j :=
        congrFun (congrFun A.property i) j
      simp [symmetricAssembly, symmetricMatrix, hij, hs]
  right_inv a := by funext ij; simp [symmetricAssembly, symmetricMatrix, ij.property]
  map_add' A B := rfl
  map_smul' r A := rfl

theorem skewMatrices_free (n : ℕ) (c : R) (hc : c + c = 1) :
    Module.Free R (skewMatrices R n) := Module.Free.of_equiv (skewCoordinates n c hc).symm

instance symmetricMatrices_free (n : ℕ) : Module.Free R (symmetricMatrices R n) :=
  Module.Free.of_equiv (symmetricCoordinates n).symm

variable (R)

def scalarMatrices (n : ℕ) : Submodule R (Matrix (Fin (n+1)) (Fin (n+1)) R) :=
  Submodule.span R {1}

abbrev ScalarQuotient (n : ℕ) :=
  Matrix (Fin (n+1)) (Fin (n+1)) R ⧸ scalarMatrices R n

abbrev ComplementIndex (n : ℕ) :=
  {ij : Fin (n+1) × Fin (n+1) // ij ≠ (0,0)}

variable {R}

def normalizeScalar (n : ℕ) :
    Matrix (Fin (n+1)) (Fin (n+1)) R →ₗ[R] Matrix (Fin (n+1)) (Fin (n+1)) R where
  toFun A := A - A 0 0 • 1
  map_add' A B := by simp [add_smul]; module
  map_smul' r A := by simp only [Matrix.smul_apply, smul_eq_mul, smul_sub, smul_smul]; rfl

@[simp] theorem normalizeScalar_apply (n : ℕ)
    (A : Matrix (Fin (n+1)) (Fin (n+1)) R) : normalizeScalar n A = A - A 0 0 • 1 := rfl

@[simp] theorem normalizeScalar_zero_zero (n : ℕ)
    (A : Matrix (Fin (n+1)) (Fin (n+1)) R) : normalizeScalar n A 0 0 = 0 := by
  simp [normalizeScalar]

def quotientRepresentative (n : ℕ) : ScalarQuotient R n →ₗ[R]
    Matrix (Fin (n+1)) (Fin (n+1)) R :=
  (scalarMatrices R n).liftQ (normalizeScalar n) <| by
    apply Submodule.span_le.mpr
    rintro _ rfl
    simp

@[simp] theorem quotientRepresentative_mk (n : ℕ)
    (A : Matrix (Fin (n+1)) (Fin (n+1)) R) :
    quotientRepresentative n ((scalarMatrices R n).mkQ A) = normalizeScalar n A := rfl

theorem quotient_mk_normalize (n : ℕ)
    (A : Matrix (Fin (n+1)) (Fin (n+1)) R) :
    (scalarMatrices R n).mkQ (normalizeScalar n A) = (scalarMatrices R n).mkQ A := by
  rw [normalizeScalar_apply, map_sub]
  have hh : (scalarMatrices R n).mkQ (A 0 0 • 1) = 0 := by
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
  rw [hh, sub_zero]

def complementMatrix {n : ℕ} (a : ComplementIndex n → R) :
    Matrix (Fin (n+1)) (Fin (n+1)) R :=
  fun i j => if hij : (i,j) ≠ (0,0) then a ⟨(i,j), hij⟩ else 0

@[simp] theorem complementMatrix_zero_zero {n : ℕ} (a : ComplementIndex n → R) :
    complementMatrix a 0 0 = 0 := by simp [complementMatrix]

theorem complementMatrix_extract {n : ℕ}
    (A : Matrix (Fin (n+1)) (Fin (n+1)) R) (hA : A 0 0 = 0) :
    complementMatrix (fun ij : ComplementIndex n => A ij.val.1 ij.val.2) = A := by
  ext i j
  by_cases hij : (i,j) = (0,0)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hij
    simp [complementMatrix, hA]
  · simp [complementMatrix, hij]

def scalarQuotientCoordinates (n : ℕ) : ScalarQuotient R n ≃ₗ[R] (ComplementIndex n → R) where
  toFun q ij := quotientRepresentative n q ij.val.1 ij.val.2
  invFun a := (scalarMatrices R n).mkQ (complementMatrix a)
  left_inv q := by
    induction q using Submodule.Quotient.induction_on with | _ A
    change (scalarMatrices R n).mkQ (complementMatrix (fun ij : ComplementIndex n =>
      normalizeScalar n A ij.val.1 ij.val.2)) = (scalarMatrices R n).mkQ A
    rw [complementMatrix_extract _ (normalizeScalar_zero_zero n A),
      quotient_mk_normalize]
  right_inv a := by
    funext ij
    change normalizeScalar n (complementMatrix a) ij.val.1 ij.val.2 = a ij
    simp [normalizeScalar_apply, complementMatrix, ij.property]
  map_add' q r := by funext ij; simp
  map_smul' r q := by funext ij; simp

instance scalarQuotient_free (n : ℕ) : Module.Free R (ScalarQuotient R n) :=
  Module.Free.of_equiv (scalarQuotientCoordinates n).symm

end FrobergFour.Resolution

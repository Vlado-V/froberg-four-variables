module

public import FrobergFour.Mixed.Statement
public import Mathlib.RingTheory.MvPolynomial.Ideal

/-! The quotient by powers of the coordinate variables and its graded
multiplication by powers of the sum of the variables. -/

@[expose] public section

noncomputable section

namespace FrobergFourMixed.MonomialCI

open MvPolynomial
open scoped BigOperators

variable (K : Type*) [Field K] {n : ℕ}

/-- The monomial complete-intersection ideal with exponent vector `d`. -/
def ideal (d : Fin n → ℕ) : Ideal (Poly K n) :=
  Ideal.span (Set.range fun i => (X i : Poly K n) ^ d i)

theorem mem_ideal {d : Fin n → ℕ} {f : Poly K n} :
    f ∈ ideal K d ↔ ∀ a ∈ f.support, ∃ i, d i ≤ a i := by
  classical
  have he : ((fun a : Fin n →₀ ℕ => monomial a (1 : K)) ''
      Set.range (fun i => Finsupp.single i (d i))) =
      (Set.range fun i => (X i : Poly K n) ^ d i) := by
    rw [← Set.range_comp]
    simp only [Function.comp_def, X_pow_eq_monomial]
  rw [ideal, ← he, mem_ideal_span_monomial_image]
  constructor
  · intro h a ha
    obtain ⟨_, ⟨i, rfl⟩, hia⟩ := h a ha
    exact ⟨i, Finsupp.single_le_iff.mp hia⟩
  · intro h a ha
    obtain ⟨i, hia⟩ := h a ha
    exact ⟨Finsupp.single i (d i), ⟨i, rfl⟩, Finsupp.single_le_iff.mpr hia⟩

abbrev Quotient (d : Fin n → ℕ) := Poly K n ⧸ ideal K d

abbrev DegreePiece (d : Fin n → ℕ) (t : ℕ) :=
  LinearMap.range (formToRingQuotient K n (ideal K d) t)

/-- The homogeneous component of the quotient projection. -/
def degreePieceMap (d : Fin n → ℕ) (t : ℕ) : Forms K n t →ₗ[K] DegreePiece K d t :=
  (formToRingQuotient K n (ideal K d) t).rangeRestrict

@[simp]
theorem degreePieceMap_apply (d : Fin n → ℕ) (t : ℕ) (p : Forms K n t) :
    (degreePieceMap K d t p).val = Ideal.Quotient.mk (ideal K d) p.val := rfl

theorem degreePieceMap_surjective (d : Fin n → ℕ) (t : ℕ) :
    Function.Surjective (degreePieceMap K d t) := by
  intro x
  obtain ⟨p, hp⟩ := x.property
  exact ⟨p, Subtype.ext hp⟩

/-- The socle degree when every coordinate exponent is positive. -/
def topDegree (d : Fin n → ℕ) : ℕ := ∑ i, (d i - 1)

/-- The linear form whose quotient multiplication will be Lefschetz. -/
def linearSum (n : ℕ) : Poly K n := ∑ i : Fin n, X i

theorem linearSum_homogeneous (n : ℕ) : (linearSum K n).IsHomogeneous 1 :=
  MvPolynomial.IsHomogeneous.sum _ _ 1 (fun i _ => isHomogeneous_X K i)

/-- Multiplication by the sum of the coordinate classes on the full quotient. -/
def raising (d : Fin n → ℕ) : Module.End K (Quotient K d) :=
  LinearMap.mulLeft K (Ideal.Quotient.mk (ideal K d) (linearSum K n))

@[simp]
theorem raising_mk (d : Fin n → ℕ) (f : Poly K n) :
    raising K d (Ideal.Quotient.mk (ideal K d) f) =
      Ideal.Quotient.mk (ideal K d) (linearSum K n * f) :=
  (map_mul _ _ _).symm

theorem raising_mem (d : Fin n → ℕ) (t : ℕ) (v : Quotient K d)
    (hv : v ∈ DegreePiece K d t) : raising K d v ∈ DegreePiece K d (t + 1) := by
  obtain ⟨f, hf⟩ := hv
  refine ⟨⟨linearSum K n * f.val, ?_⟩, ?_⟩
  · change (linearSum K n * f.val).IsHomogeneous (t + 1)
    simpa only [Nat.add_comm] using (linearSum_homogeneous K n).mul f.property
  · have hf' : Ideal.Quotient.mk (ideal K d) f.val = v := hf
    change Ideal.Quotient.mk (ideal K d) (linearSum K n * f.val) = raising K d v
    rw [← hf', raising_mk]

theorem raising_pow_mem (d : Fin n → ℕ) (t k : ℕ) (v : Quotient K d)
    (hv : v ∈ DegreePiece K d t) : (raising K d ^ k) v ∈ DegreePiece K d (t + k) := by
  induction k with
  | zero => simpa using hv
  | succ k ih =>
    simpa only [pow_succ', Module.End.mul_apply, Nat.add_assoc] using
      raising_mem K d (t + k) _ ih

theorem raising_pow_mk (d : Fin n → ℕ) (k : ℕ) (f : Poly K n) :
    (raising K d ^ k) (Ideal.Quotient.mk (ideal K d) f) =
      Ideal.Quotient.mk (ideal K d) (linearSum K n ^ k * f) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Module.End.mul_apply, ih, raising_mk, pow_succ', mul_assoc]

/-- Multiplication by a power of the sum of variables on the actual graded pieces. -/
def powerMap (d : Fin n → ℕ) (t k : ℕ) : DegreePiece K d t →ₗ[K] DegreePiece K d (t + k) where
  toFun v := ⟨(raising K d ^ k) v.val, raising_pow_mem K d t k v.val v.property⟩
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  map_smul' _ _ := Subtype.ext (map_smul _ _ _)

@[simp]
theorem powerMap_apply (d : Fin n → ℕ) (t k : ℕ) (v : DegreePiece K d t) :
    (powerMap K d t k v).val = (raising K d ^ k) v.val := rfl

@[simp]
theorem powerMap_mk (d : Fin n → ℕ) (t k : ℕ) (p : Forms K n t) :
    (powerMap K d t k (degreePieceMap K d t p)).val =
      Ideal.Quotient.mk (ideal K d) (linearSum K n ^ k * p.val) := by
  rw [powerMap_apply, degreePieceMap_apply, raising_pow_mk]

end FrobergFourMixed.MonomialCI

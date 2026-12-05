module

public import FrobergFour.Mixed.EarlyDerivationKernel
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Span.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Pi
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.RingTheory.Flat.Equalizer

/-!
# A generic linear combination of cokernel functionals

The parameter field is the actual rational function field `K(z)`. Partial
derivatives in the new variables recover the original family of functionals.
Derivations of `K` also extend to this field while fixing every new variable.
The proof is adapted from the earlier equal-degree Fröberg formalization.
-/

@[expose] public section

noncomputable section

namespace FrobergFour.GenericCovector

open Matrix

abbrev ParameterField (K : Type*) (ι : Type*) [CommRing K] :=
  FractionRing (MvPolynomial ι K)

variable (K : Type*) {ι β n : Type*} [Field K]

/-- The independent parameter `zᵢ` in the rational parameter field. -/
def coordinate (i : ι) : ParameterField K ι :=
  algebraMap (MvPolynomial ι K) (ParameterField K ι) (MvPolynomial.X i)

/-- Extension of the coordinates of a vector from `K` to `K(z)`. -/
def extendVector (v : β → K) : β → ParameterField K ι :=
  algebraMap K (ParameterField K ι) ∘ v

/-- The generic linear combination `Φ = ∑ᵢ zᵢ φᵢ`. -/
def covector [Fintype ι] (φ : ι → β → K) : β → ParameterField K ι :=
  ∑ i, coordinate K i • extendVector K (φ i)

/-- Partial differentiation with respect to a new parameter. -/
def parameterPartial (i : ι) :
    Derivation K (ParameterField K ι) (ParameterField K ι) :=
  coefficientPartialDerivation K (ParameterField K ι) i

@[simp]
theorem parameterPartial_coordinate [DecidableEq ι] (i j : ι) :
    parameterPartial K i (coordinate K j) = if i = j then 1 else 0 :=
  coefficientPartialDerivation_X K (ParameterField K ι) i j

/-- New-parameter differentiation recovers each extended functional exactly. -/
@[simp]
theorem parameterPartial_covector [Fintype ι] (φ : ι → β → K) (i : ι) :
    parameterPartial K i ∘ covector K φ = extendVector K (φ i) := by
  classical
  funext b
  simp only [Function.comp_apply, covector, Finset.sum_apply, Pi.smul_apply,
    extendVector, smul_eq_mul]
  simp only [map_sum, Derivation.leibniz, Derivation.map_algebraMap,
    smul_eq_mul, parameterPartial_coordinate]
  simp

/-- Hence the span of the new-parameter derivatives is precisely the scalar
extension of the span of the chosen family. -/
theorem span_parameterDerivatives [Fintype ι] (φ : ι → β → K) :
    Submodule.span (ParameterField K ι)
        (Set.range fun i => parameterPartial K i ∘ covector K φ) =
      Submodule.span (ParameterField K ι)
        (Set.range fun i => extendVector K (φ i)) := by
  simp

/-- A generic linear combination of left-kernel vectors stays in the
left kernel after extending the matrix entries to the parameter field. -/
theorem covector_vecMul_eq_zero [Fintype ι] [Fintype β]
    (A : Matrix β n K) (φ : ι → β → K) (hφ : ∀ i, φ i ᵥ* A = 0) :
    covector K φ ᵥ* A.map (algebraMap K (ParameterField K ι)) = 0 := by
  unfold covector
  change Matrix.vecMulLinear (A.map (algebraMap K (ParameterField K ι)))
    (∑ i, coordinate K i • extendVector K (φ i)) = 0
  rw [map_sum]
  apply Finset.sum_eq_zero
  intro i _
  change (coordinate K i • extendVector K (φ i)) ᵥ*
    A.map (algebraMap K (ParameterField K ι)) = 0
  rw [smul_vecMul]
  have h : extendVector K (φ i) ᵥ* A.map (algebraMap K (ParameterField K ι)) = 0 := by
    unfold extendVector
    funext j
    rw [← RingHom.map_vecMul, hφ i]
    exact map_zero _
  rw [h, smul_zero]

/-- Extending a finite matrix to a larger field extends its actual left
kernel. In particular, no new independent cokernel functionals appear. -/
theorem vecMulLinear_ker_extension (F : Type*) [Field F] [Algebra K F]
    [Fintype β] [Fintype n] (A : Matrix β n K) :
    (Matrix.vecMulLinear (A.map (algebraMap K F))).ker =
      Submodule.span F
        ((fun v : β → K => algebraMap K F ∘ v) ''
          (Matrix.vecMulLinear A).ker) := by
  classical
  let eβ := TensorProduct.piScalarRight K F F β
  let en := TensorProduct.piScalarRight K F F n
  let f := Matrix.vecMulLinear A
  let g := Matrix.vecMulLinear (A.map (algebraMap K F))
  have hcomm : en.toLinearMap.comp (f.baseChange F) = g.comp eβ.toLinearMap := by
    ext i j
    simp [eβ, en, f, g, Matrix.vecMulLinear, Matrix.vecMul, dotProduct,
      Algebra.smul_def, Pi.single_apply]
  have hbase : (f.baseChange F).ker = f.ker.baseChange F := by
    exact Module.Flat.ker_lTensor_eq F F f
  have hker : g.ker = ((f.baseChange F).ker).map eβ.toLinearMap := by
    ext x
    constructor
    · intro hx
      refine ⟨eβ.symm x, ?_, eβ.apply_symm_apply x⟩
      change f.baseChange F (eβ.symm x) = 0
      apply en.injective
      have hc := LinearMap.congr_fun hcomm (eβ.symm x)
      change en (f.baseChange F (eβ.symm x)) = g (eβ (eβ.symm x)) at hc
      rw [eβ.apply_symm_apply] at hc
      simpa only [map_zero] using hc.trans hx
    · rintro ⟨y, hy, rfl⟩
      change g (eβ y) = 0
      have hc := LinearMap.congr_fun hcomm y
      change en (f.baseChange F y) = g (eβ y) at hc
      change f.baseChange F y = 0 at hy
      rw [hy, map_zero] at hc
      exact hc.symm
  change g.ker = _
  rw [hker, hbase]
  calc
    (f.ker.baseChange F).map eβ.toLinearMap =
        ((Submodule.span K (f.ker : Set (β → K))).baseChange F).map eβ.toLinearMap := by
      rw [Submodule.span_eq]
    _ = Submodule.span F ((fun v : β → K => algebraMap K F ∘ v) '' f.ker) := by
      rw [Submodule.baseChange_span, Submodule.map_span, Set.image_image]
      congr 1
      apply Set.image_congr
      intro v _
      funext j
      simp [eβ, Algebra.smul_def]

/-- If the original family spans the left kernel, the new-parameter
derivatives span the entire left kernel over the parameter field. -/
theorem span_parameterDerivatives_eq_leftKernel [Fintype ι] [Fintype β] [Fintype n]
    (A : Matrix β n K) (φ : ι → β → K)
    (hφ : Submodule.span K (Set.range φ) = (Matrix.vecMulLinear A).ker) :
    Submodule.span (ParameterField K ι)
        (Set.range fun i => parameterPartial K i ∘ covector K φ) =
      (Matrix.vecMulLinear (A.map (algebraMap K (ParameterField K ι)))).ker := by
  rw [span_parameterDerivatives, vecMulLinear_ker_extension, ← hφ]
  apply le_antisymm
  · apply Submodule.span_mono
    rintro _ ⟨i, rfl⟩
    exact ⟨φ i, Submodule.subset_span (Set.mem_range_self i), rfl⟩
  · apply Submodule.span_le.mpr
    let e : (β → K) →ₗ[K] (β → ParameterField K ι) :=
      (Algebra.linearMap K (ParameterField K ι)).compLeft β
    change e '' ↑(Submodule.span K (Set.range φ)) ⊆
      ((Submodule.span (ParameterField K ι)
        (Set.range fun i => extendVector K (ι := ι) (φ i))).restrictScalars K : Set _)
    apply (Submodule.image_span_subset e _ _).mpr
    rintro _ ⟨i, rfl⟩
    exact Submodule.subset_span (Set.mem_range_self i)

/-- In particular, choosing a basis of the original dual cokernel makes
the parameter derivatives span the dual cokernel after scalar extension. -/
theorem span_parameterDerivatives_basis_eq_leftKernel
    [Fintype ι] [Fintype β] [Fintype n] (A : Matrix β n K)
    (b : Module.Basis ι K (Matrix.vecMulLinear A).ker) :
    Submodule.span (ParameterField K ι)
        (Set.range fun i => parameterPartial K i ∘ covector K (fun j => (b j).val)) =
      (Matrix.vecMulLinear (A.map (algebraMap K (ParameterField K ι)))).ker := by
  apply span_parameterDerivatives_eq_leftKernel
  have h := congrArg (Submodule.map (Matrix.vecMulLinear A).ker.subtype) b.span_eq
  rw [Submodule.map_span, ← Set.range_comp] at h
  simpa [Function.comp_def] using h

section CoefficientExtension

variable (k : Type*) [Field k] [Algebra k K]

/-- The polynomial algebra map recording a coefficient derivation while
keeping each new parameter fixed. -/
def coefficientExtensionHom (D : Derivation k K K) :
    MvPolynomial ι K →ₐ[k] DualNumber (ParameterField K ι) :=
  MvPolynomial.aevalTower
    (derivationDualNumberHom ((Algebra.linearMap K (ParameterField K ι)).compDer D))
    (fun i => TrivSqZeroExt.inl (coordinate K i))

@[simp]
theorem coefficientExtensionHom_fst (D : Derivation k K K) (p : MvPolynomial ι K) :
    (coefficientExtensionHom K k D p).fst =
      algebraMap (MvPolynomial ι K) (ParameterField K ι) p := by
  have h : (TrivSqZeroExt.fstHom k (ParameterField K ι) (ParameterField K ι)).comp
      (coefficientExtensionHom K k D) =
      IsScalarTower.toAlgHom k (MvPolynomial ι K) (ParameterField K ι) := by
    apply AlgHom.toRingHom_injective
    apply MvPolynomial.ringHom_ext
    · intro a
      change (coefficientExtensionHom K k D (MvPolynomial.C a)).fst =
        algebraMap (MvPolynomial ι K) (ParameterField K ι) (MvPolynomial.C a)
      rw [coefficientExtensionHom, MvPolynomial.aevalTower_C]
      change algebraMap K (ParameterField K ι) a =
        algebraMap (MvPolynomial ι K) (ParameterField K ι) (MvPolynomial.C a)
      exact IsScalarTower.algebraMap_apply K (MvPolynomial ι K) (ParameterField K ι) a
    · intro i
      change (coefficientExtensionHom K k D (MvPolynomial.X i)).fst = coordinate K i
      rw [coefficientExtensionHom, MvPolynomial.aevalTower_X]
      rfl
  exact AlgHom.congr_fun h p

/-- Coefficientwise differentiation on `K[z]`, with values in `K(z)`. -/
def polynomialCoefficientDerivation (D : Derivation k K K) :
    Derivation k (MvPolynomial ι K) (ParameterField K ι) where
  toLinearMap :=
    ((TrivSqZeroExt.sndHom (ParameterField K ι) (ParameterField K ι)).restrictScalars k).comp
      (coefficientExtensionHom K k D).toLinearMap
  map_one_eq_zero' := by
    change (coefficientExtensionHom K k D 1).snd = 0
    simp
  leibniz' p q := by
    simp only [Algebra.smul_def]
    change (coefficientExtensionHom K k D (p * q)).snd =
      algebraMap (MvPolynomial ι K) (ParameterField K ι) p *
          (coefficientExtensionHom K k D q).snd +
        algebraMap (MvPolynomial ι K) (ParameterField K ι) q *
          (coefficientExtensionHom K k D p).snd
    rw [map_mul, DualNumber.snd_mul, coefficientExtensionHom_fst,
      coefficientExtensionHom_fst, mul_comm (coefficientExtensionHom K k D p).snd]

/-- Extension of a derivation of `K` to `K(z)` that fixes all new parameters. -/
def coefficientExtension (D : Derivation k K K) :
    Derivation k (ParameterField K ι) (ParameterField K ι) :=
  fractionDerivation (polynomialCoefficientDerivation K k D)

@[simp]
theorem coefficientExtension_algebraMap (D : Derivation k K K) (a : K) :
    coefficientExtension K k (ι := ι) D (algebraMap K (ParameterField K ι) a) =
      algebraMap K (ParameterField K ι) (D a) := by
  rw [IsScalarTower.algebraMap_apply K (MvPolynomial ι K) (ParameterField K ι)]
  rw [coefficientExtension, fractionDerivation_algebraMap]
  change (coefficientExtensionHom K k D (MvPolynomial.C a)).snd = _
  rw [coefficientExtensionHom, MvPolynomial.aevalTower_C]
  rfl

@[simp]
theorem coefficientExtension_coordinate (D : Derivation k K K) (i : ι) :
    coefficientExtension K k D (coordinate K i) = 0 := by
  rw [coordinate, coefficientExtension, fractionDerivation_algebraMap]
  change (coefficientExtensionHom K k D (MvPolynomial.X i)).snd = 0
  rw [coefficientExtensionHom, MvPolynomial.aevalTower_X]
  rfl

/-- Differentiation of the generic covector in an old coefficient direction
only differentiates the coefficients of the original functionals. -/
theorem coefficientExtension_covector [Fintype ι]
    (D : Derivation k K K) (φ : ι → β → K) :
    coefficientExtension K k D ∘ covector K φ =
      covector K (fun i => D ∘ φ i) := by
  funext b
  simp only [Function.comp_apply, covector, Finset.sum_apply, Pi.smul_apply,
    extendVector, smul_eq_mul]
  simp only [map_sum, Derivation.leibniz, coefficientExtension_algebraMap,
    coefficientExtension_coordinate, smul_eq_mul, mul_zero, add_zero]

/-- The extended coefficient derivation acts entrywise on a matrix over `K`. -/
theorem coefficientExtension_matrix (D : Derivation k K K) (A : Matrix β n K) :
    (A.map (algebraMap K (ParameterField K ι))).map (coefficientExtension K k D) =
      (A.map D).map (algebraMap K (ParameterField K ι)) := by
  ext i j
  exact coefficientExtension_algebraMap K k D (A i j)

end CoefficientExtension

end FrobergFour.GenericCovector

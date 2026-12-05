module

public import FrobergFour.Mixed.PointChartSpecialization
public import FrobergFour.Mixed.QuotientGrading
public import FrobergFour.Mixed.ResidueLocalization

/-! # Homogeneous evaluation on the chart of a polynomial quotient -/

@[expose] public section

noncomputable section

namespace FrobergFour.Mixed.PointChart

open FrobergFourMixed HomogeneousLocalization MvPolynomial Module
open scoped DirectSum

attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance] FrobergFourMixed.homogeneousAwayAlgebra

variable {k : Type*} [Field k] {n r : ℕ}
variable {d₀ : Fin r → ℕ} (f₀ : (i : Fin r) → Forms k n (d₀ i))

abbrev CoordinateRing := Poly k n ⧸ degreeIdeal k n d₀ f₀

abbrev grade (v : ℕ) : Submodule k (CoordinateRing f₀) :=
  quotientGrade (MvPolynomial.homogeneousSubmodule (Fin n) k) (degreeIdeal k n d₀ f₀) v

theorem degreeIdeal_isHomogeneous :
    (degreeIdeal k n d₀ f₀).IsHomogeneous (MvPolynomial.homogeneousSubmodule (Fin n) k) := by
  apply Ideal.homogeneous_span
  rintro _ ⟨i, rfl⟩
  exact ⟨d₀ i, (f₀ i).property⟩

@[instance_reducible]
def gradedAlgebra : GradedAlgebra (grade f₀) :=
  quotientGradedAlgebra _ _ (degreeIdeal_isHomogeneous f₀)

attribute [local instance] gradedAlgebra

instance grade_finite (v : ℕ) : Module.Finite k (grade f₀ v) :=
  Module.Finite.of_surjective _ (quotientGradeMap_surjective
    (MvPolynomial.homogeneousSubmodule (Fin n) k) (degreeIdeal k n d₀ f₀) v)

abbrev Chart (H : CoordinateRing f₀) := Away (grade f₀) H

variable {H : CoordinateRing f₀} (hH : H ∈ grade f₀ 1)

/-- Restrict a homogeneous polynomial to the chart where `H` is set equal to one. -/
def evaluation (v : ℕ) : Forms k n v →ₗ[k] Chart f₀ H :=
  (dehomogenize (grade f₀) hH v).comp
    (quotientGradeMap (MvPolynomial.homogeneousSubmodule (Fin n) k) (degreeIdeal k n d₀ f₀) v)

abbrev piece (v : ℤ) : Submodule k (Chart f₀ H) := dehomogeneousPiece (grade f₀) hH v

theorem range_evaluation (v : ℕ) : (evaluation f₀ hH v).range = piece f₀ hH v := by
  rw [piece, dehomogeneousPiece_nat, evaluation, LinearMap.range_comp,
    LinearMap.range_eq_top.mpr (quotientGradeMap_surjective _ _ _), Submodule.map_top]

theorem ker_evaluation (hreg : H ∈ nonZeroDivisors (CoordinateRing f₀)) (v : ℕ) :
    (evaluation f₀ hH v).ker = (formToRingQuotient k n (degreeIdeal k n d₀ f₀) v).ker := by
  rw [evaluation, LinearMap.ker_comp,
    LinearMap.ker_eq_bot.mpr (dehomogenize_injective (grade f₀) hH hreg v), Submodule.comap_bot]
  ext x
  simp only [LinearMap.mem_ker]
  change (quotientGradeMap _ (degreeIdeal k n d₀ f₀) v x = 0) ↔
    Ideal.Quotient.mk (degreeIdeal k n d₀ f₀) x.val = 0
  exact Subtype.ext_iff

theorem evaluation_mul {v w : ℕ} (p : Forms k n v) (q : Forms k n w) :
    evaluation f₀ hH (v + w) ⟨p.val * q.val, p.property.mul q.property⟩ =
      evaluation f₀ hH v p * evaluation f₀ hH w q := by
  unfold evaluation
  simp only [LinearMap.comp_apply]
  rw [dehomogenize_mul]
  congr 1

theorem evaluation_one : evaluation f₀ hH 0 ⟨1, isHomogeneous_one (Fin n) k⟩ = 1 := by
  unfold evaluation
  rw [LinearMap.comp_apply]
  apply HomogeneousLocalization.val_injective
  rw [val_dehomogenize, val_one]
  have hden : (⟨H ^ 0, ⟨0, rfl⟩⟩ : Submonoid.powers H) = 1 := Subtype.ext (pow_zero H)
  rw [hden, Localization.mk_one_eq_algebraMap]
  change algebraMap (CoordinateRing f₀) (Localization (Submonoid.powers H))
    (Ideal.Quotient.mk (degreeIdeal k n d₀ f₀) 1) = 1
  rw [map_one, map_one]

theorem one_mem_zero_piece : 1 ∈ piece f₀ hH 0 := by
  rw [← Int.ofNat_zero, ← range_evaluation]
  exact ⟨⟨1, isHomogeneous_one (Fin n) k⟩, evaluation_one f₀ hH⟩

set_option maxHeartbeats 800000 in
/-- Evaluation of all forms in a fixed degree lifts the point-field rank
calculation to the original polynomial quotient. -/
theorem exists_hilbertFunction_specialization [Infinite k]
    (hChart : IsField (Chart f₀ H)) (hreg : H ∈ nonZeroDivisors (CoordinateRing f₀))
    {ι σ : Type*} [Fintype ι] [Fintype σ] (d : ι → ℕ) (t s : ℕ) (hst : s ≤ t) (hdt : ∀ i, d i ≤ t)
    (hgen : Algebra.adjoin k (piece f₀ hH 1 : Set (Chart f₀ H)) = ⊤)
    (ρ : Module.Dual k (Chart f₀ H)) (hρ : ρ ≠ 0)
    (htop : piece f₀ hH s = ⊤)
    (horth : ∀ v : ℤ, (piece f₀ hH v).dualAnnihilator.comap (residuePairing ρ) =
      piece f₀ hH ((s : ℤ) - 1 - v))
    (index : σ → ι) (coefficient : σ → Chart f₀ H)
    (hspan : ∀ i, piece f₀ hH (d i) = Submodule.span k (coefficient '' {p | index p = i})) :
    ∃ f : (i : ι) → Forms k n (d i),
      hilbertFunction k n (degreeIdeal k n d₀ f₀ ⊔ Ideal.span (Set.range (fun i => (f i).val))) t =
        finrank k (Chart f₀ H) - ∑ i, finrank k (piece f₀ hH ((t : ℤ) - d i)) := by
  let _ : Field (Chart f₀ H) := hChart.toField
  let G := piece f₀ hH
  have hmono : Monotone G := dehomogeneousPiece_mono (grade f₀) hH
  have htop_t : G t = ⊤ := top_unique (htop ▸ hmono (by exact_mod_cast hst))
  have hsurj : Function.Surjective (evaluation f₀ hH t) :=
    LinearMap.range_eq_top.mp ((range_evaluation f₀ hH t).trans htop_t)
  let _ : Module.Finite k (Chart f₀ H) := Module.Finite.of_surjective _ hsurj
  have orth (v : ℕ) : residueOrthogonal ρ (G v) = G ((s : ℤ) - 1 - v) := by
    unfold G
    rw [← horth (v : ℤ)]
    ext x
    rw [mem_residueOrthogonal, Submodule.mem_comap, Submodule.mem_dualAnnihilator]
    simp only [residuePairing_apply, mul_comm x]
  exact exists_hilbertFunction_specialization_on_point_chart d₀ f₀ d t s hst hdt
    G hmono (one_mem_zero_piece f₀ hH)
    (fun _ _ _ hx _ hy => dehomogeneousPiece_mul (grade f₀) hH hx hy) hgen ρ hρ orth
    (evaluation f₀ hH) (range_evaluation f₀ hH) (evaluation_mul f₀ hH)
    htop_t (ker_evaluation f₀ hH hreg t) index coefficient hspan

end FrobergFour.Mixed.PointChart

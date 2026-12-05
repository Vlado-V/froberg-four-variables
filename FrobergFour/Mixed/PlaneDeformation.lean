module

public import FrobergFour.Mixed.DeformationRank

/-! # Linear algebra of the plane deformation

The first part computes the space obtained by restricting the lowered coefficients
of a relation to the plane. The second part bounds the quotient of a general
perturbation using the induced map from that space to the retained plane quotient.
-/

@[expose] public section

namespace FrobergFour.Mixed

open Module LinearMap

variable {K : Type*} [Field K]
variable {V Vprev W Wprev PR PL PW : Type*}
  [AddCommGroup V] [Module K V] [AddCommGroup Vprev] [Module K Vprev]
  [AddCommGroup W] [Module K W] [AddCommGroup Wprev] [Module K Wprev]
  [AddCommGroup PR] [Module K PR] [AddCommGroup PL] [Module K PL]
  [AddCommGroup PW] [Module K PW]

/-- The restrictions to the plane of the lowered coefficients in a relation. -/
def lowerRelationRestriction (f : V →ₗ[K] W) (restrictLower : V →ₗ[K] PL) :
    f.ker →ₗ[K] PL := restrictLower.comp f.ker.subtype

/-- Multiplication by the plane equation sends lower-degree relations to relations. -/
def relationLift (f : V →ₗ[K] W) (fprev : Vprev →ₗ[K] Wprev)
    (liftSource : Vprev →ₗ[K] V) (liftTarget : Wprev →ₗ[K] W)
    (commutes : f.comp liftSource = liftTarget.comp fprev) : fprev.ker →ₗ[K] f.ker :=
  (liftSource.comp fprev.ker.subtype).codRestrict f.ker fun x => by
    change f (liftSource x.val) = 0
    rw [show f (liftSource x.val) = liftTarget (fprev x.val) from
      LinearMap.congr_fun commutes x.val, LinearMap.mem_ker.1 x.property, map_zero]

/-- If the retained multiplication map is injective on the plane, the kernel of
lowered-coefficient restriction consists precisely of relations divisible by the plane
equation. The hypotheses express divisibility on cofactors and compatibility of
restriction with multiplication. -/
theorem ker_lowerRelationRestriction
    (f : V →ₗ[K] W) (fprev : Vprev →ₗ[K] Wprev)
    (liftSource : Vprev →ₗ[K] V) (liftTarget : Wprev →ₗ[K] W)
    (restrictRetained : V →ₗ[K] PR) (restrictLower : V →ₗ[K] PL)
    (restrictTarget : W →ₗ[K] PW)
    (planeRetained : PR →ₗ[K] PW) (planeLower : PL →ₗ[K] PW)
    (commutes : f.comp liftSource = liftTarget.comp fprev)
    (onPlane : restrictTarget.comp f =
      planeRetained.comp restrictRetained + planeLower.comp restrictLower)
    (sourceExact : liftSource.range = restrictRetained.ker ⊓ restrictLower.ker)
    (targetInjective : Function.Injective liftTarget)
    (retainedInjective : Function.Injective planeRetained) :
    (lowerRelationRestriction f restrictLower).ker =
      (relationLift f fprev liftSource liftTarget commutes).range := by
  apply le_antisymm
  · intro x hx
    have hLower : restrictLower x.val = 0 := hx
    have hRetained : restrictRetained x.val = 0 := by
      apply retainedInjective
      have h := LinearMap.congr_fun onPlane x.val
      change restrictTarget (f x.val) =
        planeRetained (restrictRetained x.val) + planeLower (restrictLower x.val) at h
      simpa [LinearMap.mem_ker.1 x.property, hLower] using h.symm
    have hx' : x.val ∈ liftSource.range := by
      rw [sourceExact]
      exact ⟨hRetained, hLower⟩
    obtain ⟨y, hy⟩ := hx'
    have hyker : y ∈ fprev.ker := by
      change fprev y = 0
      apply targetInjective
      rw [← show f (liftSource y) = liftTarget (fprev y) from
        LinearMap.congr_fun commutes y, hy, LinearMap.mem_ker.1 x.property, map_zero]
    exact ⟨⟨y, hyker⟩, Subtype.ext hy⟩
  · rintro _ ⟨y, rfl⟩
    have hy : liftSource y.val ∈ liftSource.range := LinearMap.mem_range_self liftSource y.val
    rw [sourceExact] at hy
    exact hy.2

/-- The dimension of the restricted relation space is the difference between
the dimensions of the relation spaces in two adjacent degrees. -/
theorem finrank_lowerRelationRestriction_add
    [FiniteDimensional K V] [FiniteDimensional K Vprev]
    (f : V →ₗ[K] W) (fprev : Vprev →ₗ[K] Wprev)
    (liftSource : Vprev →ₗ[K] V) (liftTarget : Wprev →ₗ[K] W)
    (restrictRetained : V →ₗ[K] PR) (restrictLower : V →ₗ[K] PL)
    (restrictTarget : W →ₗ[K] PW)
    (planeRetained : PR →ₗ[K] PW) (planeLower : PL →ₗ[K] PW)
    (commutes : f.comp liftSource = liftTarget.comp fprev)
    (onPlane : restrictTarget.comp f =
      planeRetained.comp restrictRetained + planeLower.comp restrictLower)
    (sourceExact : liftSource.range = restrictRetained.ker ⊓ restrictLower.ker)
    (sourceInjective : Function.Injective liftSource)
    (targetInjective : Function.Injective liftTarget)
    (retainedInjective : Function.Injective planeRetained) :
    finrank K (lowerRelationRestriction f restrictLower).range + finrank K fprev.ker =
      finrank K f.ker := by
  have h := (lowerRelationRestriction f restrictLower).finrank_range_add_finrank_ker
  rw [ker_lowerRelationRestriction f fprev liftSource liftTarget restrictRetained restrictLower
    restrictTarget planeRetained planeLower commutes onPlane sourceExact
    targetInjective retainedInjective] at h
  have hinj : Function.Injective (relationLift f fprev liftSource liftTarget commutes) := by
    intro x y hxy
    exact Subtype.ext (sourceInjective (congrArg Subtype.val hxy))
  simpa only [LinearMap.finrank_range_of_inj hinj] using h

/-- When the quotient dimension is the positive part of the signed difference
between dimensions, the relation dimension is its negative part. -/
theorem finrank_ker_of_signed_coker [FiniteDimensional K V] [FiniteDimensional K W]
    (f : V →ₗ[K] W) (r : ℤ)
    (signed : (finrank K W : ℤ) - finrank K V = r)
    (cokerDim : finrank K (W ⧸ f.range) = r.toNat) :
    finrank K f.ker = (-r).toNat := by
  have hrank := f.finrank_range_add_finrank_ker
  have hcoker := f.range.finrank_quotient_add_finrank
  omega

section Perturbation

variable {V' W' Z : Type*} [AddCommGroup V'] [Module K V'] [AddCommGroup W'] [Module K W']
  [AddCommGroup Z] [Module K Z]

/-- The variation map on the image of the lowered-coefficient restrictions. -/
def planeVariationMap (modified : V →ₗ[K] W) (restrictLower : V →ₗ[K] PL)
    (variation : PL →ₗ[K] Z) : (lowerRelationRestriction modified restrictLower).range →ₗ[K] Z :=
  variation.domRestrict _

/-- The quotient of a general perturbation has dimension at most the dimension of
the modified quotient plus the residual dimension of the retained plane quotient.
Here `plane` is the degree-target map to the retained plane quotient, and `sourceLift`
is the map that multiplies the retained components of a modified relation by the
plane equation. -/
theorem eventually_planeDeformation_coker_le
    [Infinite K] [FiniteDimensional K W] [FiniteDimensional K W'] [FiniteDimensional K Z]
    (modified : V →ₗ[K] W) (original perturbation : V' →ₗ[K] W')
    (sourceLift : V →ₗ[K] V') (targetLift : W →ₗ[K] W')
    (restrictLower : V →ₗ[K] PL) (plane : W' →ₗ[K] Z) (variation : PL →ₗ[K] Z)
    (commutes : original.comp sourceLift = targetLift.comp modified)
    (planeKillsOriginal : original.range ≤ plane.ker)
    (planeKernel : plane.ker ≤ targetLift.range ⊔ original.range)
    (planeVariation : plane.comp (perturbation.comp sourceLift) = variation.comp restrictLower) :
    ∀ᶠ (u : K) in Filter.cofinite,
      finrank K (W' ⧸ (original + u • perturbation).range) ≤
        finrank K (W ⧸ modified.range) +
          finrank K (Z ⧸ (planeVariationMap modified restrictLower variation).range) := by
  let I := original.range
  let P := I.liftQ plane planeKillsOriginal
  let φ := planeVariationMap modified restrictLower variation
  let D := firstOrderMap original perturbation
  have hLift : modified.range ≤ I.comap targetLift := by
    rintro _ ⟨v, rfl⟩
    exact ⟨sourceLift v, LinearMap.congr_fun commutes v⟩
  let L := modified.range.mapQ I targetLift hLift
  have hKer : P.ker ≤ L.range := by
    intro y hy
    obtain ⟨v, rfl⟩ := I.mkQ_surjective y
    have hv : v ∈ targetLift.range ⊔ I := planeKernel hy
    obtain ⟨a, ⟨w, rfl⟩, b, hb, hab⟩ := Submodule.mem_sup.1 hv
    refine ⟨modified.range.mkQ w, ?_⟩
    change I.mkQ (targetLift w) = I.mkQ v
    rw [← hab, map_add, show I.mkQ b = 0 from (Submodule.Quotient.mk_eq_zero I).2 hb, add_zero]
  have hImage : φ.range ≤ D.range.map P := by
    rintro _ ⟨x, rfl⟩
    obtain ⟨v, hv⟩ := x.property
    have hvker : sourceLift v.val ∈ original.ker := by
      change original (sourceLift v.val) = 0
      rw [show original (sourceLift v.val) = targetLift (modified v.val) from
        LinearMap.congr_fun commutes v.val, LinearMap.mem_ker.1 v.property, map_zero]
    refine ⟨D ⟨sourceLift v.val, hvker⟩, LinearMap.mem_range_self D _, ?_⟩
    change plane (perturbation (sourceLift v.val)) = variation x.val
    rw [← hv]
    exact LinearMap.congr_fun planeVariation v.val
  have hKerDim : finrank K P.ker ≤ finrank K (W ⧸ modified.range) :=
    (Submodule.finrank_mono hKer).trans L.finrank_range_le
  have hRankDom : finrank K (D.range.map P) ≤ finrank K D.range := Submodule.finrank_map_le _ _
  have hRank : finrank K φ.range ≤ finrank K D.range :=
    (Submodule.finrank_mono hImage).trans hRankDom
  have hBound : finrank K (W' ⧸ I) ≤ finrank K (W ⧸ modified.range) + finrank K Z := by
    have h := P.finrank_range_add_finrank_ker
    have h' := Submodule.finrank_le P.range
    omega
  filter_upwards [eventually_finrank_coker_pencil_le original perturbation] with u hu
  have hD := D.range.finrank_quotient_add_finrank
  have hφ := φ.range.finrank_quotient_add_finrank
  change finrank K (W' ⧸ (original + u • perturbation).range) ≤ finrank K ((W' ⧸ I) ⧸ D.range) at hu
  change finrank K (W' ⧸ (original + u • perturbation).range) ≤
    finrank K (W ⧸ modified.range) + finrank K (Z ⧸ φ.range)
  dsimp only [I, D, φ] at hBound hRank hD hφ hu ⊢
  omega

end Perturbation

section SignedCoefficients

variable {I J : Type*} [Fintype I] [Fintype J]

/-- The signed coefficients in the two adjacent degrees of the lowered tuple
are obtained by first differences of the graded dimensions. The retained
and lowered cofactors are indexed by `I` and `J`, respectively. -/
theorem planeDeformation_signed_differences (B p : ℤ → ℤ) (t : ℤ)
    (y : I → ℤ) (w : J → ℤ) (hp : ∀ s, p s = B s - B (s - 1)) :
    let v := B t - ∑ i, B (y i) - ∑ j, B (w j)
    let z := p t - ∑ i, p (y i)
    let z' := p (t - 1) - ∑ i, p (y i - 1)
    let r₁ := B (t - 1) - ∑ i, B (y i - 1) - ∑ j, B (w j)
    let r₂ := B (t - 2) - ∑ i, B (y i - 2) - ∑ j, B (w j - 1)
    r₁ = v - z ∧ r₂ = v + (∑ i, p (y i)) + (∑ j, p (w j)) - p t - z' := by
  have hsub (s : ℤ) : s - 1 - 1 = s - 2 := by omega
  dsimp only
  simp only [hp, hsub, Finset.sum_sub_distrib]
  constructor <;> omega

end SignedCoefficients

/-- The final arithmetic in Proposition 4.2, after the incidence estimate
provides maximal rank on the plane. -/
theorem planeDeformation_expected_bound_arithmetic {r₁ r₂ z v : ℤ}
    (h₁ : r₁ = v - z) (h₂ : v ≤ r₂) (hvz : v < z) (hz : 0 ≤ z) :
    r₁.toNat + (z.toNat - ((-r₁).toNat - (-r₂).toNat)) = v.toNat := by
  omega

/-- Combining the relation dimension and maximal rank gives the expected upper
bound for the two terms in the quotient estimate. -/
theorem planeDeformation_bound_of_maximalRank {U Z : Type*}
    [AddCommGroup U] [Module K U] [FiniteDimensional K U]
    [AddCommGroup Z] [Module K Z] [FiniteDimensional K Z]
    (φ : U →ₗ[K] Z) {r₁ r₂ z v : ℤ}
    (h₁ : r₁ = v - z) (h₂ : v ≤ r₂) (hvz : v < z) (hz : (finrank K Z : ℤ) = z)
    (hU : finrank K U = (-r₁).toNat - (-r₂).toNat)
    (hmax : min (finrank K U) (finrank K Z) ≤ finrank K φ.range) :
    r₁.toNat + finrank K (Z ⧸ φ.range) ≤ v.toNat := by
  have hZ : finrank K Z = z.toNat := by omega
  have hz₀ : 0 ≤ z := by omega
  have hcoker := φ.range.finrank_quotient_add_finrank
  have hle : finrank K (Z ⧸ φ.range) ≤ z.toNat - ((-r₁).toNat - (-r₂).toNat) := by
    rw [Nat.min_def] at hmax
    split at hmax <;> omega
  exact (Nat.add_le_add_left hle _).trans_eq
    (planeDeformation_expected_bound_arithmetic h₁ h₂ hvz hz₀)

section ExpectedBound

variable {V' W' Z : Type*} [AddCommGroup V'] [Module K V'] [AddCommGroup W'] [Module K W']
  [AddCommGroup Z] [Module K Z]

/-- Proposition 4.2 once the rank of the plane incidence map and the two adjacent
relation dimensions have been established. -/
theorem eventually_planeDeformation_expected_coker_le
    [Infinite K] [FiniteDimensional K V] [FiniteDimensional K W]
    [FiniteDimensional K W'] [FiniteDimensional K Z]
    (modified : V →ₗ[K] W) (original perturbation : V' →ₗ[K] W')
    (sourceLift : V →ₗ[K] V') (targetLift : W →ₗ[K] W')
    (restrictLower : V →ₗ[K] PL) (plane : W' →ₗ[K] Z) (variation : PL →ₗ[K] Z)
    (commutes : original.comp sourceLift = targetLift.comp modified)
    (planeKillsOriginal : original.range ≤ plane.ker)
    (planeKernel : plane.ker ≤ targetLift.range ⊔ original.range)
    (planeVariation : plane.comp (perturbation.comp sourceLift) = variation.comp restrictLower)
    {r₁ r₂ z v : ℤ}
    (h₁ : r₁ = v - z) (h₂ : v ≤ r₂) (hvz : v < z) (hz : (finrank K Z : ℤ) = z)
    (cokerDim : finrank K (W ⧸ modified.range) = r₁.toNat)
    (relationDim : finrank K (lowerRelationRestriction modified restrictLower).range =
      (-r₁).toNat - (-r₂).toNat)
    (maximalRank : min (finrank K (lowerRelationRestriction modified restrictLower).range)
       (finrank K Z) ≤ finrank K (planeVariationMap modified restrictLower variation).range) :
    ∀ᶠ (u : K) in Filter.cofinite,
      finrank K (W' ⧸ (original + u • perturbation).range) ≤ v.toNat := by
  filter_upwards [eventually_planeDeformation_coker_le modified original perturbation
    sourceLift targetLift restrictLower plane variation commutes planeKillsOriginal
    planeKernel planeVariation] with u hu
  rw [cokerDim] at hu
  exact hu.trans (planeDeformation_bound_of_maximalRank
    (planeVariationMap modified restrictLower variation) h₁ h₂ hvz hz relationDim maximalRank)

end ExpectedBound

end FrobergFour.Mixed

module

public import FrobergFour.Mixed.AdjoinForm
public import FrobergFour.Mixed.LefschetzAdjoin

/-! The actual quotient-space transport for reflection across complementary
degrees of an Artinian complete intersection. -/

@[expose] public section

noncomputable section

open scoped BigOperators

namespace FrobergFourMixed

open MvPolynomial Module

variable {K : Type*} [Field K] {n r : ℕ}

abbrev QuotientPiece (I : Ideal (Poly K n)) (t : ℕ) :=
  (formToRingQuotient K n I t).range

def toQuotientPiece (I : Ideal (Poly K n)) (t : ℕ) :
    Forms K n t →ₗ[K] QuotientPiece I t :=
  (formToRingQuotient K n I t).rangeRestrict

def projectedMultiplication (I : Ideal (Poly K n)) {d : Fin r → ℕ}
    (f : (i : Fin r) → Forms K n (d i)) (t : ℕ) :
    ((i : Fin r) → Multipliers K n (d i) t) →ₗ[K] QuotientPiece I t :=
  (toQuotientPiece I t).comp (multiplication f t)

theorem ker_quotient_sup_eq_ker_sup_range (I : Ideal (Poly K n))
    (hI : ∀ (t : ℕ) (p : Poly K n), p ∈ I → homogeneousComponent t p ∈ I)
    {d : Fin r → ℕ} (g : (i : Fin r) → Forms K n (d i)) (t : ℕ) :
    (formToRingQuotient K n (I ⊔ degreeIdeal K n d g) t).ker =
      (formToRingQuotient K n I t).ker ⊔ (multiplication g t).range := by
  ext p
  rw [LinearMap.mem_ker, Submodule.mem_sup, range_multiplication_eq_ker]
  change Ideal.Quotient.mk (I ⊔ degreeIdeal K n d g) p.val = 0 ↔ _
  rw [Ideal.Quotient.eq_zero_iff_mem, Submodule.mem_sup]
  constructor
  · rintro ⟨a, ha, b, hb, hab⟩
    let a' : Forms K n t := ⟨homogeneousComponent t a, homogeneousComponent_mem t a⟩
    let b' : Forms K n t := ⟨homogeneousComponent t b, homogeneousComponent_mem t b⟩
    refine ⟨a', ?_, b', ?_, Subtype.ext ?_⟩
    · exact Ideal.Quotient.eq_zero_iff_mem.mpr (hI t a ha)
    · exact Ideal.Quotient.eq_zero_iff_mem.mpr (homogeneousComponent_mem_degreeIdeal g t hb)
    · change homogeneousComponent t a + homogeneousComponent t b = p.val
      rw [← map_add, hab, homogeneousComponent_eq_self p.property]
  · rintro ⟨a, ha, b, hb, hab⟩
    exact ⟨a.val, Ideal.Quotient.eq_zero_iff_mem.mp ha, b.val,
      Ideal.Quotient.eq_zero_iff_mem.mp hb, congrArg Subtype.val hab⟩

def quotientPieceFactor {I J : Ideal (Poly K n)} (hIJ : I ≤ J) (t : ℕ) :
    QuotientPiece I t →ₗ[K] QuotientPiece J t :=
  ((Ideal.Quotient.factorₐ K hIJ).toLinearMap.comp
    (QuotientPiece I t).subtype).codRestrict _ (by
      rintro ⟨q, ⟨p, rfl⟩⟩
      exact ⟨p, rfl⟩)

theorem quotientPieceFactor_toQuotientPiece {I J : Ideal (Poly K n)} (hIJ : I ≤ J)
    (t : ℕ) (p : Forms K n t) :
    quotientPieceFactor hIJ t (toQuotientPiece I t p) = toQuotientPiece J t p :=
  rfl

theorem quotientPieceFactor_surjective {I J : Ideal (Poly K n)} (hIJ : I ≤ J) (t : ℕ) :
    Function.Surjective (quotientPieceFactor hIJ t) := by
  rintro ⟨q, ⟨p, rfl⟩⟩
  exact ⟨toQuotientPiece I t p, rfl⟩

theorem ker_quotientPieceFactor_eq_range (I : Ideal (Poly K n))
    (hI : ∀ (t : ℕ) (p : Poly K n), p ∈ I → homogeneousComponent t p ∈ I)
    {d : Fin r → ℕ} (g : (i : Fin r) → Forms K n (d i)) (t : ℕ) :
    (quotientPieceFactor (J := I ⊔ degreeIdeal K n d g) le_sup_left t).ker =
      (projectedMultiplication I g t).range := by
  let J := I ⊔ degreeIdeal K n d g
  let qI := toQuotientPiece I t
  let qJ := toQuotientPiece J t
  let P := quotientPieceFactor (I := I) (J := J) le_sup_left t
  have hP (p : Forms K n t) : P (qI p) = qJ p := rfl
  apply le_antisymm
  · intro y hy
    obtain ⟨p, rfl⟩ := (formToRingQuotient K n I t).surjective_rangeRestrict y
    have hp' : qJ p = 0 := by rw [← hP]; exact hy
    have hp : p ∈ (formToRingQuotient K n J t).ker := congrArg Subtype.val hp'
    rw [show J = I ⊔ degreeIdeal K n d g from rfl, ker_quotient_sup_eq_ker_sup_range I hI]
      at hp
    obtain ⟨a, ha, _, ⟨b, rfl⟩, rfl⟩ := Submodule.mem_sup.mp hp
    have ha' : qI a = 0 := Subtype.ext ha
    exact ⟨b, by change qI (multiplication g t b) = qI (a + multiplication g t b)
                 rw [map_add, ha', zero_add]⟩
  · rintro _ ⟨b, rfl⟩
    let p := multiplication g t b
    change P (qI p) = 0
    rw [hP]
    apply Subtype.ext
    change p ∈ (formToRingQuotient K n J t).ker
    rw [show J = I ⊔ degreeIdeal K n d g from rfl, ker_quotient_sup_eq_ker_sup_range I hI]
    exact (le_sup_right : (multiplication g t).range ≤ _ ) ⟨b, rfl⟩

theorem hilbertFunction_add_projectedRank (I : Ideal (Poly K n))
    (hI : ∀ (t : ℕ) (p : Poly K n), p ∈ I → homogeneousComponent t p ∈ I)
    {d : Fin r → ℕ} (g : (i : Fin r) → Forms K n (d i)) (t : ℕ) :
    hilbertFunction K n (I ⊔ degreeIdeal K n d g) t +
      finrank K (projectedMultiplication I g t).range = hilbertFunction K n I t := by
  let J := I ⊔ degreeIdeal K n d g
  let P := quotientPieceFactor (I := I) (J := J) le_sup_left t
  have h := LinearMap.finrank_range_add_finrank_ker (K := K)
    (V := QuotientPiece I t) (V₂ := QuotientPiece J t) P
  have hsurj : Function.Surjective P := quotientPieceFactor_surjective le_sup_left t
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top] at h
  rw [show P.ker = (projectedMultiplication I g t).range from
    ker_quotientPieceFactor_eq_range I hI g t] at h
  exact h

/-- Multiplication by a homogeneous form on the inherited quotient pieces. -/
def multiplyQuotientPiece (I : Ideal (Poly K n)) {h : ℕ} (u : Forms K n h) (v : ℕ) :
    QuotientPiece I v →ₗ[K] QuotientPiece I (v + h) :=
  ((LinearMap.mulLeft K (Ideal.Quotient.mk I u.val)).comp
    (QuotientPiece I v).subtype).codRestrict _ (by
      rintro ⟨_, ⟨p, rfl⟩⟩
      refine ⟨⟨u.val * p.val, ?_⟩, ?_⟩
      · change (u.val * p.val).IsHomogeneous (v + h)
        simpa only [Nat.add_comm] using u.property.mul p.property
      · exact map_mul (Ideal.Quotient.mk I) u.val p.val)

def raiseForms {d : Fin r → ℕ} {h : ℕ} (u : Forms K n h)
    (g : (i : Fin r) → Forms K n (d i)) (i : Fin r) : Forms K n (d i + h) :=
  ⟨u.val * (g i).val, by
    change (u.val * (g i).val).IsHomogeneous (d i + h)
    simpa only [Nat.add_comm] using u.property.mul (g i).property⟩

theorem multipliers_shift (d t h : ℕ) :
    Multipliers K n (d + h) (t + h) = Multipliers K n d t := by
  simp only [Multipliers, Nat.add_le_add_iff_right, Nat.add_sub_add_right]

def shiftMultipliers (K : Type*) [Field K] (n : ℕ) (d : Fin r → ℕ) (t h : ℕ) :
    ((i : Fin r) → Multipliers K n (d i) t) ≃ₗ[K]
      ((i : Fin r) → Multipliers K n (d i + h) (t + h)) :=
  LinearEquiv.piCongrRight (fun _ => LinearEquiv.ofEq _ _ (multipliers_shift _ _ h).symm)

theorem multiplyQuotientPiece_comp_projected (I : Ideal (Poly K n))
    {d : Fin r → ℕ} {h : ℕ} (u : Forms K n h) (g : (i : Fin r) → Forms K n (d i))
    (v : ℕ) :
    (multiplyQuotientPiece I u v).comp (projectedMultiplication I g v) =
      (projectedMultiplication I (raiseForms u g) (v + h)).comp
        (shiftMultipliers K n d v h).toLinearMap := by
  apply LinearMap.ext
  intro a
  apply Subtype.ext
  change Ideal.Quotient.mk I u.val * Ideal.Quotient.mk I (multiplication g v a).val =
    Ideal.Quotient.mk I (multiplication (raiseForms u g) (v + h)
      (shiftMultipliers K n d v h a)).val
  rw [← map_mul, multiplication_val, multiplication_val, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  change u.val * ((g i).val * (a i).val) =
    (u.val * (g i).val) * ((shiftMultipliers K n d v h a) i).val
  have he : ((shiftMultipliers K n d v h a) i).val = (a i).val := rfl
  rw [he, mul_assoc]

/-- A bijective homogeneous shift on the old quotient identifies the degrees
of the enlarged quotients after increasing all the other degrees. -/
theorem hilbertFunction_reflection (I : Ideal (Poly K n))
    (hI : ∀ (t : ℕ) (p : Poly K n), p ∈ I → homogeneousComponent t p ∈ I)
    {d : Fin r → ℕ} {h : ℕ} (u : Forms K n h) (g : (i : Fin r) → Forms K n (d i))
    (v : ℕ) (hbij : Function.Bijective (multiplyQuotientPiece I u v)) :
    hilbertFunction K n
        (I ⊔ degreeIdeal K n (fun i => d i + h) (raiseForms u g)) (v + h) =
      hilbertFunction K n (I ⊔ degreeIdeal K n d g) v := by
  let F := projectedMultiplication I g v
  let G := projectedMultiplication I (raiseForms u g) (v + h)
  let L := multiplyQuotientPiece I u v
  have he : (L.comp F).range = G.range := by
    rw [show L.comp F = G.comp (shiftMultipliers K n d v h).toLinearMap from
      multiplyQuotientPiece_comp_projected I u g v]
    exact LinearMap.range_comp_of_range_eq_top _ (LinearEquiv.range _)
  have hdim : finrank K (QuotientPiece I v) = finrank K (QuotientPiece I (v + h)) :=
    (LinearEquiv.ofBijective L hbij).finrank_eq
  have hrank : finrank K G.range = finrank K F.range := by
    rw [← he, LinearMap.range_comp, ← LinearMap.range_domRestrict]
    exact LinearMap.finrank_range_of_inj (hbij.1.comp F.range.injective_subtype)
  have hr := hilbertFunction_add_projectedRank I hI (raiseForms u g) (v + h)
  have hs := hilbertFunction_add_projectedRank I hI g v
  change _ + finrank K G.range = finrank K (QuotientPiece I (v + h)) at hr
  change _ + finrank K F.range = finrank K (QuotientPiece I v) at hs
  omega

end FrobergFourMixed

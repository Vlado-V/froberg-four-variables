module

public import FrobergFour.Mixed.ApolarMonotonicity
public import FrobergFour.Mixed.PlaneCoefficientOpen
public import FrobergFour.Mixed.PlaneDescentSeries
public import FrobergFour.Mixed.PlaneMultiplication
public import FrobergFour.Mixed.PruningGeneric
public import Mathlib.RingTheory.Ideal.Colon
import Lean.Elab.Tactic.Omega
import Mathlib.Algebra.CharP.Algebra

/-! The initial coordinate-plane specialization bound and the case in which
the lowered tuple and its plane section already give the predicted bound. -/

@[expose] public section

noncomputable section

open scoped Pointwise

namespace FrobergFourMixed

open Module MvPolynomial

attribute [local instance] MvPolynomial.gradedAlgebra

variable {K : Type*} [Field K] {n : ℕ}

/-- Adjoining the first coordinate is equivalent, degree by degree, to
taking the restricted ideal in the smaller polynomial ring. -/
theorem hilbertFunction_coordinateIdeal_restrict (I : Ideal (Poly K (n + 1))) (t : ℕ) :
    hilbertFunction K (n + 1) (I ⊔ Ideal.span {X 0}) t =
      hilbertFunction K n (I.map (coordinateSection n).toRingHom) t := by
  let J := I.map (coordinateSection n).toRingHom
  let L : Ideal (Poly K (n + 1)) := I ⊔ Ideal.span {X 0}
  let Q := formToRingQuotient K n J t
  let F := Q.comp (coordinateSectionForms n t)
  let G := formToRingQuotient K (n + 1) L t
  have hker : F.ker = G.ker := by
    ext p
    rw [LinearMap.mem_ker, LinearMap.mem_ker]
    change Ideal.Quotient.mk J (coordinateSection n p.val) = 0 ↔
      Ideal.Quotient.mk L p.val = 0
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.Quotient.eq_zero_iff_mem]
    change p.val ∈ J.comap (coordinateSection n).toRingHom ↔ p.val ∈ L
    have hsurj : Function.Surjective (coordinateSection (K := K) n).toRingHom :=
      coordinateSection_surjective n
    rw [show J = I.map (coordinateSection n).toRingHom from rfl,
      Ideal.comap_map_of_surjective _ hsurj, ← RingHom.ker_eq_comap_bot, coordinateSection_ker]
  have hRange : F.range = Q.range := by
    dsimp only [F]
    rw [LinearMap.range_comp_of_range_eq_top _
      (LinearMap.range_eq_top.mpr (coordinateSectionForms_surjective n t))]
  have hF := F.finrank_range_add_finrank_ker
  have hG := G.finrank_range_add_finrank_ker
  rw [hRange, hker] at hF
  change finrank K G.range = finrank K Q.range
  omega

/-- Exact degreewise dimension formula for the coordinate colon ideal. -/
theorem hilbertFunction_coordinateColon_split (I : Ideal (Poly K (n + 1)))
    (hI : I.IsHomogeneous (Forms K (n + 1))) (t : ℕ) :
    hilbertFunction K (n + 1) I (t + 1) =
      hilbertFunction K (n + 1) (I.colon {X 0}) t +
        hilbertFunction K n (I.map (coordinateSection n).toRingHom) (t + 1) := by
  rw [← hilbertFunction_coordinateIdeal_restrict]
  apply FrobergFour.Mixed.hilbertFunction_adjoin_coordinate_split I _ hI
  intro p
  rw [Submodule.mem_colon_singleton]
  change p * X 0 ∈ I ↔ X 0 * p ∈ I
  rw [mul_comm]

/-- Multiplication by the coordinate takes the retained and lowered
generators into the specialized ideal. -/
theorem loweredIdeal_le_coordinateColon (P Q : Ideal (Poly K (n + 1))) :
    P ⊔ Q ≤ (P ⊔ (Ideal.span {X 0} * Q)).colon {X 0} := by
  apply sup_le
  · intro p hp
    apply Submodule.mem_colon_singleton.mpr
    change p * X 0 ∈ P ⊔ (Ideal.span {X 0} * Q)
    exact (le_sup_left : P ≤ P ⊔ (Ideal.span {X 0} * Q)) (Ideal.mul_mem_right _ _ hp)
  · intro p hp
    apply Submodule.mem_colon_singleton.mpr
    change p * X 0 ∈ P ⊔ (Ideal.span {X 0} * Q)
    have h : X 0 * p ∈ Ideal.span {X 0} * Q :=
      Ideal.mul_mem_mul (Ideal.subset_span (Set.mem_singleton _)) hp
    exact (le_sup_right : Ideal.span {X 0} * Q ≤ P ⊔ (Ideal.span {X 0} * Q))
      (by simpa only [mul_comm p (X 0)] using h)

/-- The Hilbert function after plane specialization is bounded by those of
the lowered quotient and the retained plane section. Here P contains the base
and retained generators and Q contains the lowered generators. -/
theorem hilbertFunction_planeSpecialization_bound (P Q : Ideal (Poly K (n + 1)))
    (hP : P.IsHomogeneous (Forms K (n + 1)))
    (hQ : Q.IsHomogeneous (Forms K (n + 1))) (t : ℕ) :
    hilbertFunction K (n + 1) (P ⊔ (Ideal.span {X 0} * Q)) (t + 1) ≤
      hilbertFunction K (n + 1) (P ⊔ Q) t +
        hilbertFunction K n (P.map (coordinateSection n).toRingHom) (t + 1) := by
  let H : Forms K (n + 1) 1 := ⟨X 0, isHomogeneous_X K 0⟩
  have hH : (Ideal.span {X 0} : Ideal (Poly K (n + 1))).IsHomogeneous (Forms K (n + 1)) :=
    FrobergFour.Mixed.span_singleton_isHomogeneous (Forms K (n + 1)) H
  have hX : (coordinateSection (K := K) n).toRingHom (X 0) = 0 :=
    coordinateSection_X_zero n
  rw [hilbertFunction_coordinateColon_split _ (hP.sup (hH.mul hQ)),
    Ideal.map_sup, Ideal.map_mul, Ideal.map_span, Set.image_singleton,
    hX, Ideal.span_singleton_zero, Ideal.bot_mul, sup_bot_eq]
  exact Nat.add_le_add_right
    (hilbertFunction_le_of_ideal_le (loweredIdeal_le_coordinateColon P Q) t) _

/-- Raise a lowered form back to its prescribed degree by multiplying by the
coordinate equation. -/
def coordinateRaisedForm {e : ℕ} (g : Forms K (n + 1) e) :
    Forms K (n + 1) (e + 1) :=
  ⟨X 0 * g.val, by
    have h := (isHomogeneous_X K (0 : Fin (n + 1))).mul g.property
    change (X 0 * g.val).IsHomogeneous (e + 1)
    simpa only [Nat.add_comm] using h⟩

theorem degreeIdeal_coordinateRaisedForms {q : ℕ} (e : Fin q → ℕ)
    (g : ∀ j, Forms K (n + 1) (e j)) :
    degreeIdeal K (n + 1) (fun j => e j + 1) (fun j => coordinateRaisedForm (g j)) =
      Ideal.span {X 0} * degreeIdeal K (n + 1) e g := by
  unfold degreeIdeal
  rw [Ideal.span_mul_span, Set.singleton_mul]
  congr 1
  ext p
  constructor
  · rintro ⟨j, rfl⟩
    exact ⟨_, ⟨j, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨j, rfl⟩, rfl⟩
    exact ⟨j, rfl⟩

/-- The plane-specialization bound for the concatenated retained and lowered families. -/
theorem hilbertFunction_planeSpecialization_bound_of_forms {p q : ℕ} {d : Fin p → ℕ}
    {e : Fin q → ℕ}
    (f : ∀ i, Forms K (n + 1) (d i)) (g : ∀ j, Forms K (n + 1) (e j)) (t : ℕ) :
    hilbertFunction K (n + 1) (degreeIdeal K (n + 1) (Fin.append d (fun j => e j + 1))
        (concatForms f (fun j => coordinateRaisedForm (g j)))) (t + 1) ≤
      hilbertFunction K (n + 1) (degreeIdeal K (n + 1) (Fin.append d e)
        (concatForms f g)) t +
      hilbertFunction K n (degreeIdeal K n d
        (fun i => coordinateSectionForms n (d i) (f i))) (t + 1) := by
  rw [degreeIdeal_concatForms, degreeIdeal_concatForms, degreeIdeal_coordinateRaisedForms,
    ← coordinateSection_map_degreeIdeal]
  exact hilbertFunction_planeSpecialization_bound _ _
    (FrobergFour.Mixed.gradedFamilyIdeal_isHomogeneous (Forms K (n + 1)) f)
    (FrobergFour.Mixed.gradedFamilyIdeal_isHomogeneous (Forms K (n + 1)) g) t

/-- Apply the initial specialization to the universal lowered tuple. The
retained plane tuple uses its independent section coefficients. -/
theorem genericHilbertFunction_planeSpecialization_bound {p q : ℕ}
    (n : ℕ) (d : Fin p → ℕ) (e : Fin q → ℕ) (t : ℕ) :
    genericHilbertFunction (n + 1) (Fin.append d (fun j => e j + 1)) (t + 1) ≤
      genericHilbertFunction (n + 1) (Fin.append d e) t +
        genericHilbertFunction n d (t + 1) := by
  let D := Fin.append d e
  let F := GenericField (n + 1) D
  let : CharZero F := charZero_of_injective_algebraMap (algebraMap ℚ F).injective
  let u := coefficientForms F (n + 1) D (genericCoefficients (n + 1) D)
  let f : ∀ i, Forms F (n + 1) (d i) :=
    fun i => formOfDegreeEq (Fin.append_left d e i) (u (Fin.castAdd q i))
  let g : ∀ j, Forms F (n + 1) (e j) :=
    fun j => formOfDegreeEq (Fin.append_right d e j) (u (Fin.natAdd p j))
  have hu : concatForms f g = u := by
    funext i
    apply Subtype.ext
    induction i using Fin.addCases with
    | left i => rw [concatForms_val_castAdd]; rfl
    | right j => rw [concatForms_val_natAdd]; rfl
  have hplane := genericHilbertFunction_coordinateSection_sublist n D d (Fin.castAddEmb q)
    (Fin.append_left d e) (t + 1)
  change hilbertFunction F n (degreeIdeal F n d
    (fun i => coordinateSectionForms n (d i) (f i))) (t + 1) =
      genericHilbertFunction n d (t + 1) at hplane
  have hbound := hilbertFunction_planeSpecialization_bound_of_forms f g t
  rw [hu, hplane] at hbound
  exact (genericHilbertFunction_le_tuple (concatForms f (fun j => coordinateRaisedForm (g j)))
    (t + 1)).trans hbound

private theorem prediction_truncation_le_toNat {n r : ℕ} (d : Fin r → ℕ) (t : ℕ) :
    predictedHilbertFunction n d t ≤ (predictionCoefficient n d t).toNat := by
  unfold predictedHilbertFunction positiveTruncation
  split <;> omega

/-- Section 4 closes when the retained plane coefficient z is nonnegative
and the original signed coefficient V is at least z. -/
theorem genericHilbertFunction_planeSpecialization_of_V_ge_z {p q : ℕ}
    (n : ℕ) (d : Fin p → ℕ) (e : Fin q → ℕ) (t : ℕ)
    (hpairs : ∀ i j, i < j → t < e i + e j)
    (hlowered : genericHilbertFunction (n + 1) (Fin.append d e) t =
      predictedHilbertFunction (n + 1) (Fin.append d e) t)
    (hplane : genericHilbertFunction n d (t + 1) = predictedHilbertFunction n d (t + 1))
    (hz : 0 ≤ predictionCoefficient n d (t + 1))
    (hVz : predictionCoefficient n d (t + 1) ≤
      predictionCoefficient (n + 1) (Fin.append d (fun j => e j + 1)) (t + 1)) :
    genericHilbertFunction (n + 1) (Fin.append d (fun j => e j + 1)) (t + 1) ≤
      (predictionCoefficient (n + 1) (Fin.append d (fun j => e j + 1)) (t + 1)).toNat := by
  have hb := genericHilbertFunction_planeSpecialization_bound n d e t
  rw [hlowered, hplane] at hb
  have hs := Nat.add_le_add
    (prediction_truncation_le_toNat (n := n + 1) (Fin.append d e) t)
    (prediction_truncation_le_toNat (n := n) d (t + 1))
  rw [predictionCoefficient_lowered_tail n d e t hpairs] at hs
  omega

/-- The upper bound is the paper's positive truncation at a tested degree. -/
theorem genericHilbertFunction_planeSpecialization_test_le {p q : ℕ}
    (n : ℕ) (d : Fin p → ℕ) (e : Fin q → ℕ) (t : ℕ)
    (hpairs : ∀ i j, i < j → t < e i + e j)
    (hlowered : genericHilbertFunction (n + 1) (Fin.append d e) t =
      predictedHilbertFunction (n + 1) (Fin.append d e) t)
    (hplane : genericHilbertFunction n d (t + 1) = predictedHilbertFunction n d (t + 1))
    (hz : 0 ≤ predictionCoefficient n d (t + 1))
    (hVz : predictionCoefficient n d (t + 1) ≤
      predictionCoefficient (n + 1) (Fin.append d (fun j => e j + 1)) (t + 1))
    (hprior : ∀ v < t + 1, 0 <
      predictionCoefficient (n + 1) (Fin.append d (fun j => e j + 1)) v) :
    genericHilbertFunction (n + 1) (Fin.append d (fun j => e j + 1)) (t + 1) ≤
      predictedHilbertFunction (n + 1) (Fin.append d (fun j => e j + 1)) (t + 1) := by
  rw [prediction_eq_toNat_of_priorPositive hprior]
  exact genericHilbertFunction_planeSpecialization_of_V_ge_z n d e t hpairs
    hlowered hplane hz hVz

/-- A nonempty moving tail decreases the total degree under the plane
specialization. -/
theorem degreeSum_loweredTail_lt {p q : ℕ} (d : Fin p → ℕ) (e : Fin q → ℕ)
    (hq : 0 < q) :
    (∑ i, Fin.append d e i) < (∑ i, Fin.append d (fun j => e j + 1) i) := by
  simp only [Fin.sum_univ_add, Fin.append_left, Fin.append_right, Finset.sum_add_distrib]
  have hones : (∑ _ : Fin q, (1 : ℕ)) = q := by simp
  omega

/-- The positive branch of plane descent with the degree-sum induction and
the lower-variable formula supplied in their standard forms. -/
theorem genericHilbertFunction_planeSpecialization_test_le_of_induction {p q : ℕ}
    (n : ℕ) (d : Fin p → ℕ) (e : Fin q → ℕ) (t : ℕ)
    (hq : 0 < q) (hd : ∀ i, 0 < d i) (he : ∀ j, 0 < e j)
    (hpairs : ∀ i j, i < j → t < e i + e j)
    (hind : ∀ (r : ℕ) (c : Fin r → ℕ), (∀ i, 0 < c i) →
      (∑ i, c i) < (∑ i, Fin.append d (fun j => e j + 1) i) →
      ∀ v, genericHilbertFunction (n + 1) c v = predictedHilbertFunction (n + 1) c v)
    (hplane : ∀ (r : ℕ) (c : Fin r → ℕ), (∀ i, 0 < c i) →
      ∀ v, genericHilbertFunction n c v = predictedHilbertFunction n c v)
    (hz : 0 ≤ predictionCoefficient n d (t + 1))
    (hVz : predictionCoefficient n d (t + 1) ≤
      predictionCoefficient (n + 1) (Fin.append d (fun j => e j + 1)) (t + 1))
    (hprior : ∀ v < t + 1, 0 <
      predictionCoefficient (n + 1) (Fin.append d (fun j => e j + 1)) v) :
    genericHilbertFunction (n + 1) (Fin.append d (fun j => e j + 1)) (t + 1) ≤
      predictedHilbertFunction (n + 1) (Fin.append d (fun j => e j + 1)) (t + 1) := by
  have hpos (i : Fin (p + q)) : 0 < Fin.append d e i := by
    induction i using Fin.addCases with
    | left i => simpa only [Fin.append_left] using hd i
    | right j => simpa only [Fin.append_right] using he j
  exact genericHilbertFunction_planeSpecialization_test_le n d e t hpairs
    (hind _ _ hpos (degreeSum_loweredTail_lt d e hq) t)
    (hplane _ d hd (t + 1)) hz hVz hprior

end FrobergFourMixed

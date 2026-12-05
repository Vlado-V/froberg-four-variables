module

public import FrobergFour.Mixed.PlaneCoefficientOpen
public import FrobergFour.Mixed.KoszulSpecialization
public import FrobergFour.Mixed.PrefixVanishing

/-! Generic specialization and the two-degree test of Proposition 2.1. -/

public section

noncomputable section

namespace FrobergFourMixed

open MvPolynomial Module

universe u

/-- The coordinate section of a subtuple of the universal coefficients is
generic for its own list of degrees. -/
theorem genericHilbertFunction_coordinateSection_prefix {r m : ℕ} (n : ℕ)
    (d : Fin r → ℕ) (ι : Fin m ↪ Fin r) (v : ℕ) :
    let K := GenericField (n + 1) d
    let f := coefficientForms K (n + 1) d (genericCoefficients (n + 1) d)
    hilbertFunction K n (degreeIdeal K n (d ∘ ι) (fun i => restrictedForms f (ι i))) v =
      genericHilbertFunction n (d ∘ ι) v :=
  genericHilbertFunction_coordinateSection_sublist n d (d ∘ ι) ι (fun _ => rfl) v

private theorem positiveTruncation_cast_of_pos (a : ℕ → ℤ) (v : ℕ)
    (h : 0 < positiveTruncation a v) : (positiveTruncation a v : ℤ) = a v := by
  classical
  unfold positiveTruncation at h ⊢
  by_cases hp : ∀ w ∈ Finset.range (v + 1), 0 < a w
  · rw [ite_eq_left hp]
    exact Int.toNat_of_nonneg (hp v (Finset.mem_range.mpr (Nat.lt_succ_self v))).le
  · rw [ite_eq_right hp] at h
    omega

/-- The restricted higher homology vanishes through the first zero in the
original generic quotient, using Fröberg's formula in one fewer variable. -/
theorem genericPlane_higherHomology_vanishes {n r : ℕ} (hn : 0 < n)
    (d : Fin r → ℕ) (hd : ∀ i, 0 < d i)
    (hLower : ∀ (m : ℕ) (a : Fin m → ℕ), (∀ i, 0 < a i) →
      ∀ w, genericHilbertFunction n a w = predictedHilbertFunction n a w)
    (v : ℕ) (hv : ∀ u < v, 0 < genericHilbertFunction (n + 1) d u) (q : ℕ) (hq : 2 ≤ q) :
    let K := GenericField (n + 1) d
    let f := coefficientForms K (n + 1) d (genericCoefficients (n + 1) d)
    finrank K ((koszulComplex (restrictedForms f) v).homology q) = 0 := by
  let K := GenericField (n + 1) d
  let f := coefficientForms K (n + 1) d (genericCoefficients (n + 1) d)
  have hHilbert (m : ℕ) (ι : Fin m ↪ Fin r) (w : ℕ) :
      hilbertFunction K n (degreeIdeal K n (d ∘ ι) (fun i => restrictedForms f (ι i))) w =
        genericHilbertFunction n (d ∘ ι) w :=
    genericHilbertFunction_coordinateSection_prefix n d ι w
  have hSigned (m : ℕ) (ι : Fin m ↪ Fin r) (w : ℕ)
      (hw : 0 < hilbertFunction K n (degreeIdeal K n (d ∘ ι) (fun i => restrictedForms f (ι i))) w) :
      (hilbertFunction K n (degreeIdeal K n (d ∘ ι) (fun i => restrictedForms f (ι i))) w : ℤ) =
        predictionCoefficient n (d ∘ ι) w := by
    rw [hHilbert, hLower m (d ∘ ι) (fun i => hd (ι i)) w] at hw ⊢
    exact positiveTruncation_cast_of_pos _ _ hw
  have hShift (m : ℕ) (ι : Fin m ↪ Fin r) (j : Fin r) (hj : j ∉ Set.range ι)
      (w : ℕ) (hw : w ≤ v) (hdw : d j ≤ w) :
      0 < hilbertFunction K n (degreeIdeal K n (d ∘ ι) (fun i => restrictedForms f (ι i))) (w - d j) := by
    rw [hHilbert]
    by_contra! hz
    have hz' := genericHilbertFunction_prefix_lift_pow_zero d ι j hj (w - d j)
      (Nat.eq_zero_of_le_zero hz)
    have heq : w - d j + d j - 1 = w - 1 := by omega
    rw [heq] at hz'
    exact (hv (w - 1) (by have := hd j; omega)).ne' hz'
  obtain ⟨hHigher, _⟩ := koszulHomology_vanishing_of_prefix_hilbert
    hn (restrictedForms f) v (fun m ι w _ hw => hSigned m ι w hw) hShift
  exact hHigher v le_rfl q hq

/-- The Euler formula holds all the way through the first zero of the
generic Hilbert function. -/
theorem genericHilbertFunction_euler_before_first_zero {n r : ℕ} (hn : 0 < n) (hr : 0 < r)
    (d : Fin r → ℕ) (hd : ∀ i, 0 < d i)
    (hLower : ∀ (m : ℕ) (a : Fin m → ℕ), (∀ i, 0 < a i) →
      ∀ w, genericHilbertFunction n a w = predictedHilbertFunction n a w)
    (v : ℕ) (hv : ∀ u < v, 0 < genericHilbertFunction (n + 1) d u) :
    (genericHilbertFunction (n + 1) d v : ℤ) =
      predictionCoefficient (n + 1) d v + (genericFirstKoszulHomology (n + 1) d v : ℤ) := by
  let K := GenericField (n + 1) d
  let f := coefficientForms K (n + 1) d (genericCoefficients (n + 1) d)
  have h := hilbertFunction_eq_signed_add_koszulHomology (Nat.succ_pos n) hr f v
    (fun q hq _ => koszulHomology_higher_vanishing_of_coordinate_section f hd
      (fun w hw q' hq' => genericPlane_higherHomology_vanishes hn d hd hLower w hw q' hq')
      v hv q hq)
  exact h

/-- A generic quotient cannot vanish before the first nonpositive signed coefficient. -/
theorem genericHilbertFunction_pos_before_firstNonpositive {n r : ℕ} (hn : 0 < n)
    (d : Fin r → ℕ) (hd : ∀ i, 0 < d i) (hr : n + 1 ≤ r)
    (hLower : ∀ (m : ℕ) (a : Fin m → ℕ), (∀ i, 0 < a i) →
      ∀ w, genericHilbertFunction n a w = predictedHilbertFunction n a w)
    (v : ℕ) (hv : v < firstNonpositive hr d) : 0 < genericHilbertFunction (n + 1) d v := by
  induction v using Nat.strong_induction_on with
  | h v ih =>
    have hEuler := genericHilbertFunction_euler_before_first_zero hn (by omega) d hd hLower v
      (fun w hw => ih w hw (hw.trans hv))
    have hCoeff := predictionCoefficient_pos_of_lt_firstNonpositive hr d hv
    omega

/-- The Euler formula at either tested degree, and at each earlier degree. -/
theorem genericHilbertFunction_euler_through_firstNonpositive {n r : ℕ} (hn : 0 < n)
    (d : Fin r → ℕ) (hd : ∀ i, 0 < d i) (hr : n + 1 ≤ r)
    (hLower : ∀ (m : ℕ) (a : Fin m → ℕ), (∀ i, 0 < a i) →
      ∀ w, genericHilbertFunction n a w = predictedHilbertFunction n a w)
    (v : ℕ) (hv : v ≤ firstNonpositive hr d) :
    (genericHilbertFunction (n + 1) d v : ℤ) =
      predictionCoefficient (n + 1) d v + (genericFirstKoszulHomology (n + 1) d v : ℤ) :=
  genericHilbertFunction_euler_before_first_zero hn (by omega) d hd hLower v
    (fun w hw => genericHilbertFunction_pos_before_firstNonpositive hn d hd hr hLower w (hw.trans_le hv))

/-- The geometric specializations can either make the quotient zero or
kill the first homology to reach the required bound. -/
theorem genericHilbertFunction_le_signedPositive_of_quotient_or_homology_zero {n r : ℕ} (hn : 0 < n)
    (d : Fin r → ℕ) (hd : ∀ i, 0 < d i) (hr : n + 1 ≤ r)
    (hLower : ∀ (m : ℕ) (a : Fin m → ℕ), (∀ i, 0 < a i) →
      ∀ w, genericHilbertFunction n a w = predictedHilbertFunction n a w)
    (v : ℕ) (hv : v ≤ firstNonpositive hr d)
    (hc : genericHilbertFunction (n + 1) d v = 0 ∨ genericFirstKoszulHomology (n + 1) d v = 0) :
    genericHilbertFunction (n + 1) d v ≤ (predictionCoefficient (n + 1) d v).toNat := by
  rcases hc with h0 | h1
  · omega
  · have he := genericHilbertFunction_euler_through_firstNonpositive hn d hd hr hLower v hv
    omega

/-- Proposition 2.1 at the generic fibre, assuming the result in one
fewer variable and the two prescribed degree tests. -/
theorem genericHilbertFunction_of_two_degree_tests {n r : ℕ} (hn : 0 < n)
    (d : Fin r → ℕ) (hd : ∀ i, 0 < d i) (hr : n + 1 ≤ r)
    (hLower : ∀ (m : ℕ) (a : Fin m → ℕ), (∀ i, 0 < a i) →
      ∀ w, genericHilbertFunction n a w = predictedHilbertFunction n a w)
    (hupper : (genericHilbertFunction (n + 1) d (firstNonpositive hr d - 1) : ℤ) ≤
      predictionCoefficient (n + 1) d (firstNonpositive hr d - 1))
    (hzero : genericHilbertFunction (n + 1) d (firstNonpositive hr d) = 0) :
    ∀ w, genericHilbertFunction (n + 1) d w = predictedHilbertFunction (n + 1) d w :=
  hilbertFunction_of_coordinate_section_two_tests
    (coefficientForms (GenericField (n + 1) d) (n + 1) d (genericCoefficients (n + 1) d))
    hd hr (fun v hv q hq => genericPlane_higherHomology_vanishes hn d hd hLower v hv q hq) hupper hzero

/-- The two generic degree tests give a common rational principal open
with the full Hilbert series on every characteristic-zero field. -/
theorem rationalGenericHilbertAll_of_two_degree_tests {n r : ℕ} (hn : 0 < n)
    (d : Fin r → ℕ) (hd : ∀ i, 0 < d i) (hr : n + 1 ≤ r)
    (hLower : ∀ (m : ℕ) (a : Fin m → ℕ), (∀ i, 0 < a i) →
      ∀ w, genericHilbertFunction n a w = predictedHilbertFunction n a w)
    (hupper : (genericHilbertFunction (n + 1) d (firstNonpositive hr d - 1) : ℤ) ≤
      predictionCoefficient (n + 1) d (firstNonpositive hr d - 1))
    (hzero : genericHilbertFunction (n + 1) d (firstNonpositive hr d) = 0) :
    RationalGenericHilbertAll.{u} (n + 1) d :=
  rationalGenericHilbertAll_of_genericFibre hr d
    (fun t _ => genericHilbertFunction_of_two_degree_tests hn d hd hr hLower hupper hzero t)

/-- Both specialization tests can be stated as the upper bound by the
nonnegative part of the signed coefficient. -/
theorem rationalGenericHilbertAll_of_two_signed_bounds {n r : ℕ} (hn : 0 < n)
    (d : Fin r → ℕ) (hd : ∀ i, 0 < d i) (hr : n + 1 ≤ r)
    (hLower : ∀ (m : ℕ) (a : Fin m → ℕ), (∀ i, 0 < a i) →
      ∀ w, genericHilbertFunction n a w = predictedHilbertFunction n a w)
    (hupper : genericHilbertFunction (n + 1) d (firstNonpositive hr d - 1) ≤
      (predictionCoefficient (n + 1) d (firstNonpositive hr d - 1)).toNat)
    (hzero : genericHilbertFunction (n + 1) d (firstNonpositive hr d) ≤
      (predictionCoefficient (n + 1) d (firstNonpositive hr d)).toNat) :
    RationalGenericHilbertAll.{u} (n + 1) d := by
  apply rationalGenericHilbertAll_of_two_degree_tests hn d hd hr hLower
  · have hpos := firstNonpositive_pos hr (Nat.succ_pos n) d hd
    have hCoeff := predictionCoefficient_pos_of_lt_firstNonpositive hr d (t := firstNonpositive hr d - 1)
      (by omega)
    have hcast := Int.toNat_of_nonneg hCoeff.le
    exact (Int.ofNat_le.mpr hupper).trans_eq hcast
  · rw [Int.toNat_of_nonpos (firstNonpositive_spec hr d)] at hzero
    exact Nat.eq_zero_of_le_zero hzero

end FrobergFourMixed

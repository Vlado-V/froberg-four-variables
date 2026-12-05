module

public import Mathlib.Data.Rat.BigOperators
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum

/-! Numerical estimates for the plane-curve case of the mixed-degree proof. -/

@[expose] public section

namespace FrobergFour.Mixed

open scoped BigOperators

/-- The quadratic formula for the degree-`y` piece of the ternary polynomial ring. -/
def ternarySize (y : ℚ) : ℚ := (y + 1) * (y + 2) / 2

/-- Ternary dimension in the shifted degree, with zero below degree zero. -/
def shiftedTernarySize (y j : ℕ) : ℚ :=
  if j ≤ y then ternarySize ((y : ℚ) - j) else 0

/-- Four-variable dimension one degree below the cofactor degree. -/
def quaternaryPredecessorSize (y : ℚ) : ℚ := y * (y + 1) * (y + 2) / 6

/-- Dimension in degree `2*a+h` on a degree-`a` plane curve. -/
def curveSize (a h : ℚ) : ℚ := a * (3 * a + 2 * h + 3) / 2

/-- The cubic dimension difference in the preceding degree, after removing a factor of `a/6`. -/
def curvePolynomial (a h : ℚ) : ℚ :=
  7 * a ^ 2 + 9 * a * h + 3 * h ^ 2 + 9 * a + 6 * h + 2

theorem curveSize_eq_sub (a h : ℚ) :
    curveSize a h = ternarySize (2 * a + h) - ternarySize (a + h) := by
  unfold curveSize ternarySize
  ring

theorem quaternary_predecessor_sub (a h : ℚ) :
    quaternaryPredecessorSize (2 * a + h) - quaternaryPredecessorSize (a + h) =
      a * curvePolynomial a h / 6 := by
  unfold quaternaryPredecessorSize curvePolynomial
  ring

private theorem ternarySize_nonneg {y : ℚ} (hy : 0 ≤ y) : 0 ≤ ternarySize y := by
  unfold ternarySize
  positivity

private theorem ternarySize_mono {y z : ℚ} (hy : 0 ≤ y) (hyz : y ≤ z) :
    ternarySize y ≤ ternarySize z := by
  unfold ternarySize
  have h := mul_nonneg (sub_nonneg.mpr hyz) (show 0 ≤ z + y + 3 by linarith)
  nlinarith

/-- Equation (6.1), giving the numerical hypothesis for plane deformation in the
curve range. The rational variable `h` represents the target degree minus `2*a`. -/
theorem curve_plane_excess {n : ℕ} {y : ℕ → ℚ} {a h z z' : ℚ}
    (ha : 4 ≤ a) (hh : -2 ≤ h) (hy : ∀ i < n, 0 ≤ y i ∧ y i ≤ a - 3)
    (hz : z ≤ ternarySize (a - 3)) (hz' : z' ≤ curveSize a h)
    (hV : a * curvePolynomial a (h + 1) / 6 -
      (∑ i ∈ Finset.range n, quaternaryPredecessorSize (y i + 1)) < z) :
    curveSize a h + z' < ∑ i ∈ Finset.range n, ternarySize (y i) := by
  have ha0 : 0 < a := by linarith
  have hsum :
      (∑ i ∈ Finset.range n, quaternaryPredecessorSize (y i + 1)) ≤
        a / 3 * (∑ i ∈ Finset.range n, ternarySize (y i)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    obtain ⟨hYi, hbound⟩ := hy i (Finset.mem_range.mp hi)
    calc
      _ = (y i + 3) / 3 * ternarySize (y i) := by
        unfold quaternaryPredecessorSize ternarySize
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (ternarySize_nonneg hYi)
  have hcompare : 2 * a * curveSize a h ≤
      3 * (a * curvePolynomial a (h + 1) / 6 - ternarySize (a - 3)) := by
    have hbase : 0 ≤ a ^ 3 - a ^ 2 + 8 * a - 6 := by
      have hprod := mul_nonneg (sq_nonneg a) (show 0 ≤ a - 1 by linarith)
      nlinarith only [hprod, ha]
    have hstep : 0 ≤ a * (h + 2) * (5 * a + 3 * (h + 2)) := by
      have h₂ : 0 ≤ h + 2 := by linarith
      positivity
    unfold curveSize curvePolynomial ternarySize
    nlinarith only [hbase, hstep]
  have hmul : a * (curveSize a h + z') <
      a * (∑ i ∈ Finset.range n, ternarySize (y i)) := by
    have hzmul := mul_le_mul_of_nonneg_left hz' ha0.le
    linarith only [hsum, hcompare, hV, hz, hzmul]
  exact lt_of_mul_lt_mul_left hmul ha0.le

private theorem ratio_decreases_cross {j y z : ℚ}
    (hj : 0 ≤ j) (hjy : j ≤ y) (hyz : y ≤ z) :
    (2 * z + 3 - j) * ternarySize y ≤ (2 * y + 3 - j) * ternarySize z := by
  have hy : 0 ≤ y := hj.trans hjy
  have h₁ : 0 ≤ 2 * y + 3 - j := by linarith
  have h₂ : 0 ≤ z - y := sub_nonneg.mpr hyz
  have h₃ : 0 ≤ y - j := sub_nonneg.mpr hjy
  have h₄ : 0 ≤ (2 * y + 3 - j) * (z - y) + (2 * y + 3) * (y - j) + 3 * y + 5 := by
    positivity
  have h₅ := mul_nonneg h₂ h₄
  unfold ternarySize
  nlinarith only [h₅]

private theorem quaternaryPredecessorSize_pos {y : ℚ} (hy : 0 < y) :
    0 < quaternaryPredecessorSize y := by
  unfold quaternaryPredecessorSize
  positivity

private def curveRatio (j y : ℕ) : ℚ :=
  shiftedTernarySize y j / quaternaryPredecessorSize y

private theorem curveRatio_step {j y : ℕ} (hj : 1 ≤ j) (hjy : j ≤ y)
    (hymax : (y : ℚ) ≤ 3 * ((j : ℚ) - 1)) :
    curveRatio j y ≤ curveRatio j (y + 1) := by
  have hypos : (0 : ℚ) < (y : ℚ) := by
    exact_mod_cast (show 0 < y by omega)
  have hjyQ : (j : ℚ) ≤ y := by exact_mod_cast hjy
  have hprod := mul_nonneg
    (show 0 ≤ ((y : ℚ) + 1) * ((y : ℚ) + 2) * ((y : ℚ) + 2 - j) by
      have : 0 ≤ (y : ℚ) + 2 - j := by linarith
      positivity)
    (show 0 ≤ 3 * (j : ℚ) - y - 3 by linarith)
  unfold curveRatio
  simp only [shiftedTernarySize, ite_eq_left hjy,
    ite_eq_left (hjy.trans (Nat.le_succ y))]
  apply (div_le_div_iff₀ (quaternaryPredecessorSize_pos hypos)
    (quaternaryPredecessorSize_pos (by exact_mod_cast Nat.zero_lt_succ y))).mpr
  unfold ternarySize quaternaryPredecessorSize
  push_cast
  nlinarith only [hprod]

private theorem curveRatio_le_of_le {j y z : ℕ} (hj : 1 ≤ j) (hjy : j ≤ y)
    (hyz : y ≤ z) (hz : (z : ℚ) ≤ 3 * ((j : ℚ) - 1)) :
    curveRatio j y ≤ curveRatio j z := by
  induction z, hyz using Nat.le_induction with
  | base => rfl
  | succ n hyn ih =>
      have hnz : (n : ℚ) ≤ (n + 1 : ℕ) := by exact_mod_cast Nat.le_succ n
      have hn := hnz.trans hz
      exact (ih hn).trans (curveRatio_step hj (hjy.trans hyn) hn)

private theorem curve_retained_gap {a j m n : ℕ} {y : ℕ → ℕ} {h : ℚ}
    (hy : ∀ ⦃i k⦄, i ≤ k → k < n → y k ≤ y i)
    (hymax : ∀ i < n, y i + 3 ≤ a)
    (hmn : m < n) (hj : 1 ≤ j) (hjm : j ≤ y m) (hh : -2 ≤ h)
    (hprefix : curveSize a h ≤ ∑ i ∈ Finset.range (m + 1), ternarySize (y i))
    (hstrata : (∑ i ∈ Finset.range m, (2 * (y i : ℚ) + 3 - j)) <
      2 * (a : ℚ) + j + 3) :
    let x : ℚ := (a : ℚ) - j
    (x - 1) * (3 * a + 2 * h + 3) < ((a : ℚ) - 2) * (a - 7 - 2 * h) ∧
      3 * x < (a : ℚ) + 1 := by
  have hja : j + 3 ≤ a := by have := hymax m hmn; omega
  have hjaQ : (j : ℚ) + 3 ≤ a := by exact_mod_cast hja
  have hjQ : (1 : ℚ) ≤ j := by exact_mod_cast hj
  have ha4 : (4 : ℚ) ≤ a := by exact_mod_cast (show 4 ≤ a by omega)
  have ha0 : (0 : ℚ) < a := by linarith
  let x : ℚ := (a : ℚ) - j
  let M : ℚ := (a : ℚ) - 3
  change (x - 1) * (3 * a + 2 * h + 3) < ((a : ℚ) - 2) * (a - 7 - 2 * h) ∧
      3 * x < (a : ℚ) + 1
  have hjM : (j : ℚ) ≤ M := by dsimp [M]; linarith
  have hMpos : 0 ≤ M := by dsimp [M]; linarith
  have hNpos : 0 < ternarySize M := by unfold ternarySize; positivity
  have hWpos : 0 < 2 * M + 3 - (j : ℚ) := by linarith
  have hyM (i : ℕ) (hi : i < n) : (y i : ℚ) ≤ M := by
    have hb : (y i : ℚ) + 3 ≤ a := by exact_mod_cast hymax i hi
    dsimp [M]
    linarith
  have hyj (i : ℕ) (hi : i < m) : (j : ℚ) ≤ y i := by
    exact_mod_cast hjm.trans (hy hi.le hmn)
  have hlast := ternarySize_mono (show (0 : ℚ) ≤ y m by positivity) (hyM m hmn)
  have hleft : curveSize a h - ternarySize M ≤
      ∑ i ∈ Finset.range m, ternarySize (y i) := by
    rw [Finset.sum_range_succ] at hprefix
    linarith
  have hsum :
      (2 * M + 3 - j) * (∑ i ∈ Finset.range m, ternarySize (y i)) ≤
        (∑ i ∈ Finset.range m, (2 * (y i : ℚ) + 3 - j)) * ternarySize M := by
    rw [Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i hi
    have him := Finset.mem_range.mp hi
    exact ratio_decreases_cross (by positivity) (hyj i him) (hyM i (him.trans hmn))
  have hcross : (2 * M + 3 - j) * (curveSize a h - ternarySize M) <
      (2 * (a : ℚ) + j + 3) * ternarySize M :=
    lt_of_le_of_lt ((mul_le_mul_of_nonneg_left hleft hWpos.le).trans hsum)
      (mul_lt_mul_of_pos_right hstrata hNpos)
  have hbudget : ((a : ℚ) + x - 3) * curveSize a h < 4 * a * ternarySize M := by
    calc
      _ = (2 * M + 3 - j) * (curveSize a h - ternarySize M) +
          (2 * M + 3 - j) * ternarySize M := by dsimp [M, x]; ring
      _ < (2 * (a : ℚ) + j + 3) * ternarySize M +
          (2 * M + 3 - j) * ternarySize M := by linarith only [hcross]
      _ = _ := by dsimp [M]; ring
  have hscaled : ((a : ℚ) + x - 3) * (3 * a + 2 * h + 3) < 8 * ternarySize M := by
    apply lt_of_mul_lt_mul_left _ ha0.le
    unfold curveSize at hbudget
    nlinarith only [hbudget]
  have hgap : (x - 1) * (3 * a + 2 * h + 3) < ((a : ℚ) - 2) * (a - 7 - 2 * h) := by
    unfold ternarySize at hscaled
    dsimp [M] at hscaled
    nlinarith only [hscaled]
  have hx : 3 ≤ x := by dsimp [x]; linarith
  have hrough : (x - 1) * (3 * a - 1) < ((a : ℚ) - 2) * (a - 3) := by
    exact lt_of_le_of_lt
      (mul_le_mul_of_nonneg_left (by linarith) (by linarith))
      (lt_of_lt_of_le hgap (mul_le_mul_of_nonneg_left (by linarith) (by linarith)))
  have hrough' : (x - 1) * (3 * a - 1) < (((a : ℚ) - 2) / 3) * (3 * a - 1) := by
    refine hrough.trans_le ?_
    have hmul := mul_nonneg (show 0 ≤ (a : ℚ) - 2 by linarith) (show 0 ≤ (8 : ℚ) / 3 by norm_num)
    nlinarith only [hmul]
  have hxbound := lt_of_mul_lt_mul_right hrough' (show 0 ≤ 3 * (a : ℚ) - 1 by linarith)
  exact ⟨hgap, by linarith⟩

private theorem curveRatio_endpoint {a j y : ℕ}
    (hj : 1 ≤ j) (hja : j + 3 ≤ a) (hy : 1 ≤ y) (hya : y + 3 ≤ a)
    (hsmall : 3 * ((a : ℚ) - j) < (a : ℚ) + 1) :
    shiftedTernarySize y j ≤
      (3 * ((a : ℚ) - j - 2) * ((a : ℚ) - j - 1) /
        (((a : ℚ) - 3) * (a - 2) * (a - 1))) * quaternaryPredecessorSize y := by
  have ha : 4 ≤ a := by omega
  have haQ : (4 : ℚ) ≤ a := by exact_mod_cast ha
  have hjaQ : (j : ℚ) + 3 ≤ a := by exact_mod_cast hja
  have hyQ : (0 : ℚ) < y := by exact_mod_cast (show 0 < y by omega)
  have ha3 : 0 < (a : ℚ) - 3 := by linarith
  have ha2 : 0 < (a : ℚ) - 2 := by linarith
  have ha1 : 0 < (a : ℚ) - 1 := by linarith
  by_cases hjy : j ≤ y
  · let M := a - 3
    have hM : (M : ℚ) = (a : ℚ) - 3 := Nat.cast_sub (by omega)
    have hjM : j ≤ M := by dsimp [M]; omega
    have hyM : y ≤ M := by dsimp [M]; omega
    have hMmax : (M : ℚ) ≤ 3 * ((j : ℚ) - 1) := by rw [hM]; linarith
    apply (div_le_iff₀ (quaternaryPredecessorSize_pos hyQ)).mp
    calc
      _ ≤ curveRatio j M := curveRatio_le_of_le hj hjy hyM hMmax
      _ = _ := by
        unfold curveRatio
        rw [shiftedTernarySize, ite_eq_left hjM, hM]
        unfold ternarySize quaternaryPredecessorSize
        field_simp [ne_of_gt ha3, ne_of_gt ha2, ne_of_gt ha1]
        ring
  · rw [shiftedTernarySize, ite_eq_right hjy]
    have hx2 : 0 ≤ (a : ℚ) - j - 2 := by linarith
    have hx1 : 0 ≤ (a : ℚ) - j - 1 := by linarith
    have hp := (quaternaryPredecessorSize_pos hyQ).le
    positivity

private theorem curve_revised_budget_end {a h x L : ℚ} (ha : 4 ≤ a) (hh : -2 ≤ h)
    (hx : 3 ≤ x) (hxa : x ≤ a)
    (hxbound : (x - 1) * (3 * a + 2 * h + 3) < (a - 2) * (a - 7 - 2 * h))
    (hloss : L ≤ (a * curvePolynomial a h / 6) *
      (3 * (x - 2) * (x - 1) / ((a - 3) * (a - 2) * (a - 1)))) :
    a * (a - x) + ternarySize (a - x) - 1 + L ≤ curveSize a h := by
  let t := 2 * a + h
  let D := 3 * a + 2 * h + 3
  let u := h + 2
  let R := 3 * (x - 2) * (x - 1) / ((a - 3) * (a - 2) * (a - 1))
  have ha₃ : 0 < a - 3 := by linarith
  have ha₂ : 0 < a - 2 := by linarith
  have ha₁ : 0 < a - 1 := by linarith
  have ha₀ : 0 ≤ a := by linarith
  have hx₂ : 0 ≤ x - 2 := by linarith
  have hx₁ : 0 ≤ x - 1 := by linarith
  have ht : 0 ≤ t := by dsimp [t]; linarith
  have hD : 0 ≤ D := by dsimp [D]; linarith
  have hu : 0 ≤ u := by dsimp [u]; linarith
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hB : 2 * (a * curvePolynomial a h / 6) ≤ t * curveSize a h := by
    have hpos : 0 ≤ a * (a - 1) * (4 * a + 3 * h + 4) / 6 := by
      have hpos' : 0 ≤ 4 * a + 3 * h + 4 := by linarith
      positivity
    have heq : t * curveSize a h - 2 * (a * curvePolynomial a h / 6) =
        a * (a - 1) * (4 * a + 3 * h + 4) / 6 := by
      unfold t curveSize curvePolynomial
      ring
    linarith
  have htbound : t * (a - 7 - 2 * h) ≤ 2 * (a - 1) * (a - 3) := by
    have heq : t * (a - 7 - 2 * h) = 2 * (a - 1) * (a - 3) - u * D := by
      unfold t u D
      ring
    rw [heq]
    exact sub_le_self _ (mul_nonneg hu hD)
  have hfinal : 2 * L ≤ 3 * a * (x - 2) := calc
    _ ≤ (2 * (a * curvePolynomial a h / 6)) * R := by
      change L ≤ (a * curvePolynomial a h / 6) * R at hloss
      linarith
    _ ≤ (t * curveSize a h) * R := mul_le_mul_of_nonneg_right hB hR
    _ = (3 * a * (x - 2) * t / (2 * ((a - 3) * (a - 2) * (a - 1)))) * ((x - 1) * D) := by
      unfold curveSize R D
      field_simp [ne_of_gt ha₃, ne_of_gt ha₂, ne_of_gt ha₁]
    _ ≤ (3 * a * (x - 2) * t / (2 * ((a - 3) * (a - 2) * (a - 1)))) *
        ((a - 2) * (a - 7 - 2 * h)) := mul_le_mul_of_nonneg_left hxbound.le (by positivity)
    _ = (3 * a * (x - 2) / (2 * (a - 1) * (a - 3))) * (t * (a - 7 - 2 * h)) := by
      field_simp [ne_of_gt ha₃, ne_of_gt ha₂, ne_of_gt ha₁]
    _ ≤ (3 * a * (x - 2) / (2 * (a - 1) * (a - 3))) * (2 * (a - 1) * (a - 3)) :=
      mul_le_mul_of_nonneg_left htbound (by positivity)
    _ = _ := by
      field_simp [ne_of_gt ha₃, ne_of_gt ha₁]
  have hmargin : 0 ≤ 2 * a * u + (a + 2 - x) * (x - 1) + 3 * a + 2 := by
    have hax : 0 ≤ a + 2 - x := by linarith
    positivity
  have heq : 2 * (curveSize a h - (a * (a - x) + ternarySize (a - x) - 1)) =
      3 * a * (x - 2) + (2 * a * u + (a + 2 - x) * (x - 1) + 3 * a + 2) := by
    unfold curveSize ternarySize u
    ring
  linarith

/-- Lemma 6.2. A stratum meeting the retained rank budget has total
contraction loss bounded by the degree-`t` curve piece and the annihilator
parameter count. -/
theorem curve_numerics {a j m n : ℕ} {y : ℕ → ℕ} {h : ℚ}
    (hy : ∀ ⦃i k⦄, i ≤ k → k < n → y k ≤ y i)
    (hypos : ∀ i < n, 1 ≤ y i) (hymax : ∀ i < n, y i + 3 ≤ a)
    (hmn : m < n) (hj : 1 ≤ j) (hjm : j ≤ y m) (hh : -2 ≤ h)
    (hprefix : curveSize a h ≤ ∑ i ∈ Finset.range (m + 1), ternarySize (y i))
    (hstrata : (∑ i ∈ Finset.range m, (2 * (y i : ℚ) + 3 - j)) <
      2 * (a : ℚ) + j + 3)
    (hprev : (∑ i ∈ Finset.range n, quaternaryPredecessorSize (y i)) <
      a * curvePolynomial a h / 6) :
    (a : ℚ) * j + ternarySize j - 1 +
      (∑ i ∈ Finset.range n, shiftedTernarySize (y i) j) ≤ curveSize a h := by
  have hja : j + 3 ≤ a := by have := hymax m hmn; omega
  have hjQ : (1 : ℚ) ≤ j := by exact_mod_cast hj
  have hjaQ : (j : ℚ) + 3 ≤ a := by exact_mod_cast hja
  have haQ : (4 : ℚ) ≤ a := by exact_mod_cast (show 4 ≤ a by omega)
  let x : ℚ := (a : ℚ) - j
  let R := 3 * (x - 2) * (x - 1) / (((a : ℚ) - 3) * (a - 2) * (a - 1))
  have hx : 3 ≤ x := by dsimp [x]; linarith
  have hxa : x ≤ a := by dsimp [x]; linarith
  obtain ⟨hgap, hxbound⟩ := curve_retained_gap hy hymax hmn hj hjm hh hprefix hstrata
  have hR : 0 ≤ R := by
    have h₁ : 0 ≤ x - 2 := by linarith
    have h₂ : 0 ≤ x - 1 := by linarith
    have h₃ : 0 < (a : ℚ) - 3 := by linarith
    have h₄ : 0 < (a : ℚ) - 2 := by linarith
    have h₅ : 0 < (a : ℚ) - 1 := by linarith
    dsimp [R]
    positivity
  have hloss : (∑ i ∈ Finset.range n, shiftedTernarySize (y i) j) ≤
      (a * curvePolynomial a h / 6) * R := by
    calc
      _ ≤ ∑ i ∈ Finset.range n, R * quaternaryPredecessorSize (y i) := by
        apply Finset.sum_le_sum
        intro i hi
        have hin := Finset.mem_range.mp hi
        exact curveRatio_endpoint hj hja (hypos i hin) (hymax i hin) hxbound
      _ = R * (∑ i ∈ Finset.range n, quaternaryPredecessorSize (y i)) :=
        (Finset.mul_sum _ _ _).symm
      _ ≤ R * (a * curvePolynomial a h / 6) := mul_le_mul_of_nonneg_left hprev.le hR
      _ = _ := mul_comm _ _
  have h := curve_revised_budget_end haQ hh hx hxa hgap hloss
  rwa [show (a : ℚ) - x = j by dsimp [x]; ring] at h

end FrobergFour.Mixed

module

public import FrobergFour.Mixed.GradedTopMultiplication
public import FrobergFour.Mixed.Multiplication
public import Mathlib.Algebra.MvPolynomial.Division
public import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
public import Mathlib.Algebra.MvPolynomial.Nilpotent
public import Mathlib.RingTheory.Coprime.Lemmas
public import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.Tactic.Ring

/-! Socle concentration in a binary complete intersection, by comparing the two relations
obtained from multiplication by the variables. -/

@[expose] public section

noncomputable section

namespace FrobergFourMixed

open MvPolynomial

variable {K : Type*} [Field K]

private theorem exists_binary_cofactors {a b u : ℕ} (f : Forms K 2 a) (g : Forms K 2 b)
    (h : Forms K 2 u) (hh : h.val ∈ Ideal.span {f.val, g.val}) :
    ∃ A : Multipliers K 2 a u, ∃ B : Multipliers K 2 b u, f.val * A.val + g.val * B.val = h.val := by
  obtain ⟨p, q, hpq⟩ := Ideal.mem_span_pair.mp hh
  refine ⟨projectMultiplier a u p, projectMultiplier b u q, ?_⟩
  simpa only [mul_comm p f.val, mul_comm q g.val, map_add, homogeneousComponent_mul_project,
    homogeneousComponent_eq_self h.property] using congrArg (homogeneousComponent u) hpq

private theorem zero_of_binary_syzygy_degree {a b t : ℕ} (g : Forms K 2 b)
    (hg : g.val ≠ 0) (ht : t + 2 < a + b) (A C : Multipliers K 2 a (t + 1))
    (hdiv : g.val ∣ X 1 * A.val - X 0 * C.val) : X 1 * A.val - X 0 * C.val = 0 := by
  by_cases ha : a ≤ t + 1
  · by_contra hn
    have hA : A.val.IsHomogeneous (t + 1 - a) := by simpa [Multipliers, ha] using A.property
    have hC : C.val.IsHomogeneous (t + 1 - a) := by simpa [Multipliers, ha] using C.property
    have hhom : (X 1 * A.val - X 0 * C.val).IsHomogeneous (1 + (t + 1 - a)) :=
      ((isHomogeneous_X K (1 : Fin 2)).mul hA).sub ((isHomogeneous_X K (0 : Fin 2)).mul hC)
    have hle := totalDegree_le_of_dvd_of_isDomain hdiv hn
    rw [g.property.totalDegree hg, hhom.totalDegree hn] at hle
    omega
  · have hA : A.val = 0 := by simpa [Multipliers, ha] using A.property
    have hC : C.val = 0 := by simpa [Multipliers, ha] using C.property
    simp [hA, hC]

/-- Any homogeneous class in a binary complete intersection which is killed by both
variables below the socle degree is already zero. -/
theorem binaryCI_mem_of_variables_mul_mem {a b t : ℕ}
    (f : Forms K 2 a) (g : Forms K 2 b) (hg : g.val ≠ 0)
    (hrel : IsRelPrime f.val g.val) (ht : t + 2 < a + b) (p : Forms K 2 t)
    (hx : X 0 * p.val ∈ Ideal.span {f.val, g.val})
    (hy : X 1 * p.val ∈ Ideal.span {f.val, g.val}) : p.val ∈ Ideal.span {f.val, g.val} := by
  let px : Forms K 2 (t + 1) := ⟨X 0 * p.val, by
    simpa [Nat.add_comm] using (isHomogeneous_X K (0 : Fin 2)).mul p.property⟩
  let py : Forms K 2 (t + 1) := ⟨X 1 * p.val, by
    simpa [Nat.add_comm] using (isHomogeneous_X K (1 : Fin 2)).mul p.property⟩
  obtain ⟨A, B, hAB⟩ := exists_binary_cofactors f g px hx
  obtain ⟨C, D, hCD⟩ := exists_binary_cofactors f g py hy
  have hAB' : f.val * A.val + g.val * B.val = X 0 * p.val := hAB
  have hCD' : f.val * C.val + g.val * D.val = X 1 * p.val := hCD
  have hsyzygy : f.val * (X 1 * A.val - X 0 * C.val) +
      g.val * (X 1 * B.val - X 0 * D.val) = 0 := by
    calc
      _ = X 1 * (f.val * A.val + g.val * B.val) - X 0 * (f.val * C.val + g.val * D.val) := by ring
      _ = 0 := by rw [hAB', hCD']; ring
  have hdvd : g.val ∣ f.val * (X 1 * A.val - X 0 * C.val) := by
    refine ⟨-(X 1 * B.val - X 0 * D.val), ?_⟩
    rw [mul_neg, eq_neg_iff_add_eq_zero]
    exact hsyzygy
  have hA := zero_of_binary_syzygy_degree g hg ht A C (hrel.symm.dvd_of_dvd_mul_left hdvd)
  have hB : X 1 * B.val - X 0 * D.val = 0 :=
    (mul_eq_zero.mp (by simpa [hA] using hsyzygy)).resolve_left hg
  have hxy : ¬ (X (0 : Fin 2) : Poly K 2) ∣ X 1 := by simp
  have hdivA : (X (0 : Fin 2) : Poly K 2) ∣ A.val :=
    ((X_dvd_mul_iff).mp (show (X (0 : Fin 2) : Poly K 2) ∣ X 1 * A.val from
      ⟨C.val, sub_eq_zero.mp hA⟩)).resolve_left hxy
  have hdivB : (X (0 : Fin 2) : Poly K 2) ∣ B.val :=
    ((X_dvd_mul_iff).mp (show (X (0 : Fin 2) : Poly K 2) ∣ X 1 * B.val from
      ⟨D.val, sub_eq_zero.mp hB⟩)).resolve_left hxy
  obtain ⟨A', hA'⟩ := hdivA
  obtain ⟨B', hB'⟩ := hdivB
  refine Ideal.mem_span_pair.mpr ⟨A', B', mul_left_cancel₀ (X_ne_zero (R := K) (0 : Fin 2)) ?_⟩
  calc
    _ = f.val * (X 0 * A') + g.val * (X 0 * B') := by ring
    _ = _ := by rwa [← hA', ← hB']

private def binaryCIMap {a b : ℕ} (f : Forms K 2 a) (g : Forms K 2 b) (t : ℕ) :
    (Multipliers K 2 a t × Multipliers K 2 b t) →ₗ[K] Forms K 2 t :=
  (multiplyForm f).comp (LinearMap.fst _ _ _) + (multiplyForm g).comp (LinearMap.snd _ _ _)

private theorem binaryCIMap_injective {a b t : ℕ} (f : Forms K 2 a) (g : Forms K 2 b)
    (hg : g.val ≠ 0) (hrel : IsRelPrime f.val g.val) (ht : t < a + b) :
    Function.Injective (binaryCIMap f g t) := by
  apply (injective_iff_map_eq_zero _).mpr
  rintro ⟨A, B⟩ h
  have hsum : f.val * A.val + g.val * B.val = 0 := congrArg Subtype.val h
  have hdvd : g.val ∣ f.val * A.val := ⟨-B.val, by
    rw [mul_neg, eq_neg_iff_add_eq_zero]
    exact hsum⟩
  have hA : A.val = 0 := by
    by_cases hle : a ≤ t
    · by_contra hne
      have hhom : A.val.IsHomogeneous (t - a) := by simpa [Multipliers, hle] using A.property
      have hdeg := totalDegree_le_of_dvd_of_isDomain (hrel.symm.dvd_of_dvd_mul_left hdvd) hne
      rw [g.property.totalDegree hg, hhom.totalDegree hne] at hdeg
      omega
    · simpa [Multipliers, hle] using A.property
  have hB : B.val = 0 := (mul_eq_zero.mp (by simpa [hA] using hsum)).resolve_left hg
  exact Prod.ext (Subtype.ext hA) (Subtype.ext hB)

private theorem binaryCIMap_range_eq_ker {a b : ℕ} (f : Forms K 2 a) (g : Forms K 2 b) (t : ℕ) :
    (binaryCIMap f g t).range =
      (formToRingQuotient K 2 (Ideal.span {f.val, g.val}) t).ker := by
  ext p
  change (∃ ab, binaryCIMap f g t ab = p) ↔
    Ideal.Quotient.mk (Ideal.span {f.val, g.val}) p.val = 0
  rw [Ideal.Quotient.eq_zero_iff_mem]
  constructor
  · rintro ⟨⟨A, B⟩, rfl⟩
    exact Ideal.mem_span_pair.mpr ⟨A.val, B.val, by
      change A.val * f.val + B.val * g.val = f.val * A.val + g.val * B.val
      rw [mul_comm A.val, mul_comm B.val]⟩
  · intro hp
    obtain ⟨A, B, h⟩ := exists_binary_cofactors f g p hp
    exact ⟨(A, B), Subtype.ext h⟩

private theorem finrank_binary_multiplier (d t : ℕ) :
    Module.finrank K (Multipliers K 2 d t) = t + 1 - d := by
  rw [finrank_multipliers]
  split_ifs with h
  · rw [show 2 + (t - d) - 1 = (t - d) + 1 by omega, Nat.choose_succ_self_right]
    omega
  · omega

private theorem binaryCI_euler_before_syzygies {a b t : ℕ} (f : Forms K 2 a) (g : Forms K 2 b)
    (hg : g.val ≠ 0) (hrel : IsRelPrime f.val g.val) (ht : t < a + b) :
    hilbertFunction K 2 (Ideal.span {f.val, g.val}) t + (t + 1 - a) + (t + 1 - b) = t + 1 := by
  let q := formToRingQuotient K 2 (Ideal.span {f.val, g.val}) t
  have h := q.finrank_range_add_finrank_ker
  change hilbertFunction K 2 (Ideal.span {f.val, g.val}) t +
    Module.finrank K (formToRingQuotient K 2 (Ideal.span {f.val, g.val}) t).ker =
      Module.finrank K (Forms K 2 t) at h
  rw [← binaryCIMap_range_eq_ker f g, LinearMap.finrank_range_of_inj
    (binaryCIMap_injective f g hg hrel ht), Module.finrank_prod,
    finrank_binary_multiplier, finrank_binary_multiplier, finrank_forms,
    show 2 + t - 1 = t + 1 by omega, Nat.choose_succ_self_right, ← Nat.add_assoc] at h
  exact h

/-- A coprime binary complete intersection of positive degrees has a one-dimensional
degree `a + b - 2` and is zero in every higher degree. -/
theorem binaryCI_hilbert_top {a b : ℕ} (f : Forms K 2 a) (g : Forms K 2 b)
    (ha : 0 < a) (hb : 0 < b) (hg : g.val ≠ 0) (hrel : IsRelPrime f.val g.val) :
    hilbertFunction K 2 (Ideal.span {f.val, g.val}) (a + b - 2) = 1 ∧
      ∀ t : ℕ, a + b - 2 < t → hilbertFunction K 2 (Ideal.span {f.val, g.val}) t = 0 := by
  have hs := binaryCI_euler_before_syzygies f g hg hrel (show a + b - 2 < a + b by omega)
  have hu := binaryCI_euler_before_syzygies f g hg hrel (show a + b - 1 < a + b by omega)
  refine ⟨by omega, ?_⟩
  intro t ht
  exact hilbertFunction_zero_of_le _ (show a + b - 1 ≤ t by omega) (by omega)

/-- The finite-length test for two binary forms excludes a common factor:
it puts both coordinate powers in the ideal. -/
theorem binaryCI_coprime_of_hilbert_zero {a b t : ℕ} (f : Forms K 2 a) (g : Forms K 2 b)
    (ha : 0 < a) (hb : 0 < b)
    (hzero : hilbertFunction K 2 (Ideal.span {f.val, g.val}) t = 0) :
    f.val ≠ 0 ∧ g.val ≠ 0 ∧ IsRelPrime f.val g.val := by
  have hprime : Prime (X (0 : Fin 2) : Poly K 2) := X_prime
  have Xcoprime : IsRelPrime (X (0 : Fin 2) : Poly K 2) (X 1) :=
    (hprime.irreducible.isRelPrime_iff_not_dvd).mpr (by simp)
  have hcontains := (hilbertFunction_eq_zero_iff _ t).mp hzero
  have hp (i : Fin 2) : (X i : Poly K 2) ^ t ∈ Ideal.span {f.val, g.val} :=
    hcontains ⟨X i ^ t, isHomogeneous_X_pow i t⟩
  have hrel : IsRelPrime f.val g.val := by
    intro z hz1 hz2
    have hspan : Ideal.span {f.val, g.val} ≤ Ideal.span {z} := by
      apply Ideal.span_le.mpr
      intro w hw
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
      rcases hw with rfl | rfl
      · exact Ideal.mem_span_singleton.mpr hz1
      · exact Ideal.mem_span_singleton.mpr hz2
    exact ((Xcoprime.pow_left (m := t)).pow_right (n := t))
      (Ideal.mem_span_singleton.mp (hspan (hp 0)))
      (Ideal.mem_span_singleton.mp (hspan (hp 1)))
  refine ⟨?_, ?_, hrel⟩
  · intro hf
    have hu : IsUnit g.val := hrel (hf.symm ▸ dvd_zero g.val) (dvd_refl _)
    exact (by omega : b ≠ 0)
      ((g.property.totalDegree hu.ne_zero).symm.trans (isUnit_iff_totalDegree_of_isReduced.mp hu).2)
  · intro hg
    have hu : IsUnit f.val := hrel (dvd_refl _) (hg.symm ▸ dvd_zero f.val)
    exact (by omega : a ≠ 0)
      ((f.property.totalDegree hu.ne_zero).symm.trans (isUnit_iff_totalDegree_of_isReduced.mp hu).2)

/-- Multiplication into the top degree of a binary complete intersection is
nondegenerate in every complementary pair of degrees. -/
theorem binaryCI_exists_top_multiplier {a b t : ℕ} (f : Forms K 2 a) (g : Forms K 2 b)
    (hg : g.val ≠ 0) (hrel : IsRelPrime f.val g.val) (ht : t ≤ a + b - 2)
    (p : Forms K 2 t) (hp : p.val ∉ Ideal.span {f.val, g.val}) :
    ∃ q : Forms K 2 (a + b - 2 - t), p.val * q.val ∉ Ideal.span {f.val, g.val} := by
  let I : Ideal (Poly K 2) := Ideal.span {f.val, g.val}
  let φ := Ideal.Quotient.mk I
  have hbelow : ∀ i : ℕ, i < a + b - 2 → ∀ x : Forms K 2 i, φ x.val ≠ 0 →
      ∃ y : Forms K 2 1, φ x.val * φ y.val ≠ 0 := by
    intro i hi x hx
    by_contra! hall
    apply hx
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    apply binaryCI_mem_of_variables_mul_mem f g hg hrel (by omega) x
    · apply Ideal.Quotient.eq_zero_iff_mem.mp
      rw [map_mul, mul_comm]
      exact hall ⟨X 0, isHomogeneous_X K 0⟩
    · apply Ideal.Quotient.eq_zero_iff_mem.mp
      rw [map_mul, mul_comm]
      exact hall ⟨X 1, isHomogeneous_X K 1⟩
  have hp' : φ p.val ≠ 0 := fun h => hp (Ideal.Quotient.eq_zero_iff_mem.mp h)
  obtain ⟨q, hq⟩ := exists_top_homogeneous_multiplier
    (homogeneousSubmodule (Fin 2) K) φ (a + b - 2) hbelow t ht p hp'
  refine ⟨q, fun h => hq ?_⟩
  rw [← map_mul]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr h

end FrobergFourMixed

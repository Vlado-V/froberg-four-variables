module

public import FrobergFour.Mixed.GradedTopMultiplication
public import FrobergFour.Mixed.ResiduePairing
public import Mathlib.RingTheory.GradedAlgebra.HomogeneousLocalization
public import Mathlib.RingTheory.Ideal.Quotient.Operations

/-! The filtration by degree of the numerator on a standard homogeneous localization. -/

@[expose] public section

noncomputable section

namespace FrobergFourMixed

variable {K P : Type*} [Field K] [CommRing P] [Algebra K P]
variable (G : ℕ → Submodule K P) [GradedAlgebra G] {L : P}

open HomogeneousLocalization

/-- The coefficient field acts on degree-zero homogeneous fractions. -/
@[instance_reducible] def homogeneousAwayAlgebra (L : P) : Algebra K (Away G L) :=
  ((fromZeroRingHom G (Submonoid.powers L)).comp (algebraMap K (G 0))).toAlgebra

attribute [local instance] homogeneousAwayAlgebra

/-- Identify a degree-`i` form with its value divided by `L ^ i` on this chart. -/
def dehomogenize (hL : L ∈ G 1) (i : ℕ) : G i →ₗ[K] Away G L where
  toFun x := Away.mk G hL i x (by simp)
  map_add' x y := by
    apply val_injective
    simp [val_add, Localization.add_mk_self]
  map_smul' c x := by
    apply val_injective
    rw [Algebra.smul_def, val_mul]
    change Localization.mk ((c • x : G i) : P) _ =
      Localization.mk (algebraMap K P c) 1 * Localization.mk (x : P) _
    simp [Localization.mk_mul, Algebra.smul_def]

@[simp] theorem val_dehomogenize (hL : L ∈ G 1) (i : ℕ) (x : G i) :
    (dehomogenize G hL i x).val =
      Localization.mk (S := Submonoid.powers L) (x : P) ⟨L ^ i, ⟨i, rfl⟩⟩ := rfl

theorem dehomogenize_eq_iff (hL : L ∈ G 1) (hreg : L ∈ nonZeroDivisors P)
    (i j : ℕ) (x : G i) (y : G j) :
    dehomogenize G hL i x = dehomogenize G hL j y ↔ (x : P) * L ^ j = L ^ i * (y : P) := by
  rw [ext_iff_val, val_dehomogenize, val_dehomogenize, Localization.mk_eq_mk_iff]
  exact Localization.r_iff_of_le_nonZeroDivisors (Submonoid.powers_le.mpr hreg) _ _ _ _

theorem dehomogenize_injective (hL : L ∈ G 1) (hreg : L ∈ nonZeroDivisors P) (i : ℕ) :
    Function.Injective (dehomogenize G hL i) := by
  intro x y hxy
  have hpow : L ^ i ∈ nonZeroDivisors P := (nonZeroDivisors P).pow_mem hreg i
  apply Subtype.ext
  have h := (dehomogenize_eq_iff G hL hreg i i x y).mp hxy
  rw [mul_comm (x : P), ← sub_eq_zero, ← mul_sub] at h
  exact sub_eq_zero.mp (mem_nonZeroDivisors_iff_left.mp hpow _ h)

theorem dehomogenize_mul (hL : L ∈ G 1) (i j : ℕ) (x : G i) (y : G j) :
    dehomogenize G hL i x * dehomogenize G hL j y =
      dehomogenize G hL (i + j) ⟨(x : P) * (y : P), SetLike.mul_mem_graded x.2 y.2⟩ := by
  apply val_injective
  simp only [val_mul, val_dehomogenize, Localization.mk_mul, pow_add]
  rfl

/-- Multiplication by `L` advances one degree without changing the homogeneous chart value. -/
def gradeStep (hL : L ∈ G 1) (i : ℕ) : G i →ₗ[K] G (i + 1) :=
  ((LinearMap.mul K P L).comp (G i).subtype).codRestrict (G (i + 1)) fun x => by
    simpa [Nat.add_comm] using SetLike.mul_mem_graded hL x.property

@[simp] theorem gradeStep_coe (hL : L ∈ G 1) (i : ℕ) (x : G i) :
    (gradeStep G hL i x : P) = L * (x : P) := rfl

@[simp] theorem dehomogenize_gradeStep (hL : L ∈ G 1) (i : ℕ) (x : G i) :
    dehomogenize G hL (i + 1) (gradeStep G hL i x) = dehomogenize G hL i x := by
  apply val_injective
  simp only [val_dehomogenize, gradeStep_coe, Localization.mk_eq_mk_iff]
  apply Localization.r_of_eq
  simp [pow_succ, mul_assoc, mul_comm, mul_left_comm]

/-- The degree filtration, with all negative levels zero. -/
def dehomogeneousPiece (hL : L ∈ G 1) (i : ℤ) : Submodule K (Away G L) :=
  if 0 ≤ i then (dehomogenize G hL i.toNat).range else ⊥

@[simp] theorem dehomogeneousPiece_nat (hL : L ∈ G 1) (i : ℕ) :
    dehomogeneousPiece G hL i = (dehomogenize G hL i).range := by
  simp [dehomogeneousPiece]

theorem dehomogeneousPiece_mono (hL : L ∈ G 1) :
    Monotone (dehomogeneousPiece G hL) := by
  have hnat : Monotone fun i : ℕ => (dehomogenize G hL i).range := by
    apply monotone_nat_of_le_succ
    rintro i _ ⟨x, rfl⟩
    exact ⟨gradeStep G hL i x, dehomogenize_gradeStep G hL i x⟩
  intro i j hij
  by_cases hi : 0 ≤ i
  · have hj : 0 ≤ j := hi.trans hij
    simpa only [dehomogeneousPiece, ite_eq_left hi, ite_eq_left hj] using
      hnat (Int.toNat_le_toNat hij)
  · simp [dehomogeneousPiece, hi]

theorem dehomogeneousPiece_mul (hL : L ∈ G 1) {i j : ℤ} {x y : Away G L}
    (hx : x ∈ dehomogeneousPiece G hL i) (hy : y ∈ dehomogeneousPiece G hL j) :
    x * y ∈ dehomogeneousPiece G hL (i + j) := by
  by_cases hi : 0 ≤ i
  · by_cases hj : 0 ≤ j
    · simp only [dehomogeneousPiece, ite_eq_left hi, ite_eq_left hj] at hx hy
      obtain ⟨a, rfl⟩ := hx
      obtain ⟨b, rfl⟩ := hy
      rw [dehomogeneousPiece, ite_eq_left (add_nonneg hi hj), Int.toNat_add hi hj]
      exact ⟨_, (dehomogenize_mul G hL _ _ a b).symm⟩
    · have hy0 : y = 0 := by simpa [dehomogeneousPiece, hj] using hy
      simp [hy0]
  · have hx0 : x = 0 := by simpa [dehomogeneousPiece, hi] using hx
    simp [hx0]

/-- The preceding filtration piece corresponds exactly to multiples of `L` in the next grade. -/
theorem dehomogenize_mem_previous_iff (hL : L ∈ G 1) (hreg : L ∈ nonZeroDivisors P)
    (i : ℕ) (x : G (i + 1)) :
    dehomogenize G hL (i + 1) x ∈ dehomogeneousPiece G hL i ↔
      x ∈ (gradeStep G hL i).range := by
  rw [dehomogeneousPiece_nat]
  constructor
  · rintro ⟨y, hy⟩
    exact ⟨y, dehomogenize_injective G hL hreg _ (by simpa using hy)⟩
  · rintro ⟨y, rfl⟩
    exact ⟨y, (dehomogenize_gradeStep G hL i y).symm⟩

/-- Once the quotient by `L` vanishes above degree `s`, the degree-`s` piece fills the chart. -/
theorem dehomogeneousPiece_top (hL : L ∈ G 1) (s : ℕ)
    (hstable : ∀ i : ℕ, s ≤ i → Function.Surjective (gradeStep G hL i)) :
    dehomogeneousPiece G hL s = ⊤ := by
  have hsame : ∀ i : ℕ, s ≤ i →
      (dehomogenize G hL i).range = (dehomogenize G hL s).range := by
    intro i hi
    induction i, hi using Nat.le_induction with
    | base => rfl
    | succ i hi ih =>
      rw [← ih]
      apply le_antisymm
      · rintro _ ⟨x, rfl⟩
        obtain ⟨y, rfl⟩ := hstable i hi x
        exact ⟨y, (dehomogenize_gradeStep G hL i y).symm⟩
      · simpa only [dehomogeneousPiece_nat] using dehomogeneousPiece_mono G hL
          (show (i : ℤ) ≤ ((i + 1 : ℕ) : ℤ) by omega)
  apply top_unique
  intro x _
  obtain ⟨i, a, ha, rfl⟩ := Away.mk_surjective G hL x
  let a' : G i := ⟨a, by simpa using ha⟩
  have hx : Away.mk G hL i a ha ∈ dehomogeneousPiece G hL i := by
    rw [dehomogeneousPiece_nat]
    exact ⟨a', rfl⟩
  obtain h | h := le_total i s
  · exact dehomogeneousPiece_mono G hL (show (i : ℤ) ≤ s by exact_mod_cast h) hx
  · rw [dehomogeneousPiece_nat] at hx ⊢
    rw [← hsame i h]
    exact hx

/-- The map from homogeneous forms to their images in the Artinian reduction. -/
def reductionMap (L : P) (i : ℕ) : G i →ₗ[K] P ⧸ Ideal.span {L} :=
  (Ideal.Quotient.mkₐ K (Ideal.span {L})).toLinearMap.comp (G i).subtype

omit [GradedAlgebra G] in
@[simp] theorem reductionMap_apply (L : P) (i : ℕ) (x : G i) :
    reductionMap G L i x = Ideal.Quotient.mk (Ideal.span {L}) (x : P) := rfl

theorem gradeStep_range_eq_ker (hL : L ∈ G 1) (i : ℕ) :
    (gradeStep G hL i).range = (reductionMap G L (i + 1)).ker := by
  ext x
  simp only [LinearMap.mem_ker, reductionMap_apply, Ideal.Quotient.eq_zero_iff_mem,
    Ideal.mem_span_singleton]
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨y, gradeStep_coe G hL i y⟩
  · rintro ⟨a, ha⟩
    refine ⟨DirectSum.decompose G a i, Subtype.ext ?_⟩
    rw [gradeStep_coe, ← DirectSum.coe_decompose_mul_add_of_left_mem G hL, Nat.add_comm, ← ha]
    exact DirectSum.decompose_of_mem_same G x.2

theorem reductionMap_injective_zero (hL : L ∈ G 1) :
    Function.Injective (reductionMap G L 0) := by
  apply LinearMap.ker_eq_bot.mp
  apply le_antisymm _ bot_le
  intro x hx
  simp only [LinearMap.mem_ker, reductionMap_apply, Ideal.Quotient.eq_zero_iff_mem,
    Ideal.mem_span_singleton] at hx
  obtain ⟨a, ha⟩ := hx
  have hzero : (DirectSum.decompose G (L * a) 0 : P) = 0 :=
    DirectSum.coe_decompose_mul_of_left_mem_of_not_le G hL (by decide)
  rw [← ha, DirectSum.decompose_of_mem_same G x.2] at hzero
  simpa only [Submodule.mem_bot] using (Subtype.ext hzero : x = 0)

theorem dehomogenize_mem_previous_iff_reduction_zero (hL : L ∈ G 1)
    (hreg : L ∈ nonZeroDivisors P) (i : ℕ) (x : G i) :
    dehomogenize G hL i x ∈ dehomogeneousPiece G hL ((i : ℤ) - 1) ↔
      reductionMap G L i x = 0 := by
  cases i with
  | zero =>
    have hzero : dehomogeneousPiece G hL (-1) = ⊥ := by simp [dehomogeneousPiece]
    rw [Nat.cast_zero, zero_sub, hzero, Submodule.mem_bot,
      LinearMap.map_eq_zero_iff _ (dehomogenize_injective G hL hreg 0),
      LinearMap.map_eq_zero_iff _ (reductionMap_injective_zero G hL)]
  | succ i =>
    rw [show ((i + 1 : ℕ) : ℤ) - 1 = (i : ℤ) by omega,
      dehomogenize_mem_previous_iff G hL hreg, gradeStep_range_eq_ker G hL,
      LinearMap.mem_ker]

/-- A zero degree in the Artinian reduction makes multiplication by `L` onto
the corresponding degree of the homogeneous coordinate ring. -/
theorem gradeStep_surjective_of_reduction_zero (hL : L ∈ G 1) (i : ℕ)
    (h : reductionMap G L (i + 1) = 0) : Function.Surjective (gradeStep G hL i) := by
  rw [← LinearMap.range_eq_top, gradeStep_range_eq_ker G hL, h, LinearMap.ker_zero]

/-- The top filtration quotient has the dimension of the same degree of the
Artinian reduction. -/
theorem finrank_dehomogeneousPiece_quotient (hL : L ∈ G 1) (hreg : L ∈ nonZeroDivisors P)
    (s : ℕ) (hsurj : Function.Surjective (dehomogenize G hL s)) :
    Module.finrank K (Away G L ⧸ dehomogeneousPiece G hL ((s : ℤ) - 1)) =
      Module.finrank K (reductionMap G L s).range := by
  let W := dehomogeneousPiece G hL ((s : ℤ) - 1)
  let e := LinearEquiv.ofBijective (dehomogenize G hL s)
    ⟨dehomogenize_injective G hL hreg s, hsurj⟩
  have hcomap : W.comap (dehomogenize G hL s) = (reductionMap G L s).ker := by
    ext x
    exact dehomogenize_mem_previous_iff_reduction_zero G hL hreg s x
  have hmap : (reductionMap G L s).ker.map (e : G s →ₗ[K] Away G L) = W := by
    change (reductionMap G L s).ker.map (dehomogenize G hL s) = W
    rw [← hcomap, Submodule.map_comap_eq_of_surjective hsurj]
  exact (Submodule.Quotient.equiv _ W e hmap).finrank_eq.symm.trans
    (reductionMap G L s).quotKerEquivRange.finrank_eq

private theorem dehomogenize_mul_of_add_eq (hL : L ∈ G 1) {i j k : ℕ} (h : i + j = k)
    (a : G i) (b : G j) :
    dehomogenize G hL i a * dehomogenize G hL j b =
      dehomogenize G hL k ⟨(a : P) * (b : P), h ▸ SetLike.mul_mem_graded a.2 b.2⟩ := by
  subst k
  exact dehomogenize_mul G hL i j a b

/-- If a standard graded Artinian reduction has no socle below `s`, every nonzero
homogeneous class can be multiplied into a nonzero class of degree `s`. -/
theorem exists_top_reduction_multiplier (L : P) (s : ℕ)
    (hbelow : ∀ i : ℕ, i < s → ∀ a : G i, reductionMap G L i a ≠ 0 →
      ∃ b : G 1, reductionMap G L i a * reductionMap G L 1 b ≠ 0)
    (i : ℕ) (hi : i ≤ s) (a : G i) (ha : reductionMap G L i a ≠ 0) :
    ∃ b : G (s - i), reductionMap G L i a * reductionMap G L (s - i) b ≠ 0 :=
  exists_top_homogeneous_multiplier G (Ideal.Quotient.mk (Ideal.span {L})) s hbelow i hi a ha

/-- The residue pairing on a homogeneous chart of a graded ring whose Artinian
reduction has a one-dimensional socle in degree `s` and perfect top multiplication.
The hypotheses use the actual homogeneous images in the quotient by the linear form. -/
theorem residuePairing_of_artinian_reduction (hL : L ∈ G 1) (hreg : L ∈ nonZeroDivisors P)
    (s : ℕ) [Module.Finite K (G s)]
    (hvanish : ∀ i : ℕ, s < i → reductionMap G L i = 0)
    (hsocle : Module.finrank K (reductionMap G L s).range = 1)
    (hperfect : ∀ i : ℕ, i ≤ s → ∀ a : G i, reductionMap G L i a ≠ 0 →
      ∃ b : G (s - i), reductionMap G L i a * reductionMap G L (s - i) b ≠ 0)
    (η : Module.Dual K (Away G L)) (hne : η ≠ 0)
    (hη : dehomogeneousPiece G hL ((s : ℤ) - 1) ≤ η.ker) :
    dehomogeneousPiece G hL s = ⊤ ∧
      Module.finrank K (Away G L ⧸ dehomogeneousPiece G hL ((s : ℤ) - 1)) = 1 ∧
      Function.Bijective (residuePairing η) ∧
      ∀ v : ℤ, (dehomogeneousPiece G hL v).dualAnnihilator.comap (residuePairing η) =
        dehomogeneousPiece G hL ((s : ℤ) - 1 - v) := by
  have htop := dehomogeneousPiece_top G hL s (fun i hi =>
    gradeStep_surjective_of_reduction_zero G hL i (hvanish _ (by omega)))
  have hsurj : Function.Surjective (dehomogenize G hL s) :=
    LinearMap.range_eq_top.mp (by simpa only [dehomogeneousPiece_nat] using htop)
  have hcodim := (finrank_dehomogeneousPiece_quotient G hL hreg s hsurj).trans hsocle
  let _ : Module.Finite K (Away G L) := Module.Finite.of_surjective (dehomogenize G hL s) hsurj
  refine ⟨htop, hcodim, residuePairing_perfect (dehomogeneousPiece G hL) s
    (dehomogeneousPiece_mono G hL) (by simp [dehomogeneousPiece]) htop
    (fun {_ _ _ _} hx hy => dehomogeneousPiece_mul G hL hx hy) hcodim ?_ η hne hη⟩
  intro i hi x hx hxprev
  rw [dehomogeneousPiece_nat] at hx
  obtain ⟨a, rfl⟩ := hx
  have ha : reductionMap G L i a ≠ 0 :=
    fun h => hxprev ((dehomogenize_mem_previous_iff_reduction_zero G hL hreg i a).mpr h)
  obtain ⟨b, hb⟩ := hperfect i hi a ha
  refine ⟨dehomogenize G hL (s - i) b, ?_, ?_⟩
  · rw [← Int.ofNat_sub hi, dehomogeneousPiece_nat]
    exact ⟨b, rfl⟩
  · rw [dehomogenize_mul_of_add_eq G hL (Nat.add_sub_of_le hi) a b,
      dehomogenize_mem_previous_iff_reduction_zero G hL hreg]
    simpa using hb

end FrobergFourMixed

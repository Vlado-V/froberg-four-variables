module

public import Mathlib.RingTheory.GradedAlgebra.Basic
import Lean.Elab.Tactic.Omega

/-! An elementary criterion for reaching the socle in a finite graded algebra. -/

@[expose] public section

namespace FrobergFourMixed

variable {K P Q : Type*} [Field K] [Semiring P] [Algebra K P] [Semiring Q]

/-- If no nonzero homogeneous class below `s` is annihilated by all degree-one classes,
then every nonzero homogeneous class can be multiplied to a nonzero class in degree `s`. -/
theorem exists_top_homogeneous_multiplier (G : ℕ → Submodule K P) [SetLike.GradedMonoid G]
    (φ : P →+* Q) (s : ℕ)
    (hbelow : ∀ i : ℕ, i < s → ∀ a : G i, φ a.val ≠ 0 →
      ∃ b : G 1, φ a.val * φ b.val ≠ 0)
    (i : ℕ) (hi : i ≤ s) (a : G i) (ha : φ a.val ≠ 0) :
    ∃ b : G (s - i), φ a.val * φ b.val ≠ 0 := by
  have reach : ∀ r i : ℕ, s - i = r → i ≤ s → ∀ a : G i, φ a.val ≠ 0 →
      ∃ b : G (s - i), φ a.val * φ b.val ≠ 0 := by
    intro r
    induction r with
    | zero =>
      intro i hr hi a ha
      let one : G (s - i) := ⟨1, hr.symm ▸ SetLike.GradedOne.one_mem⟩
      exact ⟨one, by simpa [one] using ha⟩
    | succ r ih =>
      intro i hr hi a ha
      obtain ⟨b, hb⟩ := hbelow i (by omega) a ha
      let ab : G (i + 1) := ⟨a.val * b.val, SetLike.mul_mem_graded a.2 b.2⟩
      have hab : φ ab.val ≠ 0 := by simpa [ab] using hb
      obtain ⟨c, hc⟩ := ih (i + 1) (by omega) (by omega) ab hab
      have hbc : 1 + (s - (i + 1)) = s - i := by omega
      let bc : G (s - i) := ⟨b.val * c.val, hbc ▸ SetLike.mul_mem_graded b.2 c.2⟩
      exact ⟨bc, by simpa [ab, bc, mul_assoc] using hc⟩
  exact reach (s - i) i rfl hi a ha

end FrobergFourMixed

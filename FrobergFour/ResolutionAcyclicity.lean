module

public import Mathlib.Algebra.Exact.Basic
public import Mathlib.RingTheory.Regular.RegularSequence
public import Mathlib.Tactic.Module

/-!
# Elementary acyclicity for a complex of length three

The arguments here isolate the regular-sequence step in the proof of exactness
of the odd alternating Pfaffian complex. No exactness theorem about Pfaffians
is assumed. Scalar null homotopies are recorded by `homologyAnnihilator`.
-/

@[expose] public section

noncomputable section

namespace FrobergFour.Resolution

open scoped Pointwise TensorProduct
open Function LinearMap RingTheory.Sequence

variable {R A B C D : Type*} [CommRing R]
  [AddCommGroup A] [AddCommGroup B] [AddCommGroup C] [AddCommGroup D]
  [Module R A] [Module R B] [Module R C] [Module R D]

/-- The scalars taking every cycle to a boundary. When `g ∘ₗ f = 0`, this
is the annihilator of the homology of `A → B → C`. -/
def homologyAnnihilator (f : A →ₗ[R] B) (g : B →ₗ[R] C) : Ideal R where
  carrier := {r | ∀ v, g v = 0 → ∃ u, f u = r • v}
  zero_mem' := by
    intro v _
    exact ⟨0, by simp⟩
  add_mem' := by
    intro r s hr hs v hv
    obtain ⟨a, ha⟩ := hr v hv
    obtain ⟨b, hb⟩ := hs v hv
    exact ⟨a + b, by rw [map_add, ha, hb, add_smul]⟩
  smul_mem' := by
    intro r s hs v hv
    obtain ⟨a, ha⟩ := hs v hv
    exact ⟨r • a, by rw [map_smul, ha, smul_eq_mul, mul_smul]⟩

@[simp] theorem mem_homologyAnnihilator
    {f : A →ₗ[R] B} {g : B →ₗ[R] C} {r : R} :
    r ∈ homologyAnnihilator f g ↔ ∀ v, g v = 0 → ∃ u, f u = r • v := Iff.rfl

/-- A scalar chain homotopy gives a scalar annihilating homology. -/
theorem mem_homologyAnnihilator_of_homotopy
    {f : A →ₗ[R] B} {g : B →ₗ[R] C} {r : R}
    (s : B →ₗ[R] A) (t : C →ₗ[R] B)
    (h : f.comp s + t.comp g = r • LinearMap.id) :
    r ∈ homologyAnnihilator f g := by
  intro v hv
  refine ⟨s v, ?_⟩
  have hh := LinearMap.congr_fun h v
  simpa [hv] using hh

/-- It suffices to produce scalar null homotopies for a generating family. -/
theorem span_le_homologyAnnihilator {ι : Type*}
    {f : A →ₗ[R] B} {g : B →ₗ[R] C} (p : ι → R)
    (h : ∀ i, p i ∈ homologyAnnihilator f g) :
    Ideal.span (Set.range p) ≤ homologyAnnihilator f g :=
  Ideal.span_le.mpr <| by rintro _ ⟨i, rfl⟩; exact h i

/-- The ideal of the coordinates of a vector kills the kernel of the
map sending a scalar to its multiple of that vector. -/
theorem span_le_annihilator_ker_vector {ι : Type*} (p : ι → R) :
    Ideal.span (Set.range p) ≤
      Module.annihilator R (LinearMap.ker (LinearMap.toSpanSingleton R (ι → R) p)) := by
  apply Ideal.span_le.mpr
  rintro _ ⟨i, rfl⟩
  apply Module.mem_annihilator.mpr
  intro a
  apply Subtype.ext
  change p i * (a : R) = 0
  have hh := congrFun a.property i
  change (a : R) * p i = 0 at hh
  simpa only [mul_comm] using hh

/-- Killing the kernel by a regular scalar proves injectivity. -/
theorem injective_of_smul_eq_zero_on_ker
    {f : A →ₗ[R] B} {x : R} (hx : IsSMulRegular A x)
    (h : ∀ a, f a = 0 → x • a = 0) : Injective f := by
  apply LinearMap.ker_eq_bot.mp
  apply eq_bot_iff.mpr
  intro a ha
  exact hx.right_eq_zero_of_smul (h a ha)

/-- Two regular scalars killing homology suffice when the preceding map
is injective. This is the upper middle exactness step for a length-three
free complex. -/
theorem exact_of_regular_pair
    {f : A →ₗ[R] B} {g : B →ₗ[R] C}
    (hf : Injective f) (hgf : g.comp f = 0) {x y : R}
    (hx : IsSMulRegular B x) (hy : IsSMulRegular (QuotSMulTop x A) y)
    (hkillx : x ∈ homologyAnnihilator f g)
    (hkilly : y ∈ homologyAnnihilator f g) : Exact f g := by
  apply LinearMap.exact_of_comp_of_mem_range hgf
  intro v hv
  obtain ⟨a, ha⟩ := hkillx v hv
  obtain ⟨b, hb⟩ := hkilly v hv
  have hab : x • b = y • a := by
    apply hf
    rw [map_smul, hb, map_smul, ha, smul_comm]
  have ha_mem : a ∈ x • (⊤ : Submodule R A) :=
    mem_of_isSMulRegular_quotient_of_smul_mem hy <| by
      rw [← hab]
      exact Submodule.smul_mem_pointwise_smul b x ⊤ (Submodule.mem_top)
  obtain ⟨c, _, hc⟩ :=
    (Submodule.mem_smul_pointwise_iff_exists a x (⊤ : Submodule R A)).mp ha_mem
  refine ⟨c, hx ?_⟩
  change x • f c = x • v
  rw [← map_smul, hc, ha]

/-- Three regular scalars killing homology suffice once the next pair is
exact. This is the lower middle exactness step for a length-three complex.
The quotient regularity assumptions are precisely the second and third
conditions of a regular sequence on its free terms. -/
theorem exact_of_regular_triple
    {f : A →ₗ[R] B} {g : B →ₗ[R] C} {h : C →ₗ[R] D}
    (hf : Injective f) (hfg : Exact f g) (hhg : h.comp g = 0) {x y z : R}
    (hx : IsSMulRegular C x) (hy : IsSMulRegular (QuotSMulTop x B) y)
    (hz : IsSMulRegular
      (A ⧸ (x • (⊤ : Submodule R A) ⊔ y • (⊤ : Submodule R A))) z)
    (hkillx : x ∈ homologyAnnihilator g h)
    (hkilly : y ∈ homologyAnnihilator g h)
    (hkillz : z ∈ homologyAnnihilator g h) : Exact g h := by
  apply LinearMap.exact_of_comp_of_mem_range hhg
  intro v hv
  obtain ⟨a, ha⟩ := hkillx v hv
  obtain ⟨b, hb⟩ := hkilly v hv
  obtain ⟨e, he⟩ := hkillz v hv
  have hcycle (r s : R) (u w : B) (hu : g u = r • v) (hw : g w = s • v) :
      g (r • w - s • u) = 0 := by
    rw [map_sub, map_smul, hw, map_smul, hu, smul_comm, sub_self]
  obtain ⟨c, hc⟩ := (hfg (x • b - y • a)).mp (hcycle x y a b ha hb)
  obtain ⟨j, hj⟩ := (hfg (x • e - z • a)).mp (hcycle x z a e ha he)
  obtain ⟨k, hk⟩ := (hfg (y • e - z • b)).mp (hcycle y z b e hb he)
  have hcz : z • c = y • j - x • k := by
    apply hf
    rw [map_smul, hc, map_sub, map_smul, hj, map_smul, hk]
    module
  have hc_mem : c ∈ x • (⊤ : Submodule R A) ⊔ y • (⊤ : Submodule R A) :=
    mem_of_isSMulRegular_quotient_of_smul_mem hz <| by
      rw [hcz]
      apply Submodule.sub_mem
      · apply (show y • (⊤ : Submodule R A) ≤ x • ⊤ ⊔ y • ⊤ from le_sup_right)
        exact Submodule.smul_mem_pointwise_smul j y ⊤ Submodule.mem_top
      · apply (show x • (⊤ : Submodule R A) ≤ x • ⊤ ⊔ y • ⊤ from le_sup_left)
        exact Submodule.smul_mem_pointwise_smul k x ⊤ Submodule.mem_top
  obtain ⟨c₁, hc₁, c₂, hc₂, hc12⟩ := Submodule.mem_sup.mp hc_mem
  obtain ⟨u, _, hu⟩ :=
    (Submodule.mem_smul_pointwise_iff_exists c₁ x (⊤ : Submodule R A)).mp hc₁
  obtain ⟨w, _, hw⟩ :=
    (Submodule.mem_smul_pointwise_iff_exists c₂ y (⊤ : Submodule R A)).mp hc₂
  have hc' : c = x • u + y • w := by rw [hu, hw, hc12]
  have hab : x • (b - f u) = y • (a + f w) := by
    have hh := hc
    rw [hc', map_add, map_smul, map_smul] at hh
    calc
      x • (b - f u) = x • b - x • f u := smul_sub _ _ _
      _ = y • (a + f w) := by
        rw [smul_add]
        calc
          x • b - x • f u = (x • b - y • a) + y • a - x • f u := by module
          _ = (x • f u + y • f w) + y • a - x • f u := by rw [← hh]
          _ = y • a + y • f w := by module
  have ha_mem : a + f w ∈ x • (⊤ : Submodule R B) :=
    mem_of_isSMulRegular_quotient_of_smul_mem hy <| by
      rw [← hab]
      exact Submodule.smul_mem_pointwise_smul (b - f u) x ⊤ Submodule.mem_top
  obtain ⟨q, _, hq⟩ :=
    (Submodule.mem_smul_pointwise_iff_exists (a + f w) x (⊤ : Submodule R B)).mp ha_mem
  refine ⟨q, hx ?_⟩
  change x • g q = x • v
  have hgf : g (f w) = 0 := hfg.apply_apply_eq_zero w
  have hq' := congrArg g hq
  simpa only [map_smul, map_add, hgf, add_zero, ha] using hq'

/-- Regular sequences on the ring remain weakly regular on flat modules. -/
theorem isWeaklyRegular_of_flat [Module.Flat R A] {rs : List R}
    (h : IsWeaklyRegular R rs) : IsWeaklyRegular A rs := by
  exact ((TensorProduct.lid R A).isWeaklyRegular_congr rs).mp
    h.isWeaklyRegular_rTensor

/-- A length-three complex of flat modules is acyclic in positive degrees
if an ideal containing a regular triple kills its positive homology.

All conditions refer to the displayed maps and the ordinary mathlib
regular-sequence predicate. In applications, `h₂` and `h₁` come from
explicit scalar chain homotopies, while `h₃` concerns only the top kernel. -/
theorem acyclic_of_regularTriple [Module.Flat R A] [Module.Flat R B] [Module.Flat R C]
    {f : A →ₗ[R] B} {g : B →ₗ[R] C} {h : C →ₗ[R] D}
    (hgf : g.comp f = 0) (hhg : h.comp g = 0)
    {I : Ideal R} {x y z : R} (hreg : IsWeaklyRegular R [x, y, z])
    (hx : x ∈ I) (hy : y ∈ I) (hz : z ∈ I)
    (h₃ : I ≤ Module.annihilator R (LinearMap.ker f))
    (h₂ : I ≤ homologyAnnihilator f g)
    (h₁ : I ≤ homologyAnnihilator g h) :
    Injective f ∧ Exact f g ∧ Exact g h := by
  have hA : IsWeaklyRegular A [x, y, z] := isWeaklyRegular_of_flat hreg
  have hB : IsWeaklyRegular B [x, y, z] := isWeaklyRegular_of_flat hreg
  have hC : IsWeaklyRegular C [x, y, z] := isWeaklyRegular_of_flat hreg
  have hAx : IsSMulRegular A x := (isWeaklyRegular_cons_iff A x [y, z]).mp hA |>.1
  have hBx : IsSMulRegular B x := (isWeaklyRegular_cons_iff B x [y, z]).mp hB |>.1
  have hCx : IsSMulRegular C x := (isWeaklyRegular_cons_iff C x [y, z]).mp hC |>.1
  have hAy : IsSMulRegular (QuotSMulTop x A) y :=
    (isWeaklyRegular_cons_iff (QuotSMulTop x A) y [z]).mp
      ((isWeaklyRegular_cons_iff A x [y, z]).mp hA).2 |>.1
  have hBy : IsSMulRegular (QuotSMulTop x B) y :=
    (isWeaklyRegular_cons_iff (QuotSMulTop x B) y [z]).mp
      ((isWeaklyRegular_cons_iff B x [y, z]).mp hB).2 |>.1
  have hAz : IsSMulRegular
      (A ⧸ (x • (⊤ : Submodule R A) ⊔ y • (⊤ : Submodule R A))) z := by
    have hh := hA.regular_mod_prev 2 (by simp)
    change IsSMulRegular (A ⧸ (Ideal.ofList [x, y] • (⊤ : Submodule R A))) z at hh
    rw [Ideal.ofList_cons_smul, Ideal.ofList_cons_smul,
      Ideal.ofList_nil, Submodule.bot_smul, sup_bot_eq] at hh
    exact hh
  have hf : Injective f := injective_of_smul_eq_zero_on_ker hAx <| by
    intro a ha
    have hh := Module.mem_annihilator.mp (h₃ hx) (⟨a, ha⟩ : LinearMap.ker f)
    exact congrArg Subtype.val hh
  have hfg : Exact f g := exact_of_regular_pair hf hgf hBx hAy (h₂ hx) (h₂ hy)
  exact ⟨hf, hfg, exact_of_regular_triple hf hfg hhg hCx hBy hAz
    (h₁ hx) (h₁ hy) (h₁ hz)⟩

end FrobergFour.Resolution

module

public import FrobergFour.Mixed.DeformationRank
public import FrobergFour.Mixed.GenericPointMultiplication
public import Mathlib.Data.Nat.Find

/-! # Maximal rank for the conormal relation subspace

At a parameter of maximal rank, the first-order pencil estimate forces every
direction to map the kernel into the image. The residue pairing then gives the
point-field argument of Appendix B on the actual relation subspace.
-/

@[expose] public section

noncomputable section

namespace FrobergFour.Mixed

open Module
open scoped BigOperators Classical

variable {k E ι σ : Type*} [Field k] [Field E] [Algebra k E] [Fintype σ]

/-- The prescribed coefficient directions fill exactly the multiplier pieces.
For a finite point field, the conormal subspace argument gives an actual
maximal-rank parameter on the relation space `U`. -/
theorem exists_specializedPointMultiplication_conormal_maximalRank
    [Infinite k] [FiniteDimensional k E] [Finite ι]
    (U : Submodule k (ι → E)) (H : Submodule E (ι → E)) (hUH : U ≤ H.restrictScalars k)
    (V : ι → Submodule k E) (ρ : E →ₗ[k] k) (hρ : ρ ≠ 0) (hV : ∀ i, 1 ∈ V i)
    (G : Set E) (hG : Algebra.adjoin k G = ⊤)
    (hWU : H.restrictScalars k ⊓ Submodule.pi Set.univ (fun i => residueOrthogonal ρ (V i)) ≤ U)
    (hGW : ∀ a ∈ G, ∀ w ∈ H.restrictScalars k ⊓
      Submodule.pi Set.univ (fun i => residueOrthogonal ρ (V i)), a • w ∈ U)
    (index : σ → ι) (coefficient : σ → E)
    (hspan : ∀ i, V i ≤ Submodule.span k (coefficient '' {p | index p = i})) :
    ∃ a : σ → k,
      let f := ((specializedPointMultiplication index coefficient a).restrictScalars k).comp U.subtype
      Function.Injective f ∨ Function.Surjective f := by
  let F (a : σ → k) : U →ₗ[k] E :=
    ((specializedPointMultiplication index coefficient a).restrictScalars k).comp U.subtype
  let attainable (q : ℕ) := ∃ a : σ → k, finrank k (F a).range = q
  let q := Nat.findGreatest attainable (finrank k E)
  have hzero : attainable (finrank k (F 0).range) := ⟨0, rfl⟩
  obtain ⟨a, ha⟩ := Nat.findGreatest_spec (Submodule.finrank_le (F 0).range) hzero
  change finrank k (F a).range = q at ha
  have hmax (b : σ → k) : finrank k (F b).range ≤ finrank k (F a).range := by
    rw [ha]
    exact Nat.le_findGreatest (Submodule.finrank_le (F b).range) ⟨b, rfl⟩
  have hlinear (b : σ → k) (s : k) : F (a + s • b) = F a + s • F b := by
    ext x
    simp only [F, specializedPointMultiplication, LinearMap.comp_apply, LinearMap.sum_apply,
      LinearMap.restrictScalars_apply, Submodule.subtype_apply, pointCoordinateMul_apply,
      LinearMap.add_apply, LinearMap.smul_apply, Pi.add_apply, Pi.smul_apply,
      add_smul, add_mul, smul_mul_assoc, Finset.sum_add_distrib, Finset.smul_sum, smul_smul, smul_eq_mul]
  have hdir_map (b : σ → k) : firstOrderMap (F a) (F b) = 0 := by
    obtain ⟨s, hs⟩ := (eventually_rank_pencil_ge (F a) (F b)).exists
    rw [← hlinear b s] at hs
    have h := hs.trans (hmax (a + s • b))
    have hz : finrank k (firstOrderMap (F a) (F b)).range = 0 := by omega
    have hsub := Module.finrank_zero_iff.mp hz
    ext x
    exact congrArg Subtype.val
      (hsub.elim ⟨firstOrderMap (F a) (F b) x, LinearMap.mem_range_self _ _⟩ 0)
  refine ⟨a, ?_⟩
  let W := H.restrictScalars k ⊓ Submodule.pi Set.univ (fun i => residueOrthogonal ρ (V i))
  have hW (i : ι) : W.map (LinearMap.proj i : (ι → E) →ₗ[k] E) ≠ ⊤ := by
    intro htop
    apply hρ
    ext z
    have hz : z ∈ W.map (LinearMap.proj i : (ι → E) →ₗ[k] E) := by rw [htop]; trivial
    obtain ⟨w, hw, rfl⟩ := hz
    have hwv := Submodule.mem_pi.mp hw.2 i (Set.mem_univ _)
    simpa using (mem_residueOrthogonal ρ (V i) (w i)).mp hwv 1 (hV i)
  apply injective_or_surjective_of_residue (specializedPointMultiplication index coefficient a)
    U W G hG hWU hGW hW
  intro ell hell hellF
  obtain ⟨β, hβ, hβell⟩ := exists_residue_multiplier ρ ell hρ hell
  refine ⟨β, hβ, fun x hx hxF => ⟨H.smul_mem β (hUH hx), ?_⟩⟩
  have hAnnihilates (b : σ → k) : ell (F b ⟨x, hx⟩) = 0 := by
    let x' : (F a).ker := ⟨⟨x, hx⟩, hxF⟩
    have h := LinearMap.congr_fun (hdir_map b) x'
    change (F a).range.mkQ (F b ⟨x, hx⟩) = 0 at h
    obtain ⟨y, hy⟩ := (Submodule.Quotient.mk_eq_zero _).mp h
    rw [← hy]
    exact hellF y.val y.property
  have hcoeff (p : σ) : ell (coefficient p * x (index p)) = 0 := by
    let b : σ → k := Pi.single p (1 : k)
    have he := hAnnihilates b
    have hEval : F b ⟨x, hx⟩ = coefficient p * x (index p) := by
      simp only [F, specializedPointMultiplication, LinearMap.comp_apply, LinearMap.sum_apply,
        LinearMap.restrictScalars_apply, Submodule.subtype_apply, pointCoordinateMul_apply]
      rw [Finset.sum_eq_single p]
      · simp [b]
      · intro q _ hq
        simp [b, Pi.single_eq_of_ne hq]
      · simp
    rwa [hEval] at he
  apply Submodule.mem_pi.mpr
  intro i _
  apply (mem_residueOrthogonal ρ (V i) _).mpr
  intro v hv
  let contraction := ell.comp (LinearMap.mul k E (x i))
  have hspanKer : Submodule.span k (coefficient '' {p | index p = i}) ≤ contraction.ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨p, hp, rfl⟩
    change index p = i at hp
    change ell (x i * coefficient p) = 0
    rw [mul_comm, ← hp]
    exact hcoeff p
  have h := hspanKer (hspan i hv)
  change ell (x i * v) = 0 at h
  simpa [hβell, Pi.smul_apply, mul_assoc, mul_left_comm, mul_comm] using h

end FrobergFour.Mixed

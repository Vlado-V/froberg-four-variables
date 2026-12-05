module

public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Data.Finset.Max

/-! Leading coordinates of finite-dimensional spaces of coefficient vectors. -/

@[expose] public section

noncomputable section

open scoped BigOperators

namespace FrobergFour.Mixed.Ternary

variable {ι K : Type*} [Fintype ι] [LinearOrder ι] [Field K]

/-- Indices that occur as the largest nonzero coordinate of a vector in `W`. -/
def leadingCoordinates (W : Submodule K (ι → K)) : Finset ι := by
  classical
  exact Finset.univ.filter fun j => ∃ x ∈ W, x j ≠ 0 ∧ ∀ l > j, x l = 0

@[simp] theorem mem_leadingCoordinates {W : Submodule K (ι → K)} {j : ι} :
    j ∈ leadingCoordinates W ↔ ∃ x ∈ W, x j ≠ 0 ∧ ∀ l > j, x l = 0 := by
  classical
  simp [leadingCoordinates]

/-- The coordinate projection onto a specified set of indices. -/
def coordinateProjection (s : Finset ι) : (ι → K) →ₗ[K] (s → K) where
  toFun x j := x j.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [Fintype ι] [LinearOrder ι] in
@[simp] theorem coordinateProjection_apply (s : Finset ι) (x : ι → K) (j : s) :
    coordinateProjection s x j = x j.val := rfl

theorem leadingProjection_injective (W : Submodule K (ι → K)) :
    Function.Injective ((coordinateProjection (leadingCoordinates W)).comp W.subtype) := by
  classical
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  by_contra! hx0
  let s := Finset.univ.filter (fun j : ι => x.val j ≠ 0)
  have hs : s.Nonempty := by
    by_contra! h
    apply hx0
    ext j
    by_contra! hj
    have hm : j ∈ s := by simpa [s] using hj
    rw [h] at hm
    simp at hm
  let j := s.max' hs
  have hj := Finset.max'_mem s hs
  have hj0 : x.val j ≠ 0 := (Finset.mem_filter.mp hj).2
  have hjmax (l : ι) (hl : j < l) : x.val l = 0 := by
    by_contra! h
    exact (not_le_of_gt hl) (Finset.le_max' s l (by simp [s, h]))
  have hlead : j ∈ leadingCoordinates W := mem_leadingCoordinates.mpr ⟨x.val, x.property, hj0, hjmax⟩
  exact hj0 (congrFun hx ⟨j, hlead⟩)

omit [Fintype ι] in
/-- A family with distinct leading coordinates is independent. -/
theorem linearIndependent_of_leadingCoordinate {ρ : Type*}
    (p : ρ → ι) (hp : Function.Injective p) (f : ρ → (ι → K))
    (hdiag : ∀ i, f i (p i) ≠ 0) (hupper : ∀ i j, p i < j → f i j = 0) :
    LinearIndependent K f := by
  classical
  rw [linearIndependent_iff']
  intro s a ha i hi
  by_contra! hia
  let t := s.filter fun j => a j ≠ 0
  have ht : t.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨hi, hia⟩⟩
  obtain ⟨j, hj, hmax⟩ := t.exists_max_image p ht
  obtain ⟨hjs, hja⟩ := Finset.mem_filter.mp hj
  have hz : (∑ l ∈ s, a l * f l (p j)) = 0 := by
    have h := congrFun ha (p j)
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using h
  rw [Finset.sum_eq_single j] at hz
  · exact (mul_ne_zero hja (hdiag j)) hz
  · intro l hl hlj
    by_cases hal : a l = 0
    · simp [hal]
    · have hlt : p l < p j := lt_of_le_of_ne (hmax l (Finset.mem_filter.mpr ⟨hl, hal⟩)) (fun e => hlj (hp e))
      simp [hupper l (p j) hlt]
  · intro h
    exact (h hjs).elim

/-- The number of leading coordinates is exactly the dimension. -/
theorem leadingCoordinates_card_eq_finrank (W : Submodule K (ι → K)) :
    (leadingCoordinates W).card = Module.finrank K W := by
  classical
  let lead := leadingCoordinates W
  have hex (j : lead) : ∃ x : W, x.val j.val ≠ 0 ∧ ∀ l > j.val, x.val l = 0 := by
    obtain ⟨x, hx, hn, hs⟩ := mem_leadingCoordinates.mp j.property
    exact ⟨⟨x, hx⟩, hn, hs⟩
  choose f hf0 hf using hex
  have hind : LinearIndependent K f := .of_comp W.subtype
    (linearIndependent_of_leadingCoordinate Subtype.val Subtype.val_injective
      (fun j : lead => (f j).val) hf0 hf)
  have hle := hind.fintype_card_le_finrank
  have hge := LinearMap.finrank_le_finrank_of_injective (leadingProjection_injective W)
  have hge' : Module.finrank K W ≤ Fintype.card lead := by
    simpa only [lead, Module.finrank_pi] using hge
  simpa only [lead, Fintype.card_coe] using le_antisymm hle hge'

/-- Every vector is congruent modulo `W` to one with zero leading
coordinates. This is the standard-monomial spanning step. -/
theorem exists_rep_zero_on_leading (W : Submodule K (ι → K)) (x : ι → K) :
    ∃ w ∈ W, ∀ j ∈ leadingCoordinates W, (x - w) j = 0 := by
  classical
  let P := (coordinateProjection (leadingCoordinates W)).comp W.subtype
  have hdim : Module.finrank K W = Module.finrank K (leadingCoordinates W → K) := by
    rw [Module.finrank_pi, Fintype.card_coe, leadingCoordinates_card_eq_finrank]
  have hsurj : Function.Surjective P :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp (leadingProjection_injective W)
  obtain ⟨w, hw⟩ := hsurj (coordinateProjection (leadingCoordinates W) x)
  refine ⟨w.val, w.property, ?_⟩
  intro j hj
  have hwj : w.val j = x j := congrFun hw ⟨j, hj⟩
  simp [hwj]

/-- An upper tail of coordinates retains exactly the leading coordinates
that lie in it. This relates each projected rank to the leading profile. -/
theorem leadingCoordinates_map_upper (W : Submodule K (ι → K)) (s : Finset ι)
    (hs : IsUpperSet (s : Set ι)) (j : s) :
    j ∈ leadingCoordinates (W.map (coordinateProjection s)) ↔ j.val ∈ leadingCoordinates W := by
  rw [mem_leadingCoordinates, mem_leadingCoordinates]
  constructor
  · rintro ⟨y, hy, hy0, hymax⟩
    obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.mp hy
    refine ⟨x, hx, hy0, ?_⟩
    intro k hk
    exact hymax ⟨k, hs hk.le j.property⟩ hk
  · rintro ⟨x, hx, hx0, hxmax⟩
    refine ⟨coordinateProjection s x, Submodule.mem_map.mpr ⟨x, hx, rfl⟩, hx0, ?_⟩
    intro k hk
    exact hxmax k.val hk

theorem finrank_projected_upper (W : Submodule K (ι → K)) (s : Finset ι)
    (hs : IsUpperSet (s : Set ι)) :
    Module.finrank K (W.map (coordinateProjection s)) = (leadingCoordinates W ∩ s).card := by
  classical
  rw [← leadingCoordinates_card_eq_finrank]
  have hSub : ∀ j : s, j ∈ leadingCoordinates (W.map (coordinateProjection s)) ↔
      j.val ∈ leadingCoordinates W := leadingCoordinates_map_upper W s hs
  let e : ↥(leadingCoordinates (W.map (coordinateProjection s))) ≃ ↥(leadingCoordinates W ∩ s) := {
    toFun j := ⟨j.val.val, Finset.mem_inter.mpr ⟨(hSub j.val).mp j.property, j.val.property⟩⟩
    invFun j := ⟨⟨j.val, (Finset.mem_inter.mp j.property).2⟩,
      (hSub _).mpr (Finset.mem_inter.mp j.property).1⟩
    left_inv _ := rfl
    right_inv _ := rfl }
  simpa only [Fintype.card_coe] using Fintype.card_congr e

/-- A nonsingular minor forces the projected rank to be at least the
number of its selected coordinates that lie in the projection set. -/
theorem card_inter_le_finrank_projection_of_det_ne_zero {ρ : Type*} [Fintype ρ] [DecidableEq ρ]
    (W : Submodule K (ι → K)) (q : ρ → ι) (f : ρ → ι → K) (hf : ∀ i, f i ∈ W)
    (hdet : Matrix.det (fun j i => f i (q j) : Matrix ρ ρ K) ≠ 0) (s : Finset ι) :
    ((Finset.univ.image q) ∩ s).card ≤ Module.finrank K (W.map (coordinateProjection s)) := by
  classical
  let M : Matrix ρ ρ K := fun j i => f i (q j)
  have hsurj : Function.Surjective M.mulVec :=
    Matrix.mulVec_surjective_iff_isUnit.mpr
      ((Matrix.isUnit_iff_isUnit_det M).mpr (isUnit_iff_ne_zero.mpr hdet))
  let r := Finset.univ.image q ∩ s
  let P : (W.map (coordinateProjection s)) →ₗ[K] (r → K) :=
    { toFun := fun v i => v.val ⟨i.val, (Finset.mem_inter.mp i.property).2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hP : Function.Surjective P := by
    intro y
    let z (j : ρ) : K := if h : q j ∈ r then y ⟨q j, h⟩ else 0
    obtain ⟨a, ha⟩ := hsurj z
    let u := ∑ j, a j • f j
    have hu : u ∈ W := Submodule.sum_mem W fun j _ => Submodule.smul_mem W _ (hf j)
    refine ⟨⟨coordinateProjection s u, Submodule.mem_map.mpr ⟨u, hu, rfl⟩⟩, ?_⟩
    funext i
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp (Finset.mem_inter.mp i.property).1
    change u i.val = y i
    have hv : u (q j) = z j := by
      have hv := congrFun ha j
      simpa [u, M, Matrix.mulVec, dotProduct, mul_comm] using hv
    have hm : q j ∈ r := hj.symm ▸ i.property
    rw [show i.val = q j from hj.symm, hv]
    simp only [z, dite_eq_left hm]
    congr
  have hr := LinearMap.finrank_le_finrank_of_surjective hP
  simpa only [Module.finrank_pi, Fintype.card_coe, r] using hr

omit [Fintype ι] [Field K] in
/-- A candidate consisting of a forced set and the largest remaining
indices is determined by its cardinality and the upper-tail rank bounds. -/
theorem finset_eq_of_upperTail_domination (forced candidate actual : Finset ι)
    (hforceCandidate : forced ⊆ candidate) (hforceActual : forced ⊆ actual)
    (hcard : candidate.card = actual.card)
    (hmax : ∀ {i j}, i ∈ candidate → i ∉ forced → i < j → j ∉ forced → j ∈ candidate)
    (htail : ∀ i, (candidate.filter fun j => i ≤ j).card ≤ (actual.filter fun j => i ≤ j).card) :
    actual = candidate := by
  classical
  symm
  apply Finset.eq_of_subset_of_card_le _ hcard.ge
  intro i hi
  by_contra hia
  have hif : i ∉ forced := fun him => hia (hforceActual him)
  have hSub : (actual.filter fun j => i ≤ j) ⊆ (candidate.filter fun j => i ≤ j) := by
    intro j hj
    obtain ⟨hja, hij⟩ := Finset.mem_filter.mp hj
    by_cases hjf : j ∈ forced
    · exact Finset.mem_filter.mpr ⟨hforceCandidate hjf, hij⟩
    have hlt : i < j := lt_of_le_of_ne hij (fun h => hia (h ▸ hja))
    exact Finset.mem_filter.mpr ⟨hmax hi hif hlt hjf, hij⟩
  have hStrict : (actual.filter fun j => i ≤ j) ⊂ (candidate.filter fun j => i ≤ j) := by
    refine Finset.ssubset_iff_subset_ne.mpr ⟨hSub, ?_⟩
    intro heq
    have hm : i ∈ (candidate.filter fun j => i ≤ j) := Finset.mem_filter.mpr ⟨hi, le_rfl⟩
    rw [← heq] at hm
    exact hia (Finset.mem_filter.mp hm).1
  exact (Nat.not_lt_of_ge (htail i)) (Finset.card_lt_card hStrict)

end FrobergFour.Mixed.Ternary

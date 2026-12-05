module

public import FrobergFour.Mixed.EarlyMonomialGrowth

/-! Finite parity-class counting for monomial squares in four variables. -/

@[expose] public section

noncomputable section
namespace FrobergFourMixed.Early
open Finset
variable {n : ℕ}

def halfExponent (a : Fin n →₀ ℕ) : Fin n →₀ ℕ :=
  a.mapRange (fun k => k / 2) (by simp)

@[simp] theorem halfExponent_apply (a : Fin n →₀ ℕ) (i : Fin n) :
    halfExponent a i = a i / 2 := rfl

def parityVector (a : Fin n →₀ ℕ) : Fin n → Fin 2 :=
  fun i => ⟨a i % 2, Nat.mod_lt _ (by omega)⟩

def parityExponent (r : Fin n → Fin 2) : Fin n →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun i => (r i).val)

@[simp] theorem parityExponent_apply (r : Fin n → Fin 2) (i : Fin n) :
    parityExponent r i = (r i).val := by simp [parityExponent]

theorem exponent_half_parity (a : Fin n →₀ ℕ) :
    a = 2 • halfExponent a + parityExponent (parityVector a) := by
  ext i
  simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul,
    halfExponent_apply, parityExponent_apply, parityVector]
  omega

theorem halfExponent_degree (a : Fin n →₀ ℕ) :
    a.degree = 2 * (halfExponent a).degree + (parityExponent (parityVector a)).degree := by
  conv_lhs => rw [exponent_half_parity a]
  simp only [map_add, map_nsmul, smul_eq_mul]

theorem parityExponent_degree_le (r : Fin n → Fin 2) :
    (parityExponent r).degree ≤ n := by
  rw [Finsupp.degree_eq_sum]
  calc
    ∑ i, parityExponent r i ≤ ∑ i : Fin n, 1 := by
      apply Finset.sum_le_sum
      intro i _
      rw [parityExponent_apply]
      exact Nat.le_of_lt_succ (r i).isLt
    _ = n := by simp

theorem halfExponent_same_parity_injective {a b : Fin n →₀ ℕ}
    (hp : parityVector a = parityVector b) (hh : halfExponent a = halfExponent b) : a = b := by
  rw [exponent_half_parity a, exponent_half_parity b, hh, hp]

theorem half_parity_reconstruct (b : Fin n →₀ ℕ) (r : Fin n → Fin 2) :
    halfExponent (2 • b + parityExponent r) = b ∧
      parityVector (2 • b + parityExponent r) = r := by
  constructor
  · ext i
    simp only [halfExponent_apply, Finsupp.add_apply, Finsupp.smul_apply,
      smul_eq_mul, parityExponent_apply]
    have hr := (r i).isLt
    omega
  · funext i
    apply Fin.ext
    simp only [parityVector, Finsupp.add_apply, Finsupp.smul_apply,
      smul_eq_mul, parityExponent_apply]
    have hr := (r i).isLt
    omega

/-- Actual degree-`t` exponent vectors in one of the finite parity classes. -/
def monomialParitySlice (D : Set (Fin n →₀ ℕ)) (t : ℕ) (r : Fin n → Fin 2) :
    Finset (Fin n →₀ ℕ) := by
  classical
  exact (monomialExponentSlice D t).filter (fun a => parityVector a = r)

@[simp] theorem mem_monomialParitySlice (D : Set (Fin n →₀ ℕ)) (t : ℕ)
    (r : Fin n → Fin 2) (a : Fin n →₀ ℕ) :
    a ∈ monomialParitySlice D t r ↔ a ∈ D ∧ a.degree = t ∧ parityVector a = r := by
  classical
  simp only [monomialParitySlice, Finset.mem_filter, mem_monomialExponentSlice, and_assoc]

theorem monomialParitySlice_subset_univ (D : Set (Fin n →₀ ℕ)) (t : ℕ)
    (r : Fin n → Fin 2) :
    monomialParitySlice D t r ⊆ monomialParitySlice Set.univ t r := by
  intro a ha
  obtain ⟨_, hat, har⟩ := (mem_monomialParitySlice D t r a).mp ha
  exact (mem_monomialParitySlice Set.univ t r a).mpr ⟨trivial, hat, har⟩

/-- The parity classes partition the finite set of monomials exactly. -/
theorem monomialParitySlice_card_sum (D : Set (Fin n →₀ ℕ)) (t : ℕ) :
    ∑ r : Fin n → Fin 2, (monomialParitySlice D t r).card = monomialHilbertCount D t := by
  classical
  have h := Finset.card_eq_sum_card_fiberwise
    (s := monomialExponentSlice D t) (t := Finset.univ) (f := parityVector)
    (fun _ _ => Finset.mem_univ _)
  simpa only [monomialParitySlice, card_monomialExponentSlice] using h.symm

theorem halfExponent_degree_eq {a b : Fin n →₀ ℕ}
    (hdeg : a.degree = b.degree) (hp : parityVector a = parityVector b) :
    (halfExponent a).degree = (halfExponent b).degree := by
  have ha := halfExponent_degree a
  have hb := halfExponent_degree b
  rw [hp] at ha
  omega

theorem monomialParitySlice_half_injective (D : Set (Fin n →₀ ℕ)) (t : ℕ)
    (r : Fin n → Fin 2) :
    Set.InjOn halfExponent (monomialParitySlice D t r : Set (Fin n →₀ ℕ)) := by
  intro a ha b hb hh
  obtain ⟨_, _, har⟩ := (mem_monomialParitySlice D t r a).mp ha
  obtain ⟨_, _, hbr⟩ := (mem_monomialParitySlice D t r b).mp hb
  exact halfExponent_same_parity_injective (har.trans hbr.symm) hh

/-- Halving a nonempty parity class identifies it with the complete monomial
set in its resulting degree. -/
theorem image_halfExponent_paritySlice (t : ℕ) (r : Fin n → Fin 2)
    (a : Fin n →₀ ℕ) (hat : a.degree = t) (har : parityVector a = r) :
    (monomialParitySlice Set.univ t r).image halfExponent =
      monomialExponentSlice Set.univ (halfExponent a).degree := by
  classical
  ext b
  simp only [Finset.mem_image, mem_monomialParitySlice, Set.mem_univ, true_and,
    mem_monomialExponentSlice]
  constructor
  · rintro ⟨x, ⟨hxt, hxr⟩, rfl⟩
    exact halfExponent_degree_eq (hxt.trans hat.symm) (hxr.trans har.symm)
  · intro hb
    let x := 2 • b + parityExponent r
    have hh : halfExponent x = b := (half_parity_reconstruct b r).1
    have hp : parityVector x = r := (half_parity_reconstruct b r).2
    have ht : x.degree = t := by
      have hx := halfExponent_degree x
      have ha := halfExponent_degree a
      rw [hh, hp, hb] at hx
      rw [hat, har] at ha
      omega
    exact ⟨x, ⟨ht, hp⟩, hh⟩

theorem monomialParitySlice_univ_card (t : ℕ) (r : Fin n → Fin 2)
    (a : Fin n →₀ ℕ) (hat : a.degree = t) (har : parityVector a = r) :
    (monomialParitySlice Set.univ t r).card =
      (n + (halfExponent a).degree - 1).choose (halfExponent a).degree := by
  classical
  rw [← Finset.card_image_of_injOn (monomialParitySlice_half_injective Set.univ t r),
    image_halfExponent_paritySlice t r a hat har, card_monomialExponentSlice,
    monomialHilbertCount_univ]

/-- If the half exponent lies in the first upper set, its double and hence
the original exponent lie in the second upper set. -/
theorem image_halfExponent_compl_paritySlice_subset
    (C B : Set (Fin n →₀ ℕ)) (hB : IsUpperSet B)
    (hsquare : ∀ a ∈ C, ∀ b ∈ C, a + b ∈ B)
    (t : ℕ) (r : Fin n → Fin 2) (a : Fin n →₀ ℕ)
    (hat : a.degree = t) (har : parityVector a = r) :
    (monomialParitySlice Bᶜ t r).image halfExponent ⊆
      monomialExponentSlice Cᶜ (halfExponent a).degree := by
  classical
  intro b hb
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hb
  obtain ⟨hxB, hxt, hxr⟩ := (mem_monomialParitySlice Bᶜ t r x).mp hx
  apply (mem_monomialExponentSlice Cᶜ (halfExponent a).degree (halfExponent x)).mpr
  refine ⟨?_, halfExponent_degree_eq (hxt.trans hat.symm) (hxr.trans har.symm)⟩
  intro hxC
  have htwo : 2 • halfExponent x ∈ B := by
    simpa only [two_nsmul] using hsquare (halfExponent x) hxC (halfExponent x) hxC
  have hle : 2 • halfExponent x ≤ x :=
    le_iff_exists_add.mpr ⟨parityExponent (parityVector x), exponent_half_parity x⟩
  exact hxB (hB hle htwo)

theorem monomialParitySlice_compl_card_le
    (C B : Set (Fin n →₀ ℕ)) (hB : IsUpperSet B)
    (hsquare : ∀ a ∈ C, ∀ b ∈ C, a + b ∈ B)
    (t : ℕ) (r : Fin n → Fin 2) (a : Fin n →₀ ℕ)
    (hat : a.degree = t) (har : parityVector a = r) :
    (monomialParitySlice Bᶜ t r).card ≤
      monomialHilbertCount Cᶜ (halfExponent a).degree := by
  classical
  have h := Finset.card_le_card
    (image_halfExponent_compl_paritySlice_subset C B hB hsquare t r a hat har)
  rw [Finset.card_image_of_injOn (monomialParitySlice_half_injective Bᶜ t r),
    card_monomialExponentSlice] at h
  exact h

/-- Cleared-denominator parity bound in four variables. The degree gap of
three guarantees that every nonempty parity class halves to degree at least `m`. -/
theorem monomial_square_parity_bound (C B : Set (Fin 4 →₀ ℕ))
    (hC : IsUpperSet C) (hB : IsUpperSet B)
    (hsquare : ∀ a ∈ C, ∀ b ∈ C, a + b ∈ B)
    {t m : ℕ} (ht : 2 * m + 3 ≤ t) :
    monomialHilbertCount Bᶜ t * (4 + m - 1).choose m ≤
      monomialHilbertCount Cᶜ m * (4 + t - 1).choose t := by
  classical
  have hper (r : Fin 4 → Fin 2) :
      (monomialParitySlice Bᶜ t r).card * (4 + m - 1).choose m ≤
        monomialHilbertCount Cᶜ m * (monomialParitySlice Set.univ t r).card := by
    by_cases he : (monomialParitySlice (Set.univ : Set (Fin 4 →₀ ℕ)) t r).Nonempty
    · obtain ⟨a, ha⟩ := he
      obtain ⟨_, hat, har⟩ := (mem_monomialParitySlice Set.univ t r a).mp ha
      have hma : m ≤ (halfExponent a).degree := by
        have ha := halfExponent_degree a
        have hr := parityExponent_degree_le (parityVector a)
        rw [hat] at ha
        omega
      have hl := monomialParitySlice_compl_card_le C B hB hsquare t r a hat har
      have hn := monomialHilbertCount_normalized_le Cᶜ hC.compl (by omega : 0 < 4) hma
      have hf := monomialParitySlice_univ_card t r a hat har
      calc
        _ ≤ monomialHilbertCount Cᶜ (halfExponent a).degree * (4 + m - 1).choose m :=
          Nat.mul_le_mul_right _ hl
        _ ≤ monomialHilbertCount Cᶜ m *
            (4 + (halfExponent a).degree - 1).choose (halfExponent a).degree := hn
        _ = _ := by rw [hf]
    · have hf : monomialParitySlice (Set.univ : Set (Fin 4 →₀ ℕ)) t r = ∅ :=
        Finset.not_nonempty_iff_eq_empty.mp he
      have hs : monomialParitySlice Bᶜ t r = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro a ha
        have hfull := monomialParitySlice_subset_univ Bᶜ t r ha
        rw [hf] at hfull
        simp at hfull
      simp only [hs, hf, Finset.card_empty, zero_mul, mul_zero, le_refl]
  have hall := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin 4 → Fin 2)))
    (fun r _ => hper r)
  rw [← Finset.sum_mul, ← Finset.mul_sum, monomialParitySlice_card_sum,
    monomialParitySlice_card_sum, monomialHilbertCount_univ] at hall
  exact hall

end FrobergFourMixed.Early

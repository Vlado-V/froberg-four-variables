module

public import FrobergFour.Mixed.PfaffianGeometryGrading
public import FrobergFour.ResolutionPfaffianSquare
public import FrobergFour.ResolutionSquareIdeal

/-! The graded exactness and Hilbert function of the actual weighted Pfaffian ideal. -/

@[expose] public section

noncomputable section

open scoped BigOperators

namespace FrobergFourMixed

open FrobergFour.Pfaffian FrobergFour.PfaffianHomotopy
open FrobergFour.PfaffianResolution
open Function Matrix Module MvPolynomial RingTheory.Sequence

variable {K : Type*} [Field K] [CharZero K] {n d : ℕ}

abbrev OddIndex (d : ℕ) := Fin (2 * d + 1)

/-- The polynomial column with the scalar entry indexed by `Fin 1`. -/
def pfaffianColumn {R I : Type*} (p : I → R) : Matrix I (Fin 1) R := fun i _ => p i

/-- The polynomial row with the scalar entry indexed by `Fin 1`. -/
def pfaffianRow {R I : Type*} (p : I → R) : Matrix (Fin 1) I R := fun _ j => p j

private theorem column_apply {R I : Type*} [CommRing R] [Algebra ℚ R]
    (p : I → R) (x : Fin 1 → R) :
    (pfaffianColumn p).mulVecLin x = columnMap R p (x 0) := by
  funext i
  simp [pfaffianColumn, columnMap, Matrix.mulVec, dotProduct, mul_comm]

private theorem row_apply {R I : Type*} [CommRing R] [Algebra ℚ R] [Fintype I]
    (p x : I → R) (i : Fin 1) :
    (pfaffianRow p).mulVecLin x i = rowMap R p x := rfl

private theorem column_injective {R I : Type*} [CommRing R] [Algebra ℚ R]
    (p : I → R) (hinj : Function.Injective (columnMap R p)) :
    Function.Injective (pfaffianColumn p).mulVecLin := by
  intro x y hxy
  have h := hinj (by simpa only [column_apply] using hxy)
  funext i
  have hi : i = 0 := Subsingleton.elim _ _
  simpa only [hi] using h

private theorem column_exact {R I : Type*} [CommRing R] [Algebra ℚ R] [Fintype I]
    (p : I → R) (M : Matrix I I R)
    (hex : Function.Exact (columnMap R p) M.mulVecLin) :
    Function.Exact (pfaffianColumn p).mulVecLin M.mulVecLin := by
  intro y
  constructor
  · intro hy
    obtain ⟨x, hx⟩ := (hex _).mp hy
    refine ⟨fun _ => x, ?_⟩
    simpa only [column_apply] using hx
  · rintro ⟨x, hx⟩
    exact (hex _).mpr ⟨x 0, by simpa only [column_apply] using hx⟩

private theorem row_exact {R I : Type*} [CommRing R] [Algebra ℚ R] [Fintype I]
    (p : I → R) (M : Matrix I I R)
    (hex : Function.Exact M.mulVecLin (rowMap R p)) :
    Function.Exact M.mulVecLin (pfaffianRow p).mulVecLin := by
  intro y
  constructor
  · intro hy
    exact (hex _).mp (by simpa only [row_apply, Pi.zero_apply] using congrFun hy 0)
  · intro hy
    funext i
    exact (row_apply p y i).trans ((hex _).mpr hy)

def pfaffianForms (B : Matrix (OddIndex d) (OddIndex d) (Poly K n))
    (e : OddIndex d → ℕ)
    (hp : ∀ i, (signedMaximalPfaffians (Poly K n) d B i).IsHomogeneous (e i))
    (i : OddIndex d) : Forms K n (e i) :=
  ⟨signedMaximalPfaffians (Poly K n) d B i, hp i⟩

theorem degreeIdeal_pfaffianForms (B : Matrix (OddIndex d) (OddIndex d) (Poly K n))
    (e : OddIndex d → ℕ)
    (hp : ∀ i, (signedMaximalPfaffians (Poly K n) d B i).IsHomogeneous (e i)) :
    degreeIdeal K n e (pfaffianForms B e hp) = maximalPfaffianIdeal (Poly K n) d B := rfl

omit [CharZero K] in
private theorem column_shifts {e : OddIndex d → ℕ} {θ : ℕ} (hθ : ∀ i, e i ≤ θ)
    {p : OddIndex d → Poly K n} (hp : ∀ i, (p i).IsHomogeneous (e i)) :
    MatrixHasShifts (pfaffianColumn p) (fun i => θ - e i) (fun _ => θ) := by
  intro i _
  have hle : θ - e i ≤ θ := Nat.sub_le _ _
  have hei := hθ i
  have he : θ - (θ - e i) = e i := by omega
  change p i ∈ Multipliers K n (θ - e i) θ
  rw [Multipliers, ite_eq_left hle, he]
  exact hp i

omit [CharZero K] in
private theorem row_shifts {e : OddIndex d → ℕ}
    {p : OddIndex d → Poly K n} (hp : ∀ i, (p i).IsHomogeneous (e i)) :
    MatrixHasShifts (pfaffianRow p) (fun _ => 0) e := by
  intro _ i
  change p i ∈ Multipliers K n 0 (e i)
  simpa [Multipliers] using hp i

private theorem pfaffianRow_eq_zero_iff
    (B : Matrix (OddIndex d) (OddIndex d) (Poly K n)) (e : OddIndex d → ℕ)
    (hp : ∀ i, (signedMaximalPfaffians (Poly K n) d B i).IsHomogeneous (e i))
    (q : ℕ) (x : ShiftedForms K n e q) :
    shiftedMatrixMap (pfaffianRow (signedMaximalPfaffians (Poly K n) d B))
        (fun _ => 0) e q x = 0 ↔ multiplication (pfaffianForms B e hp) q x = 0 := by
  have hval (i : Fin 1) :
      (shiftedMatrixMap (pfaffianRow (signedMaximalPfaffians (Poly K n) d B))
        (fun _ => 0) e q x i).val = (multiplication (pfaffianForms B e hp) q x).val := by
    rw [congrFun (shiftedMatrixMap_val (row_shifts hp) q x) i, multiplication_val]
    rfl
  constructor
  · intro h
    exact Subtype.ext ((hval 0).symm.trans (congrArg Subtype.val (congrFun h 0)))
  · intro h
    funext i
    exact Subtype.ext ((hval i).trans (congrArg Subtype.val h))

/-- The actual degree-`q` weighted Pfaffian complex is exact whenever the
Pfaffian ideal contains a weakly regular triple. -/
theorem weightedPfaffian_exact
    (B : Matrix (OddIndex d) (OddIndex d) (Poly K n))
    (hB : ∀ i j, B i j = -B j i) (e : OddIndex d → ℕ) (θ q : ℕ)
    (hθ : ∀ i, e i ≤ θ)
    (hp : ∀ i, (signedMaximalPfaffians (Poly K n) d B i).IsHomogeneous (e i))
    (hM : MatrixHasShifts B e (fun i => θ - e i))
    {x y z : Poly K n} (hreg : IsWeaklyRegular (Poly K n) [x, y, z])
    (hx : x ∈ maximalPfaffianIdeal (Poly K n) d B)
    (hy : y ∈ maximalPfaffianIdeal (Poly K n) d B)
    (hz : z ∈ maximalPfaffianIdeal (Poly K n) d B) :
    Function.Injective
      (shiftedMatrixMap (pfaffianColumn (signedMaximalPfaffians (Poly K n) d B))
        (fun i => θ - e i) (fun _ => θ) q) ∧
    Function.Exact
      (shiftedMatrixMap (pfaffianColumn (signedMaximalPfaffians (Poly K n) d B))
        (fun i => θ - e i) (fun _ => θ) q)
      (shiftedMatrixMap B e (fun i => θ - e i) q) ∧
    Function.Exact (shiftedMatrixMap B e (fun i => θ - e i) q)
      (multiplication (pfaffianForms B e hp) q) := by
  obtain ⟨hinj, hUpper, hLower⟩ :=
    pfaffianComplex_acyclic_of_regularTriple (Poly K n) d B hB hreg hx hy hz
  refine ⟨shiftedMatrixMap_injective (column_shifts hθ hp) q (column_injective _ hinj),
    shiftedMatrixMap_exact (column_shifts hθ hp) hM (column_exact _ _ hUpper) q, ?_⟩
  have hLower' := shiftedMatrixMap_exact hM (row_shifts hp) (row_exact _ _ hLower) q
  intro a
  exact (pfaffianRow_eq_zero_iff B e hp q a).symm.trans (hLower' a)

/-- The alternating-sum identity for the Hilbert function of the actual
Pfaffian quotient in the weighted case. -/
theorem weightedPfaffian_hilbert
    (B : Matrix (OddIndex d) (OddIndex d) (Poly K n))
    (hB : ∀ i j, B i j = -B j i) (e : OddIndex d → ℕ) (θ q : ℕ)
    (hθ : ∀ i, e i ≤ θ)
    (hp : ∀ i, (signedMaximalPfaffians (Poly K n) d B i).IsHomogeneous (e i))
    (hM : MatrixHasShifts B e (fun i => θ - e i))
    {x y z : Poly K n} (hreg : IsWeaklyRegular (Poly K n) [x, y, z])
    (hx : x ∈ maximalPfaffianIdeal (Poly K n) d B)
    (hy : y ∈ maximalPfaffianIdeal (Poly K n) d B)
    (hz : z ∈ maximalPfaffianIdeal (Poly K n) d B) :
    hilbertFunction K n (maximalPfaffianIdeal (Poly K n) d B) q +
        finrank K (ShiftedForms K n e q) + finrank K (Multipliers K n θ q) =
      (n + q - 1).choose q + finrank K (ShiftedForms K n (fun i => θ - e i) q) := by
  obtain ⟨hinj, hUpper, hLower⟩ := weightedPfaffian_exact B hB e θ q hθ hp hM hreg hx hy hz
  let f := pfaffianForms B e hp
  let L := multiplication f q
  let M := shiftedMatrixMap B e (fun i => θ - e i) q
  let U := shiftedMatrixMap (pfaffianColumn (signedMaximalPfaffians (Poly K n) d B))
    (fun i => θ - e i) (fun _ => θ) q
  have hL := L.finrank_range_add_finrank_ker
  have hM' := M.finrank_range_add_finrank_ker
  have hU := U.finrank_range_add_finrank_ker
  have hLker : L.ker = M.range := hLower.linearMap_ker_eq
  have hMker : M.ker = U.range := hUpper.linearMap_ker_eq
  have hUker : U.ker = ⊥ := LinearMap.ker_eq_bot.mpr hinj
  rw [hLker] at hL
  rw [hMker] at hM'
  change finrank K L.range + finrank K M.range = finrank K (ShiftedForms K n e q) at hL
  change finrank K M.range + finrank K U.range =
    finrank K (ShiftedForms K n (fun i => θ - e i) q) at hM'
  rw [hUker, finrank_bot, add_zero, Module.finrank_pi_fintype,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, one_nsmul] at hU
  have hHilb := hilbertFunction_add_rank f q
  change hilbertFunction K n (degreeIdeal K n e f) q + finrank K L.range = _ at hHilb
  rw [degreeIdeal_pfaffianForms] at hHilb
  omega

end FrobergFourMixed

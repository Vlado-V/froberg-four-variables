module

public import FrobergFour.Mixed.TernaryMatching
public import Mathlib.Data.Finsupp.Weight

/-! Degree reverse lexicographic order for the ternary matching coordinates. -/

@[expose] public section

noncomputable section

namespace FrobergFour.Mixed.Ternary

open scoped MonomialOrder

/-- Exponents with the degree reverse lexicographic order used by the ternary matching. -/
def RevLexExponent := Fin 3 →₀ ℕ

instance : AddCommMonoid RevLexExponent := inferInstanceAs (AddCommMonoid (Fin 3 →₀ ℕ))

def RevLexExponent.exponents (p : RevLexExponent) : Fin 3 →₀ ℕ := p

@[simp] theorem RevLexExponent.exponents_add (p q : RevLexExponent) :
    (p + q).exponents = p.exponents + q.exponents := rfl

/-- Compare total degree, then the sum of the second and third exponents,
then the third exponent. -/
def RevLexExponent.key (p : RevLexExponent) : ℕ ×ₗ ℕ ×ₗ ℕ :=
  toLex (p.exponents.degree, toLex (p.exponents 1 + p.exponents 2, p.exponents 2))

private theorem degree_three (p : Fin 3 →₀ ℕ) : p.degree = p 0 + p 1 + p 2 := by
  rw [Finsupp.degree_eq_sum, Fin.sum_univ_three]

theorem RevLexExponent.key_injective :
    Function.Injective RevLexExponent.key := by
  intro p q h
  have hd : p.exponents.degree = q.exponents.degree :=
    congrArg (fun x => (ofLex x).1) h
  have hsum : p.exponents 1 + p.exponents 2 = q.exponents 1 + q.exponents 2 :=
    congrArg (fun x => (ofLex (ofLex x).2).1) h
  have h2 : p.exponents 2 = q.exponents 2 :=
    congrArg (fun x => (ofLex (ofLex x).2).2) h
  rw [degree_three, degree_three] at hd
  change p.exponents = q.exponents
  ext i
  have hi : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases hi with rfl | rfl | rfl <;> omega

instance : LinearOrder RevLexExponent :=
  LinearOrder.lift' RevLexExponent.key RevLexExponent.key_injective

theorem RevLexExponent.le_iff {p q : RevLexExponent} :
    p ≤ q ↔ p.exponents.degree < q.exponents.degree ∨
      p.exponents.degree = q.exponents.degree ∧
        (p.exponents 1 + p.exponents 2 < q.exponents 1 + q.exponents 2 ∨
          p.exponents 1 + p.exponents 2 = q.exponents 1 + q.exponents 2 ∧
            p.exponents 2 ≤ q.exponents 2) := by
  change p.key ≤ q.key ↔ _
  simp only [key, Prod.Lex.toLex_le_toLex]

theorem RevLexExponent.lt_iff {p q : RevLexExponent} :
    p < q ↔ p.exponents.degree < q.exponents.degree ∨
      p.exponents.degree = q.exponents.degree ∧
        (p.exponents 1 + p.exponents 2 < q.exponents 1 + q.exponents 2 ∨
          p.exponents 1 + p.exponents 2 = q.exponents 1 + q.exponents 2 ∧
            p.exponents 2 < q.exponents 2) := by
  change p.key < q.key ↔ _
  simp only [key, Prod.Lex.toLex_lt_toLex]

instance : IsOrderedAddMonoid RevLexExponent where
  add_le_add_left p q hpq r := by
    rw [RevLexExponent.le_iff] at hpq ⊢
    simp only [RevLexExponent.exponents_add, map_add, Finsupp.add_apply]
    omega

instance : WellFoundedLT RevLexExponent := InvImage.wf RevLexExponent.key wellFounded_lt

/-- The global monomial order whose restriction to each total degree is the
order on the matching cells. -/
def ternaryRevLex : MonomialOrder (Fin 3) where
  syn := RevLexExponent
  toSyn :=
    { toFun := fun p => p
      invFun := RevLexExponent.exponents
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl }
  toSyn_monotone := by
    intro p q hpq
    rw [RevLexExponent.le_iff]
    change p.degree < q.degree ∨ p.degree = q.degree ∧
      (p 1 + p 2 < q 1 + q 2 ∨ p 1 + p 2 = q 1 + q 2 ∧ p 2 ≤ q 2)
    rw [degree_three, degree_three]
    have h0 := hpq 0
    have h1 := hpq 1
    have h2 := hpq 2
    omega

theorem ternaryRevLex_lt_iff {p q : Fin 3 →₀ ℕ} :
    p ≺[ternaryRevLex] q ↔ p.degree < q.degree ∨
      p.degree = q.degree ∧ (q 0 < p 0 ∨ p 0 = q 0 ∧ p 2 < q 2) := by
  change (show RevLexExponent from p) < (show RevLexExponent from q) ↔ _
  rw [RevLexExponent.lt_iff]
  change (p.degree < q.degree ∨ p.degree = q.degree ∧
    (p 1 + p 2 < q 1 + q 2 ∨ p 1 + p 2 = q 1 + q 2 ∧ p 2 < q 2)) ↔ _
  rw [degree_three, degree_three]
  omega

theorem MonomialCell.ternaryRevLex_lt_iff {k : ℕ} {p q : MonomialCell k} :
    p.exponent ≺[ternaryRevLex] q.exponent ↔ p < q := by
  rw [FrobergFour.Mixed.Ternary.ternaryRevLex_lt_iff, MonomialCell.lt_iff]
  simp [MonomialCell.exponent_degree]

theorem MonomialCell.ternaryRevLex_le_iff {k : ℕ} {p q : MonomialCell k} :
    p.exponent ≼[ternaryRevLex] q.exponent ↔ p ≤ q := by
  rw [← not_lt, ← not_lt, MonomialCell.ternaryRevLex_lt_iff]

/-- Every exponent vector of total degree `k` determines its matching cell. -/
def MonomialCell.ofExponent {k : ℕ} (p : Fin 3 →₀ ℕ) (hp : p.degree = k) :
    MonomialCell k :=
  MonomialCell.ofCoords (p 0) (p 2) (by rw [degree_three] at hp; omega)

@[simp] theorem MonomialCell.exponent_ofExponent {k : ℕ} (p : Fin 3 →₀ ℕ)
    (hp : p.degree = k) : (MonomialCell.ofExponent p hp).exponent = p := by
  rw [degree_three] at hp
  ext i
  have hi : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases hi with rfl | rfl | rfl
  · simp [ofExponent]
  · simp [ofExponent]
    omega
  · simp [ofExponent]

@[simp] theorem MonomialCell.ofExponent_exponent {k : ℕ} (p : MonomialCell k) :
    MonomialCell.ofExponent p.exponent p.exponent_degree = p := by
  apply MonomialCell.exponent_injective
  simp

/-- The matching cells are precisely the ordered set of exponents of one degree. -/
def MonomialCell.orderIsoExponent (k : ℕ) :
    MonomialCell k ≃o {p : RevLexExponent // p.exponents.degree = k} where
  toFun p := ⟨p.exponent, p.exponent_degree⟩
  invFun p := ofExponent p.1.exponents p.2
  left_inv := ofExponent_exponent
  right_inv p := Subtype.ext (exponent_ofExponent p.1.exponents p.2)
  map_rel_iff' := ternaryRevLex_le_iff

end FrobergFour.Mixed.Ternary

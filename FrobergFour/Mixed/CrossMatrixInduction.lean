module

public import FrobergFour.Mixed.CrossColumnLift

/-! Column-degree induction for the signed Pfaffian cross block. -/

@[expose] public section

noncomputable section

namespace FrobergFourMixed.CrossBlock

open FrobergFourMixed Matrix MvPolynomial
open scoped BigOperators

universe u v

variable {I : Type u} [Fintype I] {J : Type v} [Fintype J] [DecidableEq J]

/-- A cross matrix of the indicated shifts whose actual graded map is onto. -/
def Generates (N : ℕ) (a : I → ℕ) (b : J → ℕ) (t : ℕ) : Prop :=
  ∃ M : Matrix I J (Poly ℚ N), MatrixHasShifts M a b ∧ Function.Surjective (shiftedMatrixMap M a b t)

def lowerShift (b : J → ℕ) (j₀ : J) (j : J) : ℕ := if j = j₀ then b j-1 else b j

theorem raise_lowerShift {b : J → ℕ} (j₀ : J) (hb : 1 ≤ b j₀) :
    raiseShift (lowerShift b j₀) j₀ = b := by
  funext j
  by_cases h : j = j₀
  · subst j
    simp [raiseShift, lowerShift, Nat.sub_add_cancel hb]
  · simp [raiseShift, lowerShift, h]

theorem sum_raiseShift (b : J → ℕ) (j₀ : J) :
    (∑ j, raiseShift b j₀ j) = (∑ j, b j)+1 := by
  have he (j) : raiseShift b j₀ j = b j + (if j=j₀ then 1 else 0) := by
    by_cases h : j=j₀ <;> simp [raiseShift,h]
  simp [he, Finset.sum_add_distrib]

theorem sum_other (b : J → ℕ) (j₀ : J) :
    (∑ j : {j : J // j ≠ j₀}, b j.val) + b j₀ = ∑ j, b j := by
  rw [← Finset.sum_subtype (Finset.univ.filter (fun j : J => j ≠ j₀))
    (fun j => Finset.mem_filter_univ j) b]
  have he : Finset.univ.filter (fun j : J => j ≠ j₀) = Finset.univ.erase j₀ := by
    ext
    simp
  rw [he, Finset.sum_erase_add _ _ (Finset.mem_univ _)]

omit [DecidableEq J] in
theorem row_sum_lt_card {a : I → ℕ} (hδ : ∀ i, a i ≤ 1) (hz : ∃ i, a i=0) :
    (∑ i, a i) < Fintype.card I := by
  obtain ⟨i₀,hi⟩ := hz
  have h := Finset.sum_lt_sum (s := Finset.univ) (g := fun _ : I => 1)
    (fun i _ => hδ i) ⟨i₀,Finset.mem_univ _,by rw [hi]; decide⟩
  simpa using h

/-- Existence of cross matrices of all positive column shifts follows by
raising one column and using the complementary columns on the hyperplane. -/
theorem generates_of_cross_bases (a : I → ℕ) (hδ : ∀ i, a i ≤ 1) (hz : ∃ i, a i=0)
    (hlinear : ∀ {L : Type v} [Fintype L] [DecidableEq L] (N t : ℕ), 1 ≤ N →
      Fintype.card L + 1 = Fintype.card I + N →
      Fintype.card L ≤ t+(∑ i, a i)+(N-1) → Generates N a (fun _ : L => 1) t)
    (hunivar : ∀ {L : Type v} [Fintype L] [DecidableEq L] (b : L → ℕ) (t : ℕ),
      Fintype.card L = Fintype.card I → (∀ j, 1 ≤ b j) →
      (∑ j, b j) ≤ t+(∑ i, a i) → Generates 1 a b t)
    (hlift : ∀ {L : Type v} [Fintype L] [DecidableEq L] (N t : ℕ) (b : L → ℕ) (j₀ : L),
      (∀ i, a i ≤ t) → Generates (N+1) a b t →
      Generates N a (fun j : {j:L // j≠j₀} => b j.val) (t+1) →
      Generates (N+1) a (raiseShift b j₀) (t+1))
    (N t : ℕ) (b : J → ℕ) (hN : 1 ≤ N)
    (hcard : Fintype.card J+1 = Fintype.card I+N) (hb : ∀ j, 1 ≤ b j)
    (hdegree : (∑ j, b j) ≤ t+(∑ i, a i)+(N-1)) : Generates N a b t := by
  classical
  have aux (measure : ℕ) : ∀ {L : Type v} [Fintype L] [DecidableEq L] (n t : ℕ) (b : L → ℕ),
      (∑ j, b j)+n = measure → 1 ≤ n →
      Fintype.card L+1 = Fintype.card I+n → (∀ j, 1 ≤ b j) →
      (∑ j, b j) ≤ t+(∑ i, a i)+(n-1) → Generates n a b t := by
    induction measure using Nat.strong_induction_on with
    | h measure ih =>
      intro L instF instD n t b hm hn hc hb ht
      by_cases hone : n=1
      · subst n
        exact hunivar b t (by omega) hb (by simpa using ht)
      by_cases hbase : ∀ j, b j=1
      · have he : b = fun _ => 1 := funext hbase
        subst b
        exact hlinear n t hn hc (by simpa using ht)
      obtain ⟨j₀,hj⟩ := not_forall.mp hbase
      have hj₂ : 2 ≤ b j₀ := by have := hb j₀; omega
      let c := lowerShift b j₀
      have hback : raiseShift c j₀ = b := raise_lowerShift j₀ (hb j₀)
      have hdrop : (∑ j, c j)+1 = ∑ j, b j := by rw [← sum_raiseShift, hback]
      have hcp (j : L) : 1 ≤ c j := by
        by_cases he : j=j₀
        · subst j
          simp [c, lowerShift]
          omega
        · simpa [c, lowerShift, he] using hb j
      have hcardC : Fintype.card L ≤ ∑ j, c j := by
        simpa using (Finset.sum_le_sum (s := Finset.univ) (f := fun _ : L => 1) (fun j _ => hcp j))
      have hrows := row_sum_lt_card hδ hz
      have htarget : 2 ≤ t := by omega
      have hold := ih ((∑ j, c j)+n) (by omega) n (t-1) c rfl hn hc hcp (by omega)
      have hother := sum_other c j₀
      have hcardO : Fintype.card {j : L // j≠j₀} + 1 = Fintype.card L := by
        simpa using sum_other (fun _ : L => 1) j₀
      have hsec := ih ((∑ j : {j : L // j≠j₀}, c j.val)+(n-1)) (by omega)
        (n-1) t (fun j : {j : L // j≠j₀} => c j.val) rfl (by omega) (by omega)
        (fun j => hcp _) (by have := hcp j₀; omega)
      have hr := hlift (n-1) (t-1) c j₀ (fun i => (hδ i).trans (by omega))
        (by simpa [Nat.sub_add_cancel hn] using hold) (by simpa [Nat.sub_add_cancel (by omega : 1 ≤ t)] using hsec)
      rwa [Nat.sub_add_cancel hn, Nat.sub_add_cancel (by omega : 1 ≤ t), hback] at hr
  exact aux _ N t b rfl hN hcard hb hdegree

end FrobergFourMixed.CrossBlock

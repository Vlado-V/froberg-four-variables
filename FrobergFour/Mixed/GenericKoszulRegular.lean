module

public import FrobergFour.Mixed.KoszulSpecialization
public import FrobergFour.Mixed.ReflectionGeneric
import Lean.Elab.Tactic.Omega

/-! In the strict complete-intersection range, the quotients by every
subtuple have their signed Hilbert function and stay positive in every
degree. The graded Koszul prefix argument then gives full exactness. -/

@[expose] public section

noncomputable section

namespace FrobergFourMixed

open MvPolynomial Module

/-- With fewer positive-degree equations than variables, a generic
complete-intersection quotient has a nonzero piece in every degree. -/
theorem genericHilbertFunction_pos_of_lt {n r : ℕ} (d : Fin r → ℕ)
    (hr : r < n) (hd : ∀ i, 0 < d i) (v : ℕ) :
    0 < genericHilbertFunction n d v := by
  let e := Fin.castLEEmb hr.le
  let j : Fin n := ⟨r, hr⟩
  let a : Fin n → ℚ := fun i => if i = j then 1 else 0
  let f := MonomialCI.coordinatePowerTuple ℚ e d
  have hgen := genericHilbertFunction_eq_coefficient_of_le (by omega : 0 < n) hr.le d v
  have hmon := MonomialCI.coordinatePower_hilbertFunction_coefficient ℚ
    (by omega : 0 < n) e d v
  have hsame : genericHilbertFunction n d v = hilbertFunction ℚ n (degreeIdeal ℚ n d f) v :=
    Int.ofNat_inj.mp (hgen.trans hmon.symm)
  rw [hsame]
  apply Nat.pos_of_ne_zero
  intro hzero
  have hmem : (X j : Poly ℚ n) ^ v ∈ degreeIdeal ℚ n d f :=
    (hilbertFunction_eq_zero_iff _ v).mp hzero ⟨X j ^ v, isHomogeneous_X_pow j v⟩
  have hker : degreeIdeal ℚ n d f ≤ RingHom.ker (MvPolynomial.eval a) := by
    apply Ideal.span_le.mpr
    rintro _ ⟨i, rfl⟩
    have hi : e i ≠ j := fun h => i.isLt.ne (congrArg Fin.val h)
    change MvPolynomial.eval a ((X (e i) : Poly ℚ n) ^ d i) = 0
    simp [a, hi, (hd i).ne']
  have hkill : MvPolynomial.eval a ((X j : Poly ℚ n) ^ v) = 0 := hker hmem
  simp [a] at hkill

/-- Every positive Koszul homology group of a generic tuple of fewer forms
than variables vanishes, in every internal degree. -/
theorem genericKoszulHomology_eq_zero_of_lt {n r : ℕ} (d : Fin r → ℕ)
    (hr : r < n) (hd : ∀ i, 0 < d i) (q v : ℕ) (hq : 0 < q) :
    genericKoszulHomology n d q v = 0 := by
  let K := GenericField n d
  let f := coefficientForms K n d (genericCoefficients n d)
  have hlen (m : ℕ) (ι : Fin m ↪ Fin r) : m < n := by
    have hm := Fintype.card_le_of_injective ι ι.injective
    rw [Fintype.card_fin, Fintype.card_fin] at hm
    exact lt_of_le_of_lt hm hr
  have hgen (m : ℕ) (ι : Fin m ↪ Fin r) (w : ℕ) :
      hilbertFunction K n (degreeIdeal K n (d ∘ ι) (fun i => f (ι i))) w =
        genericHilbertFunction n (d ∘ ι) w :=
    genericHilbertFunction_of_coefficient_sublist d (d ∘ ι) ι (fun _ => rfl) w
  have hpos (m : ℕ) (ι : Fin m ↪ Fin r) (w : ℕ) :
      0 < hilbertFunction K n (degreeIdeal K n (d ∘ ι) (fun i => f (ι i))) w := by
    rw [hgen]
    exact genericHilbertFunction_pos_of_lt (d ∘ ι) (hlen m ι) (fun i => hd (ι i)) w
  have hsigned (m : ℕ) (ι : Fin m ↪ Fin r) (w : ℕ) :
      (hilbertFunction K n (degreeIdeal K n (d ∘ ι) (fun i => f (ι i))) w : ℤ) =
        predictionCoefficient n (d ∘ ι) w := by
    rw [hgen]
    exact genericHilbertFunction_eq_coefficient_of_le (by omega) (hlen m ι).le (d ∘ ι) w
  obtain ⟨hhigher, hfirst⟩ := koszulHomology_vanishing_of_prefix_hilbert
    (by omega : 0 < n) f v (fun m ι w _ _ => hsigned m ι w)
    (fun m ι j _ w _ _ => hpos m ι (w - d j))
  change finrank K ((koszulComplex f v).homology q) = 0
  by_cases hq1 : q = 1
  · subst q
    exact hfirst v le_rfl (hpos r (Function.Embedding.refl _) v)
  · exact hhigher v le_rfl q (by omega)

/-- In the strict complete-intersection range the generic first Koszul
homology vanishes in every internal degree. -/
theorem genericFirstKoszulHomology_eq_zero_of_lt {n r : ℕ} (d : Fin r → ℕ)
    (hr : r < n) (hd : ∀ i, 0 < d i) (v : ℕ) :
    genericFirstKoszulHomology n d v = 0 :=
  genericKoszulHomology_eq_zero_of_lt d hr hd 1 v Nat.one_pos

end FrobergFourMixed

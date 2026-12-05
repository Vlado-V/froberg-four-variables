module

public import FrobergFour.ResolutionAcyclicity

/-! A length-four acyclicity criterion proved by explicit cycle chasing.
The regular sequence belongs to an ideal annihilating the displayed positive
homology; it need not be the sequence defining the complex. -/

@[expose] public section

noncomputable section
namespace FrobergFour.Resolution
open Function LinearMap RingTheory.Sequence
open scoped Pointwise

variable {R A B C D E : Type*} [CommRing R]
  [AddCommGroup A] [AddCommGroup B] [AddCommGroup C] [AddCommGroup D] [AddCommGroup E]
  [Module R A] [Module R B] [Module R C] [Module R D] [Module R E]

/-- Four regular annihilating scalars force the last positive homology to
vanish once the preceding two positions are exact and the top map injects. -/
theorem exact_of_regular_quadruple
    {f : A →ₗ[R] B} {g : B →ₗ[R] C} {h : C →ₗ[R] D} {j : D →ₗ[R] E}
    (hf : Injective f) (hfg : Exact f g) (hgh : Exact g h) (hjh : j.comp h = 0)
    {x y z w : R}
    (hx : IsSMulRegular D x) (hy : IsSMulRegular (QuotSMulTop x C) y)
    (hz : IsSMulRegular (B ⧸ (x • (⊤ : Submodule R B) ⊔ y • (⊤ : Submodule R B))) z)
    (hw : IsSMulRegular
      (A ⧸ ((x • (⊤ : Submodule R A) ⊔ y • (⊤ : Submodule R A)) ⊔ z • (⊤ : Submodule R A))) w)
    (hkillx : x ∈ homologyAnnihilator h j) (hkilly : y ∈ homologyAnnihilator h j)
    (hkillz : z ∈ homologyAnnihilator h j) (hkillw : w ∈ homologyAnnihilator h j) :
    Exact h j := by
  apply LinearMap.exact_of_comp_of_mem_range hjh
  intro v hv
  obtain ⟨a, ha⟩ := hkillx v hv
  obtain ⟨b, hb⟩ := hkilly v hv
  obtain ⟨c, hc⟩ := hkillz v hv
  obtain ⟨d, hd⟩ := hkillw v hv
  have hpair (r s : R) (u t : C) (hu : h u = r • v) (ht : h t = s • v) :
      h (r • t - s • u) = 0 := by
    rw [map_sub, map_smul, ht, map_smul, hu, smul_comm, sub_self]
  obtain ⟨p12, hp12⟩ := (hgh _).mp (hpair x y a b ha hb)
  obtain ⟨p13, hp13⟩ := (hgh _).mp (hpair x z a c ha hc)
  obtain ⟨p14, hp14⟩ := (hgh _).mp (hpair x w a d ha hd)
  obtain ⟨p23, hp23⟩ := (hgh _).mp (hpair y z b c hb hc)
  obtain ⟨p24, hp24⟩ := (hgh _).mp (hpair y w b d hb hd)
  obtain ⟨p34, hp34⟩ := (hgh _).mp (hpair z w c d hc hd)
  have htriple (r s t : R) (u v k : C) (p q a : B)
      (hp : g p = r • v - s • u) (hq : g q = r • k - t • u)
      (ha : g a = s • k - t • v) : g (t • p - s • q + r • a) = 0 := by
    rw [map_add, map_sub, map_smul, hp, map_smul, hq, map_smul, ha]
    module
  obtain ⟨t123, ht123⟩ := (hfg _).mp (htriple x y z a b c p12 p13 p23 hp12 hp13 hp23)
  obtain ⟨t124, ht124⟩ := (hfg _).mp (htriple x y w a b d p12 p14 p24 hp12 hp14 hp24)
  obtain ⟨t134, ht134⟩ := (hfg _).mp (htriple x z w a c d p13 p14 p34 hp13 hp14 hp34)
  obtain ⟨t234, ht234⟩ := (hfg _).mp (htriple y z w b c d p23 p24 p34 hp23 hp24 hp34)
  have hfour : w • t123 = z • t124 - y • t134 + x • t234 := by
    apply hf
    rw [map_smul, ht123, map_add, map_sub, map_smul, ht124,
      map_smul, ht134, map_smul, ht234]
    module
  let J : Submodule R A := (x • ⊤ ⊔ y • ⊤) ⊔ z • ⊤
  have hxJ : x • (⊤ : Submodule R A) ≤ J := le_trans le_sup_left le_sup_left
  have hyJ : y • (⊤ : Submodule R A) ≤ J := le_trans le_sup_right le_sup_left
  have hzJ : z • (⊤ : Submodule R A) ≤ J := le_sup_right
  have htmem : t123 ∈ J := mem_of_isSMulRegular_quotient_of_smul_mem hw <| by
    rw [hfour]
    apply Submodule.add_mem
    · apply Submodule.sub_mem
      · exact hzJ (Submodule.smul_mem_pointwise_smul t124 z ⊤ Submodule.mem_top)
      · exact hyJ (Submodule.smul_mem_pointwise_smul t134 y ⊤ Submodule.mem_top)
    · exact hxJ (Submodule.smul_mem_pointwise_smul t234 x ⊤ Submodule.mem_top)
  obtain ⟨txy, htxy, tz, htz, hxyz⟩ := Submodule.mem_sup.mp htmem
  obtain ⟨tx, htx, ty, hty, hxy⟩ := Submodule.mem_sup.mp htxy
  obtain ⟨u, _, hu⟩ := (Submodule.mem_smul_pointwise_iff_exists tx x (⊤ : Submodule R A)).mp htx
  obtain ⟨v', _, hv'⟩ := (Submodule.mem_smul_pointwise_iff_exists ty y (⊤ : Submodule R A)).mp hty
  obtain ⟨t, _, ht⟩ := (Submodule.mem_smul_pointwise_iff_exists tz z (⊤ : Submodule R A)).mp htz
  have ht' : t123 = x • u + y • v' + z • t := by rw [hu, hv', hxy, ht, hxyz]
  let p : B := p12 - f t
  let q : B := p13 + f v'
  let r : B := p23 - f u
  have hgp : g p = x • b - y • a := by simp [p, hp12, hfg.apply_apply_eq_zero]
  have hcompat : z • p = y • q - x • r := by
    have hh := ht123
    rw [ht', map_add, map_add, map_smul, map_smul, map_smul] at hh
    dsimp only [p, q, r]
    calc
      z • (p12 - f t) = (z • p12 - y • p13 + x • p23) +
          y • p13 - x • p23 - z • f t := by module
      _ = (x • f u + y • f v' + z • f t) + y • p13 - x • p23 - z • f t := by rw [← hh]
      _ = y • (p13 + f v') - x • (p23 - f u) := by module
  have hpmem : p ∈ x • (⊤ : Submodule R B) ⊔ y • (⊤ : Submodule R B) :=
    mem_of_isSMulRegular_quotient_of_smul_mem hz <| by
      rw [hcompat]
      apply Submodule.sub_mem
      · exact (show y • (⊤ : Submodule R B) ≤ x • ⊤ ⊔ y • ⊤ from le_sup_right)
          (Submodule.smul_mem_pointwise_smul q y ⊤ Submodule.mem_top)
      · exact (show x • (⊤ : Submodule R B) ≤ x • ⊤ ⊔ y • ⊤ from le_sup_left)
          (Submodule.smul_mem_pointwise_smul r x ⊤ Submodule.mem_top)
  obtain ⟨px, hpx, py, hpy, hpadd⟩ := Submodule.mem_sup.mp hpmem
  obtain ⟨u', _, hu'⟩ := (Submodule.mem_smul_pointwise_iff_exists px x (⊤ : Submodule R B)).mp hpx
  obtain ⟨w', _, hw'⟩ := (Submodule.mem_smul_pointwise_iff_exists py y (⊤ : Submodule R B)).mp hpy
  have hp' : p = x • u' + y • w' := by rw [hu', hw', hpadd]
  have hab : x • (b - g u') = y • (a + g w') := by
    have hh := hgp
    rw [hp', map_add, map_smul, map_smul] at hh
    calc
      x • (b - g u') = (x • b - y • a) + y • a - x • g u' := by module
      _ = (x • g u' + y • g w') + y • a - x • g u' := by rw [← hh]
      _ = y • (a + g w') := by module
  have hamem : a + g w' ∈ x • (⊤ : Submodule R C) :=
    mem_of_isSMulRegular_quotient_of_smul_mem hy <| by
      rw [← hab]
      exact Submodule.smul_mem_pointwise_smul (b - g u') x ⊤ Submodule.mem_top
  obtain ⟨s, _, hs⟩ :=
    (Submodule.mem_smul_pointwise_iff_exists (a + g w') x (⊤ : Submodule R C)).mp hamem
  refine ⟨s, hx ?_⟩
  change x • h s = x • v
  have hh := congrArg h hs
  simpa only [map_smul, map_add, hgh.apply_apply_eq_zero w', add_zero, ha] using hh

private theorem first_regular_of_flat [Module.Flat R A] {x y z w : R}
    (hreg : IsWeaklyRegular R [x,y,z,w]) : IsSMulRegular A x :=
  ((isWeaklyRegular_cons_iff A x [y,z,w]).mp (isWeaklyRegular_of_flat hreg)).1

private theorem second_regular_of_flat [Module.Flat R A] {x y z w : R}
    (hreg : IsWeaklyRegular R [x,y,z,w]) : IsSMulRegular (QuotSMulTop x A) y :=
  ((isWeaklyRegular_cons_iff (QuotSMulTop x A) y [z,w]).mp
    ((isWeaklyRegular_cons_iff A x [y,z,w]).mp (isWeaklyRegular_of_flat hreg)).2).1

private theorem third_regular_of_flat [Module.Flat R A] {x y z w : R}
    (hreg : IsWeaklyRegular R [x,y,z,w]) :
    IsSMulRegular (A ⧸ (x • (⊤ : Submodule R A) ⊔ y • (⊤ : Submodule R A))) z := by
  have hA : IsWeaklyRegular A [x,y,z,w] := isWeaklyRegular_of_flat hreg
  have hh := hA.regular_mod_prev 2 (by simp)
  change IsSMulRegular (A ⧸ (Ideal.ofList [x,y] • (⊤ : Submodule R A))) z at hh
  rw [Ideal.ofList_cons_smul, Ideal.ofList_cons_smul,
    Ideal.ofList_nil, Submodule.bot_smul, sup_bot_eq] at hh
  exact hh

private theorem fourth_regular_of_flat [Module.Flat R A] {x y z w : R}
    (hreg : IsWeaklyRegular R [x,y,z,w]) :
    IsSMulRegular (A ⧸ ((x • (⊤ : Submodule R A) ⊔ y • (⊤ : Submodule R A)) ⊔
      z • (⊤ : Submodule R A))) w := by
  have hA : IsWeaklyRegular A [x,y,z,w] := isWeaklyRegular_of_flat hreg
  have hh := hA.regular_mod_prev 3 (by simp)
  change IsSMulRegular (A ⧸ (Ideal.ofList [x,y,z] • (⊤ : Submodule R A))) w at hh
  rw [Ideal.ofList_cons_smul, Ideal.ofList_cons_smul, Ideal.ofList_cons_smul,
    Ideal.ofList_nil, Submodule.bot_smul, sup_bot_eq, ← sup_assoc] at hh
  exact hh

/-- A length-four complex of flat modules is acyclic in positive degrees if
an ideal containing a weakly regular four-sequence kills all its positive
homology. The sequence need not define the maps of the complex. -/
theorem acyclic_of_regularQuadruple
    [Module.Flat R A] [Module.Flat R B] [Module.Flat R C] [Module.Flat R D]
    {f : A →ₗ[R] B} {g : B →ₗ[R] C} {h : C →ₗ[R] D} {j : D →ₗ[R] E}
    (hgf : g.comp f = 0) (hhg : h.comp g = 0) (hjh : j.comp h = 0)
    {I : Ideal R} {x y z w : R} (hreg : IsWeaklyRegular R [x,y,z,w])
    (hx : x ∈ I) (hy : y ∈ I) (hz : z ∈ I) (hw : w ∈ I)
    (h₄ : I ≤ Module.annihilator R (LinearMap.ker f))
    (h₃ : I ≤ homologyAnnihilator f g) (h₂ : I ≤ homologyAnnihilator g h)
    (h₁ : I ≤ homologyAnnihilator h j) :
    Injective f ∧ Exact f g ∧ Exact g h ∧ Exact h j := by
  have hf : Injective f := injective_of_smul_eq_zero_on_ker (first_regular_of_flat hreg) <| by
    intro a ha
    have hh := Module.mem_annihilator.mp (h₄ hx) (⟨a,ha⟩ : LinearMap.ker f)
    exact congrArg Subtype.val hh
  have hfg : Exact f g := exact_of_regular_pair hf hgf
    (first_regular_of_flat hreg) (second_regular_of_flat hreg) (h₃ hx) (h₃ hy)
  have hgh : Exact g h := exact_of_regular_triple hf hfg hhg
    (first_regular_of_flat hreg) (second_regular_of_flat hreg) (third_regular_of_flat hreg)
    (h₂ hx) (h₂ hy) (h₂ hz)
  exact ⟨hf,hfg,hgh,exact_of_regular_quadruple hf hfg hgh hjh
    (first_regular_of_flat hreg) (second_regular_of_flat hreg) (third_regular_of_flat hreg)
    (fourth_regular_of_flat hreg) (h₁ hx) (h₁ hy) (h₁ hz) (h₁ hw)⟩

end FrobergFour.Resolution

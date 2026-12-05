module

public import FrobergFour.ResolutionAcyclicity
public import FrobergFour.RegularWitnessRegular
import Mathlib.Tactic

/-!
# The actual four-generator Koszul complex

The displayed differentials are constructed by three successive scalar mapping
cones. Elementary cycle chases prove their exactness for any weakly regular
four-sequence; no Koszul exactness theorem is assumed. The existing direct
monomial-ideal proof of coordinate-power regularity gives unconditional
exactness for four coordinate powers over any commutative coefficient ring.

Explicit wedge homotopies for each generator show that the generated ideal
annihilates every positive homology module. Linear equivalences identify the
free terms with ordinary coordinate vectors of lengths `1,4,6,4,1`, and the
coordinate differentials have their usual signed multiplication formulas.
-/

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
namespace FrobergFour.KoszulFour
open Function LinearMap RingTheory.Sequence
open scoped Pointwise
variable {R A B C D : Type*} [CommRing R]
  [AddCommGroup A] [AddCommGroup B] [AddCommGroup C] [AddCommGroup D]
  [Module R A] [Module R B] [Module R C] [Module R D]

def coneBottom (f : A →ₗ[R] B) (x : R) : A × B →ₗ[R] B :=
  f.comp (LinearMap.fst R A B) + x • LinearMap.snd R A B

def coneStep (f : A →ₗ[R] B) (g : B →ₗ[R] C) (x : R) : A × B →ₗ[R] B × C :=
  (coneBottom f x).prod (-(g.comp (LinearMap.snd R A B)))

def coneTop (f : A →ₗ[R] B) (x : R) : A →ₗ[R] A × B :=
  (x • LinearMap.id).prod (-f)

@[simp] lemma coneBottom_apply (f : A →ₗ[R] B) (x : R) (u : A × B) :
    coneBottom f x u = f u.1 + x • u.2 := rfl
@[simp] lemma coneStep_apply (f : A →ₗ[R] B) (g : B →ₗ[R] C) (x : R) (u : A × B) :
    coneStep f g x u = (f u.1 + x • u.2, -g u.2) := rfl
@[simp] lemma coneTop_apply (f : A →ₗ[R] B) (x : R) (a : A) :
    coneTop f x a = (x • a, -f a) := rfl

lemma coneStep_comp_coneTop (f : A →ₗ[R] B) (g : B →ₗ[R] C) (x : R)
    (hgf : g.comp f = 0) : (coneStep f g x).comp (coneTop f x) = 0 := by
  apply LinearMap.ext
  intro a
  have hz : g (f a) = 0 := LinearMap.congr_fun hgf a
  apply Prod.ext <;> simp [coneStep, coneTop, coneBottom, hz]

lemma coneBottom_comp_coneTop (f : A →ₗ[R] B) (x : R) :
    (coneBottom f x).comp (coneTop f x) = 0 := by
  apply LinearMap.ext
  intro a
  simp [coneBottom, coneTop]

lemma coneStep_comp (f : A →ₗ[R] B) (g : B →ₗ[R] C) (h : C →ₗ[R] D) (x : R)
    (hgf : g.comp f = 0) (hhg : h.comp g = 0) :
    (coneStep g h x).comp (coneStep f g x) = 0 := by
  apply LinearMap.ext
  rintro ⟨a,b⟩
  have hz : g (f a) = 0 := LinearMap.congr_fun hgf a
  have hw : h (g b) = 0 := LinearMap.congr_fun hhg b
  apply Prod.ext <;> simp [coneStep, coneBottom, hz, hw]

lemma coneBottom_comp_coneStep (f : A →ₗ[R] B) (g : B →ₗ[R] C) (x : R)
    (hgf : g.comp f = 0) : (coneBottom g x).comp (coneStep f g x) = 0 := by
  apply LinearMap.ext
  rintro ⟨a,b⟩
  have hz : g (f a) = 0 := LinearMap.congr_fun hgf a
  simp [coneBottom, coneStep, hz]

lemma coneTop_injective (f : A →ₗ[R] B) (x : R) (hf : Injective f) :
    Injective (coneTop f x) := by
  intro a b hab
  apply hf
  have h := congrArg Prod.snd hab
  simpa using h

lemma coneTop_exact_coneStep (f : A →ₗ[R] B) (g : B →ₗ[R] C) (x : R)
    (hf : Injective f) (hfg : Exact f g) : Exact (coneTop f x) (coneStep f g x) := by
  apply LinearMap.exact_of_comp_of_mem_range
    (coneStep_comp_coneTop f g x (LinearMap.ext hfg.apply_apply_eq_zero))
  rintro ⟨a,b⟩ hab
  have hfirst : f a + x • b = 0 := congrArg Prod.fst hab
  have hsecond : g b = 0 := by simpa using congrArg Prod.snd hab
  obtain ⟨c, hc⟩ := (hfg b).mp hsecond
  have ha : a = -(x • c) := by
    apply hf
    rw [map_neg, map_smul, hc]
    exact eq_neg_of_add_eq_zero_left hfirst
  refine ⟨-c, ?_⟩
  ext <;> simp [ha, hc]

lemma coneStep_exact (f : A →ₗ[R] B) (g : B →ₗ[R] C) (h : C →ₗ[R] D) (x : R)
    (hfg : Exact f g) (hgh : Exact g h) : Exact (coneStep f g x) (coneStep g h x) := by
  apply LinearMap.exact_of_comp_of_mem_range
    (coneStep_comp f g h x (LinearMap.ext hfg.apply_apply_eq_zero)
      (LinearMap.ext hgh.apply_apply_eq_zero))
  rintro ⟨b,c⟩ hbc
  have hfirst : g b + x • c = 0 := congrArg Prod.fst hbc
  have hsecond : h c = 0 := by simpa using congrArg Prod.snd hbc
  obtain ⟨e, he⟩ := (hgh c).mp hsecond
  have hz : g (b + x • e) = 0 := by simpa [he] using hfirst
  obtain ⟨a, ha⟩ := (hfg _).mp hz
  refine ⟨(a, -e), ?_⟩
  ext <;> simp [ha, he]

lemma coneStep_exact_coneBottom (f : A →ₗ[R] B) (g : B →ₗ[R] C) (x : R)
    (hfg : Exact f g) (hx : IsSMulRegular (C ⧸ LinearMap.range g) x) :
    Exact (coneStep f g x) (coneBottom g x) := by
  apply LinearMap.exact_of_comp_of_mem_range
    (coneBottom_comp_coneStep f g x (LinearMap.ext hfg.apply_apply_eq_zero))
  rintro ⟨b,c⟩ hbc
  change g b + x • c = 0 at hbc
  have hc : c ∈ LinearMap.range g :=
    mem_of_isSMulRegular_quotient_of_smul_mem hx <| by
      refine ⟨-b, ?_⟩
      rw [map_neg, eq_neg_of_add_eq_zero_left hbc, neg_neg]
  obtain ⟨e, he⟩ := hc
  have hz : g (b + x • e) = 0 := by simpa [he] using hbc
  obtain ⟨a, ha⟩ := (hfg _).mp hz
  refine ⟨(a, -e), ?_⟩
  ext <;> simp [ha, he]

lemma coneTop_exact_coneBottom (f : A →ₗ[R] B) (x : R)
    (hf : Injective f) (hx : IsSMulRegular (B ⧸ LinearMap.range f) x) :
    Exact (coneTop f x) (coneBottom f x) := by
  apply LinearMap.exact_of_comp_of_mem_range (coneBottom_comp_coneTop f x)
  rintro ⟨a,b⟩ hab
  change f a + x • b = 0 at hab
  have hb : b ∈ LinearMap.range f :=
    mem_of_isSMulRegular_quotient_of_smul_mem hx <| by
      refine ⟨-a, ?_⟩
      rw [map_neg, eq_neg_of_add_eq_zero_left hab, neg_neg]
  obtain ⟨c, hc⟩ := hb
  have ha : a = -(x • c) := by
    apply hf
    rw [map_neg, map_smul, hc]
    exact eq_neg_of_add_eq_zero_left hab
  refine ⟨-c, ?_⟩
  ext <;> simp [ha, hc]

lemma range_coneBottom (f : A →ₗ[R] B) (x : R) :
    LinearMap.range (coneBottom f x) = LinearMap.range f ⊔ x • (⊤ : Submodule R B) := by
  ext b
  constructor
  · rintro ⟨⟨a,c⟩, rfl⟩
    change f a + x • c ∈ LinearMap.range f ⊔ x • (⊤ : Submodule R B)
    apply Submodule.add_mem
    · exact (show LinearMap.range f ≤ LinearMap.range f ⊔ x • (⊤ : Submodule R B)
        from le_sup_left) (LinearMap.mem_range_self f a)
    · apply (show x • (⊤ : Submodule R B) ≤ LinearMap.range f ⊔ x • (⊤ : Submodule R B)
        from le_sup_right)
      exact Submodule.smul_mem_pointwise_smul c x ⊤ Submodule.mem_top
  · intro hb
    obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.mp hb
    obtain ⟨a, rfl⟩ := hu
    obtain ⟨c, _, hc⟩ := (Submodule.mem_smul_pointwise_iff_exists v x (⊤ : Submodule R B)).mp hv
    exact ⟨(a,c), by simp [hc, huv]⟩

lemma range_scalar_id (x : R) :
    LinearMap.range (x • (LinearMap.id : R →ₗ[R] R)) = x • (⊤ : Submodule R R) := by
  ext b
  constructor
  · rintro ⟨a, rfl⟩
    exact Submodule.smul_mem_pointwise_smul a x ⊤ Submodule.mem_top
  · intro hb
    obtain ⟨a, _, ha⟩ := (Submodule.mem_smul_pointwise_iff_exists b x (⊤ : Submodule R R)).mp hb
    exact ⟨a, ha⟩

open Function LinearMap RingTheory.Sequence
open scoped Pointwise
variable {R : Type*} [CommRing R]

abbrev Term1 (R : Type*) := ((R × R) × R) × R
abbrev Term2 (R : Type*) := (R × (R × R)) × ((R × R) × R)
abbrev Term3 (R : Type*) := R × (R × (R × R))

def twoD1 (x y : R) : R × R →ₗ[R] R :=
  coneBottom (x • (LinearMap.id : R →ₗ[R] R)) y

def twoD2 (x y : R) : R →ₗ[R] R × R :=
  coneTop (x • (LinearMap.id : R →ₗ[R] R)) y

def threeD1 (x y z : R) : (R × R) × R →ₗ[R] R := coneBottom (twoD1 x y) z
def threeD2 (x y z : R) : R × (R × R) →ₗ[R] (R × R) × R :=
  coneStep (twoD2 x y) (twoD1 x y) z
def threeD3 (x y z : R) : R →ₗ[R] R × (R × R) := coneTop (twoD2 x y) z

/-- The four actual Koszul differentials in recursively ordered wedge bases. -/
def d1 (q : Fin 4 → R) : Term1 R →ₗ[R] R := coneBottom (threeD1 (q 0) (q 1) (q 2)) (q 3)
def d2 (q : Fin 4 → R) : Term2 R →ₗ[R] Term1 R :=
  coneStep (threeD2 (q 0) (q 1) (q 2)) (threeD1 (q 0) (q 1) (q 2)) (q 3)
def d3 (q : Fin 4 → R) : Term3 R →ₗ[R] Term2 R :=
  coneStep (threeD3 (q 0) (q 1) (q 2)) (threeD2 (q 0) (q 1) (q 2)) (q 3)
def d4 (q : Fin 4 → R) : R →ₗ[R] Term3 R :=
  coneTop (threeD3 (q 0) (q 1) (q 2)) (q 3)

lemma two_complex (x y : R) : (twoD1 x y).comp (twoD2 x y) = 0 :=
  coneBottom_comp_coneTop _ y
lemma three_complex_top (x y z : R) : (threeD2 x y z).comp (threeD3 x y z) = 0 :=
  coneStep_comp_coneTop _ _ z (two_complex x y)
lemma three_complex_bottom (x y z : R) : (threeD1 x y z).comp (threeD2 x y z) = 0 :=
  coneBottom_comp_coneStep _ _ z (two_complex x y)

theorem differentials_comp (q : Fin 4 → R) :
    (d3 q).comp (d4 q) = 0 ∧ (d2 q).comp (d3 q) = 0 ∧ (d1 q).comp (d2 q) = 0 :=
  ⟨coneStep_comp_coneTop _ _ (q 3) (three_complex_top _ _ _),
   coneStep_comp _ _ _ (q 3) (three_complex_top _ _ _) (three_complex_bottom _ _ _),
   coneBottom_comp_coneStep _ _ (q 3) (three_complex_bottom _ _ _)⟩

lemma range_twoD1 (x y : R) :
    LinearMap.range (twoD1 x y) = Ideal.ofList [x,y] • (⊤ : Submodule R R) := by
  rw [twoD1, range_coneBottom, range_scalar_id]
  simp only [Ideal.ofList_cons_smul, Ideal.ofList_nil, Submodule.bot_smul, sup_bot_eq]

lemma range_threeD1 (x y z : R) :
    LinearMap.range (threeD1 x y z) = Ideal.ofList [x,y,z] • (⊤ : Submodule R R) := by
  rw [threeD1, range_coneBottom, range_twoD1]
  simp only [Ideal.ofList_cons_smul, Ideal.ofList_nil, Submodule.bot_smul, sup_bot_eq, sup_assoc]

theorem range_d1 (q : Fin 4 → R) :
    LinearMap.range (d1 q) = Ideal.ofList [q 0,q 1,q 2,q 3] • (⊤ : Submodule R R) := by
  rw [d1, range_coneBottom, range_threeD1]
  simp only [Ideal.ofList_cons_smul, Ideal.ofList_nil, Submodule.bot_smul, sup_bot_eq, sup_assoc]

/-- Exactness of the actual four-generator Koszul complex, proved by cycle
chasing through its three successive mapping cones. -/
theorem acyclic_of_isWeaklyRegular (q : Fin 4 → R)
    (hreg : IsWeaklyRegular R [q 0,q 1,q 2,q 3]) :
    Injective (d4 q) ∧ Exact (d4 q) (d3 q) ∧ Exact (d3 q) (d2 q) ∧ Exact (d2 q) (d1 q) := by
  have hx : IsSMulRegular R (q 0) :=
    ((isWeaklyRegular_cons_iff R (q 0) [q 1,q 2,q 3]).mp hreg).1
  have hy : IsSMulRegular
      (R ⧸ LinearMap.range ((q 0) • (LinearMap.id : R →ₗ[R] R))) (q 1) := by
    rw [range_scalar_id]
    have hh := hreg.regular_mod_prev 1 (by simp)
    change IsSMulRegular (R ⧸ (Ideal.ofList [q 0] • (⊤ : Submodule R R))) (q 1) at hh
    rw [Ideal.ofList_cons_smul, Ideal.ofList_nil, Submodule.bot_smul, sup_bot_eq] at hh
    exact hh
  have hz : IsSMulRegular (R ⧸ LinearMap.range (twoD1 (q 0) (q 1))) (q 2) := by
    rw [range_twoD1]
    exact hreg.regular_mod_prev 2 (by simp)
  have hw : IsSMulRegular (R ⧸ LinearMap.range (threeD1 (q 0) (q 1) (q 2))) (q 3) := by
    rw [range_threeD1]
    exact hreg.regular_mod_prev 3 (by simp)
  have hinj1 : Injective ((q 0) • (LinearMap.id : R →ₗ[R] R)) := hx
  have hinj2 : Injective (twoD2 (q 0) (q 1)) := coneTop_injective _ _ hinj1
  have hex2 : Exact (twoD2 (q 0) (q 1)) (twoD1 (q 0) (q 1)) :=
    coneTop_exact_coneBottom _ _ hinj1 hy
  have hinj3 : Injective (threeD3 (q 0) (q 1) (q 2)) := coneTop_injective _ _ hinj2
  have hex32 : Exact (threeD3 (q 0) (q 1) (q 2)) (threeD2 (q 0) (q 1) (q 2)) :=
    coneTop_exact_coneStep _ _ _ hinj2 hex2
  have hex21 : Exact (threeD2 (q 0) (q 1) (q 2)) (threeD1 (q 0) (q 1) (q 2)) :=
    coneStep_exact_coneBottom _ _ _ hex2 hz
  exact ⟨coneTop_injective _ _ hinj3,
    coneTop_exact_coneStep _ _ _ hinj3 hex32,
    coneStep_exact _ _ _ _ hex32 hex21,
    coneStep_exact_coneBottom _ _ _ hex21 hw⟩

/-- Unconditional exactness for four distinct coordinate powers, with arbitrary
exponents and over any commutative coefficient ring. -/
theorem coordinatePowers_acyclic (K : Type*) [CommRing K] (e : Fin 4 → ℕ) :
    let q : Fin 4 → MvPolynomial (Fin 4) K := fun i => MvPolynomial.X i ^ e i
    Injective (d4 q) ∧ Exact (d4 q) (d3 q) ∧ Exact (d3 q) (d2 q) ∧ Exact (d2 q) (d1 q) := by
  apply acyclic_of_isWeaklyRegular
  simpa using FrobergFour.RegularWitness.coordinatePowers_isWeaklyRegular
    (K := K) [0,1,2,3] (by decide) e

open Function LinearMap
variable {R : Type*} [CommRing R]

/-- Wedge by the indicated generator basis vector, from degree zero. -/
def s0 (i : Fin 4) : R →ₗ[R] Term1 R where
  toFun a := if i = 0 then (((a,0),0),0) else if i = 1 then (((0,a),0),0)
    else if i = 2 then (((0,0),a),0) else (((0,0),0),a)
  map_add' a b := by fin_cases i <;> ext <;> simp
  map_smul' a b := by fin_cases i <;> ext <;> simp

/-- Wedge by a generator basis vector, from degree one. -/
def s1 (i : Fin 4) : Term1 R →ₗ[R] Term2 R where
  toFun u := if i = 0 then
      ((-u.1.1.2,(-u.1.2,0)),((-u.2,0),0))
    else if i = 1 then
      ((u.1.1.1,(0,-u.1.2)),((0,-u.2),0))
    else if i = 2 then
      ((0,(u.1.1.1,u.1.1.2)),((0,0),-u.2))
    else ((0,(0,0)),u.1)
  map_add' a b := by fin_cases i <;> ext <;> simp [add_comm]
  map_smul' a b := by fin_cases i <;> ext <;> simp

/-- Wedge by a generator basis vector, from degree two. -/
def s2 (i : Fin 4) : Term2 R →ₗ[R] Term3 R where
  toFun u := if i = 0 then (u.1.2.2,(u.2.1.2,(u.2.2,0)))
    else if i = 1 then (-u.1.2.1,(-u.2.1.1,(0,u.2.2)))
    else if i = 2 then (u.1.1,(0,(-u.2.1.1,-u.2.1.2)))
    else (0,u.1)
  map_add' a b := by fin_cases i <;> ext <;> simp [add_comm]
  map_smul' a b := by fin_cases i <;> ext <;> simp

/-- Wedge by a generator basis vector, from degree three. -/
def s3 (i : Fin 4) : Term3 R →ₗ[R] R where
  toFun u := if i = 0 then -u.2.2.2 else if i = 1 then u.2.2.1
    else if i = 2 then -u.2.1 else u.1
  map_add' a b := by fin_cases i <;> simp [add_comm]
  map_smul' a b := by fin_cases i <;> simp

lemma d1_apply (q : Fin 4 → R) (u : Term1 R) :
    d1 q u = q 0 * u.1.1.1 + q 1 * u.1.1.2 + q 2 * u.1.2 + q 3 * u.2 := rfl

theorem homotopy_degree0 (q : Fin 4 → R) (i : Fin 4) :
    (d1 q).comp (s0 i) = q i • LinearMap.id := by
  apply LinearMap.ext
  intro a
  fin_cases i <;> simp [d1, threeD1, twoD1, coneBottom, s0, smul_eq_mul]

theorem homotopy_degree1 (q : Fin 4 → R) (i : Fin 4) :
    (d2 q).comp (s1 i) + (s0 i).comp (d1 q) = q i • LinearMap.id := by
  apply LinearMap.ext
  intro a
  fin_cases i <;> ext <;>
    simp [d1, d2, threeD1, threeD2, twoD1, twoD2, coneStep, coneBottom, coneTop,
      s0, s1, smul_eq_mul] <;> ring

theorem homotopy_degree2 (q : Fin 4 → R) (i : Fin 4) :
    (d3 q).comp (s2 i) + (s1 i).comp (d2 q) = q i • LinearMap.id := by
  apply LinearMap.ext
  intro a
  fin_cases i <;> ext <;>
    simp [d2, d3, threeD1, threeD2, threeD3, twoD1, twoD2, coneStep, coneBottom, coneTop,
      s1, s2, smul_eq_mul] <;> ring

theorem homotopy_degree3 (q : Fin 4 → R) (i : Fin 4) :
    (d4 q).comp (s3 i) + (s2 i).comp (d3 q) = q i • LinearMap.id := by
  apply LinearMap.ext
  intro a
  fin_cases i <;> ext <;>
    simp [d3, d4, threeD2, threeD3, twoD1, twoD2, coneStep, coneBottom, coneTop,
      s2, s3, smul_eq_mul]

theorem homotopy_degree4 (q : Fin 4 → R) (i : Fin 4) :
    (s3 i).comp (d4 q) = q i • LinearMap.id := by
  apply LinearMap.ext
  intro a
  fin_cases i <;>
    simp [d4, threeD3, twoD2, coneTop, s3, smul_eq_mul]

open Function LinearMap
variable {R : Type*} [CommRing R]

/-- The generated ideal kills every positive homology module, as witnessed
by the displayed scalar homotopies. -/
theorem ideal_annihilates_positive_homology (q : Fin 4 → R) :
    Ideal.span (Set.range q) ≤ Module.annihilator R (LinearMap.ker (d4 q)) ∧
    Ideal.span (Set.range q) ≤ FrobergFour.Resolution.homologyAnnihilator (d4 q) (d3 q) ∧
    Ideal.span (Set.range q) ≤ FrobergFour.Resolution.homologyAnnihilator (d3 q) (d2 q) ∧
    Ideal.span (Set.range q) ≤ FrobergFour.Resolution.homologyAnnihilator (d2 q) (d1 q) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply Ideal.span_le.mpr
    rintro _ ⟨i, rfl⟩
    apply Module.mem_annihilator.mpr
    intro a
    apply Subtype.ext
    have h := LinearMap.congr_fun (homotopy_degree4 q i) a.val
    simpa [a.property] using h.symm
  · apply FrobergFour.Resolution.span_le_homologyAnnihilator q
    intro i
    exact FrobergFour.Resolution.mem_homologyAnnihilator_of_homotopy
      (s3 i) (s2 i) (homotopy_degree3 q i)
  · apply FrobergFour.Resolution.span_le_homologyAnnihilator q
    intro i
    exact FrobergFour.Resolution.mem_homologyAnnihilator_of_homotopy
      (s2 i) (s1 i) (homotopy_degree2 q i)
  · apply FrobergFour.Resolution.span_le_homologyAnnihilator q
    intro i
    exact FrobergFour.Resolution.mem_homologyAnnihilator_of_homotopy
      (s1 i) (s0 i) (homotopy_degree1 q i)

def coordinates1 : Term1 R ≃ₗ[R] (Fin 4 → R) where
  toFun u := ![u.1.1.1,u.1.1.2,u.1.2,u.2]
  invFun a := (((a 0,a 1),a 2),a 3)
  left_inv u := by rcases u with ⟨⟨⟨a,b⟩,c⟩,d⟩; rfl
  right_inv a := by funext i; fin_cases i <;> rfl
  map_add' a b := by funext i; fin_cases i <;> rfl
  map_smul' a b := by funext i; fin_cases i <;> rfl

def coordinates2 : Term2 R ≃ₗ[R] (Fin 6 → R) where
  toFun u := ![u.1.1,u.1.2.1,u.1.2.2,u.2.1.1,u.2.1.2,u.2.2]
  invFun a := ((a 0,(a 1,a 2)),((a 3,a 4),a 5))
  left_inv u := by rcases u with ⟨⟨a,⟨b,c⟩⟩,⟨⟨d,e⟩,f⟩⟩; rfl
  right_inv a := by funext i; fin_cases i <;> rfl
  map_add' a b := by funext i; fin_cases i <;> rfl
  map_smul' a b := by funext i; fin_cases i <;> rfl

def coordinates3 : Term3 R ≃ₗ[R] (Fin 4 → R) where
  toFun u := ![u.1,u.2.1,u.2.2.1,u.2.2.2]
  invFun a := (a 0,(a 1,(a 2,a 3)))
  left_inv u := by rcases u with ⟨a,⟨b,⟨c,d⟩⟩⟩; rfl
  right_inv a := by funext i; fin_cases i <;> rfl
  map_add' a b := by funext i; fin_cases i <;> rfl
  map_smul' a b := by funext i; fin_cases i <;> rfl

/-- The same actual complex in ordinary vectors of lengths1,4,6,4,1. -/
def coordinateD1 (q : Fin 4 → R) : (Fin 4 → R) →ₗ[R] R :=
  (d1 q).comp coordinates1.symm.toLinearMap
def coordinateD2 (q : Fin 4 → R) : (Fin 6 → R) →ₗ[R] (Fin 4 → R) :=
  coordinates1.toLinearMap.comp ((d2 q).comp coordinates2.symm.toLinearMap)
def coordinateD3 (q : Fin 4 → R) : (Fin 4 → R) →ₗ[R] (Fin 6 → R) :=
  coordinates2.toLinearMap.comp ((d3 q).comp coordinates3.symm.toLinearMap)
def coordinateD4 (q : Fin 4 → R) : R →ₗ[R] (Fin 4 → R) :=
  coordinates3.toLinearMap.comp (d4 q)

@[simp] theorem coordinateD1_apply (q : Fin 4 → R) (a : Fin 4 → R) :
    coordinateD1 q a = ∑ i, q i * a i := by
  simp [coordinateD1, d1_apply, coordinates1, Fin.sum_univ_succ, add_assoc]

lemma exact_transport
    {A B C A' B' C' : Type*}
    [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    [AddCommGroup A'] [AddCommGroup B'] [AddCommGroup C']
    [Module R A] [Module R B] [Module R C]
    [Module R A'] [Module R B'] [Module R C']
    (eA : A ≃ₗ[R] A') (eB : B ≃ₗ[R] B') (eC : C ≃ₗ[R] C')
    {f : A →ₗ[R] B} {g : B →ₗ[R] C} (hfg : Exact f g) :
    Exact (eB.toLinearMap.comp (f.comp eA.symm.toLinearMap))
      (eC.toLinearMap.comp (g.comp eB.symm.toLinearMap)) := by
  intro b
  constructor
  · intro hb
    have hz : g (eB.symm b) = 0 := by
      apply eC.injective
      simpa using hb
    obtain ⟨a, ha⟩ := (hfg _).mp hz
    refine ⟨eA a, ?_⟩
    simp [ha]
  · rintro ⟨a, rfl⟩
    simp [hfg.apply_apply_eq_zero]

theorem coordinate_acyclic_of_isWeaklyRegular (q : Fin 4 → R)
    (hreg : RingTheory.Sequence.IsWeaklyRegular R [q 0,q 1,q 2,q 3]) :
    Injective (coordinateD4 q) ∧ Exact (coordinateD4 q) (coordinateD3 q) ∧
      Exact (coordinateD3 q) (coordinateD2 q) ∧ Exact (coordinateD2 q) (coordinateD1 q) := by
  obtain ⟨h4,h43,h32,h21⟩ := acyclic_of_isWeaklyRegular q hreg
  refine ⟨coordinates3.injective.comp h4, ?_, ?_, ?_⟩
  · simpa only [coordinateD4, coordinateD3, LinearEquiv.refl_symm, LinearEquiv.refl_toLinearMap, LinearMap.comp_id] using
      exact_transport (LinearEquiv.refl R R) coordinates3 coordinates2 h43
  · exact exact_transport coordinates3 coordinates2 coordinates1 h32
  · simpa only [coordinateD1, coordinateD2, LinearEquiv.refl_toLinearMap, LinearMap.id_comp] using
      exact_transport coordinates2 coordinates1 (LinearEquiv.refl R R) h21

theorem coordinatePowers_coordinate_acyclic (K : Type*) [CommRing K] (e : Fin 4 → ℕ) :
    let q : Fin 4 → MvPolynomial (Fin 4) K := fun i => MvPolynomial.X i ^ e i
    Injective (coordinateD4 q) ∧ Exact (coordinateD4 q) (coordinateD3 q) ∧
      Exact (coordinateD3 q) (coordinateD2 q) ∧ Exact (coordinateD2 q) (coordinateD1 q) := by
  apply coordinate_acyclic_of_isWeaklyRegular
  simpa using FrobergFour.RegularWitness.coordinatePowers_isWeaklyRegular
    (K := K) [0,1,2,3] (by decide) e

open LinearMap
variable {R : Type*} [CommRing R]

/-- Pair columns occur in the order `01,02,12,03,13,23`. -/
theorem coordinateD2_apply (q : Fin 4 → R) (a : Fin 6 → R) :
    coordinateD2 q a = ![
      q 1 * a 0 + q 2 * a 1 + q 3 * a 3,
      -q 0 * a 0 + q 2 * a 2 + q 3 * a 4,
      -(q 0 * a 1 + q 1 * a 2) + q 3 * a 5,
      -(q 0 * a 3 + q 1 * a 4 + q 2 * a 5)] := by
  funext i
  fin_cases i <;>
    simp [coordinateD2, d2, threeD1, threeD2, twoD1, twoD2,
      coneStep, coneBottom, coneTop, coordinates1, coordinates2, smul_eq_mul]

theorem coordinateD3_apply (q : Fin 4 → R) (a : Fin 4 → R) :
    coordinateD3 q a = ![
      q 2 * a 0 + q 3 * a 1,
      -q 1 * a 0 + q 3 * a 2,
      q 0 * a 0 + q 3 * a 3,
      -(q 1 * a 1 + q 2 * a 2),
      q 0 * a 1 - q 2 * a 3,
      q 0 * a 2 + q 1 * a 3] := by
  funext i
  fin_cases i <;>
    simp [coordinateD3, d3, threeD2, threeD3, twoD1, twoD2,
      coneStep, coneBottom, coneTop, coordinates2, coordinates3, smul_eq_mul]
  ring

theorem coordinateD4_apply (q : Fin 4 → R) (a : R) :
    coordinateD4 q a = ![q 3 * a, -q 2 * a, q 1 * a, -q 0 * a] := by
  funext i
  fin_cases i <;>
    simp [coordinateD4, d4, threeD3, twoD2, coneTop, coordinates3, smul_eq_mul]

theorem coordinate_differentials_comp (q : Fin 4 → R) :
    (coordinateD3 q).comp (coordinateD4 q) = 0 ∧
    (coordinateD2 q).comp (coordinateD3 q) = 0 ∧
    (coordinateD1 q).comp (coordinateD2 q) = 0 := by
  obtain ⟨h34,h23,h12⟩ := differentials_comp q
  refine ⟨?_, ?_, ?_⟩
  · apply LinearMap.ext
    intro a
    change coordinates2 (d3 q (coordinates3.symm (coordinates3 (d4 q a)))) = 0
    rw [LinearEquiv.symm_apply_apply]
    simpa only [LinearMap.comp_apply, LinearMap.zero_apply, map_zero] using
      congrArg coordinates2 (LinearMap.congr_fun h34 a)
  · apply LinearMap.ext
    intro a
    change coordinates1 (d2 q (coordinates2.symm (coordinates2 (d3 q (coordinates3.symm a))))) = 0
    rw [LinearEquiv.symm_apply_apply]
    simpa only [LinearMap.comp_apply, LinearMap.zero_apply, map_zero] using
      congrArg coordinates1 (LinearMap.congr_fun h23 (coordinates3.symm a))
  · apply LinearMap.ext
    intro a
    change d1 q (coordinates1.symm (coordinates1 (d2 q (coordinates2.symm a)))) = 0
    rw [LinearEquiv.symm_apply_apply]
    simpa only [LinearMap.comp_apply, LinearMap.zero_apply] using
      LinearMap.congr_fun h12 (coordinates2.symm a)

end FrobergFour.KoszulFour

module

public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.Algebra.Ring.Hom.InjSurj
public import Mathlib.Tactic

/- Reused from the earlier equal-degree Fröberg development by Vlado Vojdanovski. -/

@[expose] public section

/-!
# Gluing actual principal-localization domain charts

Pairwise nontrivial overlaps let denominator clearing propagate vanishing
between domain charts.  A unit-ideal principal cover reflects vanishing by an
annihilator-radical argument.  Thus the original ring is a domain.  If the ring
is finite dimensional over a field, it is a field, every cover generator is a
unit, and the actual principal localizations are isomorphic to the ring.
-/

noncomputable section

namespace FrobergFour.IncidenceChartGluing

variable {A ι : Type*} [CommRing A]

theorem away_map_eq_zero_iff (f a : A) :
    algebraMap A (Localization.Away f) a = 0 ↔ ∃ n : ℕ, f ^ n * a = 0 := by
  constructor
  · intro h
    have h' : algebraMap A (Localization.Away f) a =
        algebraMap A (Localization.Away f) 0 := by simpa using h
    obtain ⟨n, hn⟩ := IsLocalization.Away.exists_of_eq f h'
    exact ⟨n, by simpa using hn⟩
  · rintro ⟨n, hn⟩
    apply (IsLocalization.map_eq_zero_iff (Submonoid.powers f) (Localization.Away f) a).mpr
    exact ⟨⟨f ^ n, ⟨n, rfl⟩⟩, hn⟩

/-- Nontriviality of the actual overlap prevents the second generator from
vanishing on the first chart. -/
theorem other_generator_ne_zero (f g : A) [Nontrivial (Localization.Away (f * g))] :
    algebraMap A (Localization.Away f) g ≠ 0 := by
  let τ : Localization.Away f →+* Localization.Away (f * g) :=
    IsLocalization.Away.awayToAwayRight f g
  have hu : IsUnit (algebraMap A (Localization.Away (f * g)) g) :=
    IsLocalization.Away.isUnit_of_dvd (f * g) (dvd_mul_left g f)
  intro h
  have hh := congrArg τ h
  have hz : algebraMap A (Localization.Away (f * g)) g = 0 := by
    simpa only [τ, IsLocalization.Away.awayToAwayRight_eq, map_zero] using hh
  exact hu.ne_zero hz

theorem chart_nontrivial_of_overlap (f g : A)
    [Nontrivial (Localization.Away (f * g))] : Nontrivial (Localization.Away f) :=
  (IsLocalization.Away.awayToAwayRight f g :
    Localization.Away f →+* Localization.Away (f * g)).domain_nontrivial

/-- Denominator clearing propagates a zero from one chart to any domain chart
whose overlap with it is nontrivial. -/
theorem zero_propagation (f g a : A) [IsDomain (Localization.Away f)]
    [Nontrivial (Localization.Away (f * g))]
    (hg : algebraMap A (Localization.Away g) a = 0) :
    algebraMap A (Localization.Away f) a = 0 := by
  obtain ⟨n, hn⟩ := (away_map_eq_zero_iff g a).mp hg
  have hm := congrArg (algebraMap A (Localization.Away f)) hn
  simp only [map_mul, map_pow, map_zero] at hm
  exact (mul_eq_zero.mp hm).resolve_left (pow_ne_zero n (other_generator_ne_zero f g))

/-- A principal family generating the unit ideal reflects actual global
vanishing.  No domain or finite-dimensionality assumption is needed. -/
theorem eq_zero_of_zero_on_cover (f : ι → A)
    (hcover : Ideal.span (Set.range f) = ⊤) (a : A)
    (ha : ∀ i, algebraMap A (Localization.Away (f i)) a = 0) : a = 0 := by
  let I : Ideal A := (Submodule.span A ({a} : Set A)).annihilator
  have hs : Ideal.span (Set.range f) ≤ I.radical := by
    apply Ideal.span_le.mpr
    rintro x ⟨i, rfl⟩
    obtain ⟨n, hn⟩ := (away_map_eq_zero_iff (f i) a).mp (ha i)
    apply Ideal.mem_radical_iff.mpr
    refine ⟨n, ?_⟩
    exact (Submodule.mem_annihilator_span_singleton a (f i ^ n)).mpr hn
  have hI : I = ⊤ := Ideal.radical_eq_top.mp (top_unique (hcover ▸ hs))
  have hone : (1 : A) ∈ I := by rw [hI]; trivial
  have h := (Submodule.mem_annihilator_span_singleton a (1 : A)).mp hone
  simpa only [one_smul] using h

theorem nonempty_of_unit_cover [Nontrivial A] (f : ι → A)
    (hcover : Ideal.span (Set.range f) = ⊤) : Nonempty ι := by
  classical
  by_contra h
  have : IsEmpty ι := not_nonempty_iff.mp h
  have hrange : Set.range f = ∅ := by
    ext a
    simp only [Set.mem_range, Set.mem_empty_iff_false, iff_false]
    rintro ⟨i, _⟩
    exact isEmptyElim i
  rw [hrange, Ideal.span_empty] at hcover
  exact (bot_ne_top : (⊥ : Ideal A) ≠ ⊤) hcover

/-- Every chart map is injective under the actual domain-chart and overlap
hypotheses. -/
theorem chartMap_injective (f : ι → A) (hcover : Ideal.span (Set.range f) = ⊤)
    (hdomains : ∀ i, IsDomain (Localization.Away (f i)))
    (hoverlap : ∀ i j, Nontrivial (Localization.Away (f i * f j))) (i : ι) :
    Function.Injective (algebraMap A (Localization.Away (f i))) := by
  intro a b hab
  apply sub_eq_zero.mp
  apply eq_zero_of_zero_on_cover f hcover (a - b)
  intro j
  have : IsDomain (Localization.Away (f j)) := hdomains j
  have : Nontrivial (Localization.Away (f j * f i)) := hoverlap j i
  apply zero_propagation (f j) (f i) (a - b)
  rw [map_sub, hab, sub_self]

/-- Actual domain charts with pairwise nontrivial overlaps glue to a domain.
The unit cover of a nontrivial ring forces the indexing family to be nonempty. -/
theorem isDomain_of_principal_cover [Nontrivial A] (f : ι → A)
    (hcover : Ideal.span (Set.range f) = ⊤)
    (hdomains : ∀ i, IsDomain (Localization.Away (f i)))
    (hoverlap : ∀ i j, Nontrivial (Localization.Away (f i * f j))) : IsDomain A := by
  obtain ⟨i⟩ := nonempty_of_unit_cover f hcover
  have : IsDomain (Localization.Away (f i)) := hdomains i
  exact Function.Injective.isDomain (algebraMap A (Localization.Away (f i)))
    (chartMap_injective f hcover hdomains hoverlap i)

/-- It suffices to assume the domain property only for nontrivial principal
charts.  The overlap hypothesis supplies that nontriviality honestly. -/
theorem isDomain_of_nontrivial_principal_charts [Nontrivial A] (f : ι → A)
    (hcover : Ideal.span (Set.range f) = ⊤)
    (hdomains : ∀ i, Nontrivial (Localization.Away (f i)) →
      IsDomain (Localization.Away (f i)))
    (hoverlap : ∀ i j, Nontrivial (Localization.Away (f i * f j))) : IsDomain A := by
  apply isDomain_of_principal_cover f hcover (fun i => ?_) hoverlap
  have : Nontrivial (Localization.Away (f i * f i)) := hoverlap i i
  exact hdomains i (chart_nontrivial_of_overlap (f i) (f i))

/-- A unit principal cover of a nontrivial ring has at least one nontrivial
actual localization, even if some of its charts are empty. -/
theorem exists_nontrivial_chart [Nontrivial A] (f : ι → A)
    (hcover : Ideal.span (Set.range f) = ⊤) :
    ∃ i, Nontrivial (Localization.Away (f i)) := by
  classical
  by_contra h
  have hz (i : ι) : algebraMap A (Localization.Away (f i)) 1 = 0 := by
    have : Subsingleton (Localization.Away (f i)) :=
      not_nontrivial_iff_subsingleton.mp (fun hi => h ⟨i, hi⟩)
    exact Subsingleton.elim _ _
  exact one_ne_zero (eq_zero_of_zero_on_cover f hcover 1 hz)

theorem nontrivial_chartMap_injective (f : ι → A)
    (hcover : Ideal.span (Set.range f) = ⊤)
    (hdomains : ∀ i, Nontrivial (Localization.Away (f i)) →
      IsDomain (Localization.Away (f i)))
    (hoverlap : ∀ i j, Nontrivial (Localization.Away (f i)) →
      Nontrivial (Localization.Away (f j)) → Nontrivial (Localization.Away (f i * f j)))
    (i : ι) (hi : Nontrivial (Localization.Away (f i))) :
    Function.Injective (algebraMap A (Localization.Away (f i))) := by
  intro a b hab
  apply sub_eq_zero.mp
  apply eq_zero_of_zero_on_cover f hcover (a - b)
  intro j
  rcases subsingleton_or_nontrivial (Localization.Away (f j)) with hj | hj
  · exact Subsingleton.elim _ _
  · have : IsDomain (Localization.Away (f j)) := hdomains j hj
    have : Nontrivial (Localization.Away (f j * f i)) := hoverlap j i hj hi
    apply zero_propagation (f j) (f i) (a - b)
    rw [map_sub, hab, sub_self]

/-- The domain gluing theorem allowing empty charts. Only pairs of nontrivial
charts must have nontrivial overlaps. -/
theorem isDomain_of_nontrivial_cover [Nontrivial A] (f : ι → A)
    (hcover : Ideal.span (Set.range f) = ⊤)
    (hdomains : ∀ i, Nontrivial (Localization.Away (f i)) →
      IsDomain (Localization.Away (f i)))
    (hoverlap : ∀ i j, Nontrivial (Localization.Away (f i)) →
      Nontrivial (Localization.Away (f j)) → Nontrivial (Localization.Away (f i * f j))) :
    IsDomain A := by
  obtain ⟨i, hi⟩ := exists_nontrivial_chart f hcover
  have : IsDomain (Localization.Away (f i)) := hdomains i hi
  exact Function.Injective.isDomain (algebraMap A (Localization.Away (f i)))
    (nontrivial_chartMap_injective f hcover hdomains hoverlap i hi)

section FiniteDimensional

variable (k : Type*) [Field k] [Algebra k A] [FiniteDimensional k A] [Nontrivial A]

include k

/-- The finite-dimensional algebra in the incidence construction is a field,
proved from its actual principal-localization cover. -/
theorem isField_of_principal_charts (f : ι → A)
    (hcover : Ideal.span (Set.range f) = ⊤)
    (hdomains : ∀ i, Nontrivial (Localization.Away (f i)) →
      IsDomain (Localization.Away (f i)))
    (hoverlap : ∀ i j, Nontrivial (Localization.Away (f i * f j))) : IsField A := by
  have : IsDomain A := isDomain_of_nontrivial_principal_charts f hcover hdomains hoverlap
  exact @Field.toIsField A (fieldOfFiniteDimensional k A)

theorem isField_of_nontrivial_cover (f : ι → A)
    (hcover : Ideal.span (Set.range f) = ⊤)
    (hdomains : ∀ i, Nontrivial (Localization.Away (f i)) →
      IsDomain (Localization.Away (f i)))
    (hoverlap : ∀ i j, Nontrivial (Localization.Away (f i)) →
      Nontrivial (Localization.Away (f j)) → Nontrivial (Localization.Away (f i * f j))) :
    IsField A := by
  have : IsDomain A := isDomain_of_nontrivial_cover f hcover hdomains hoverlap
  exact @Field.toIsField A (fieldOfFiniteDimensional k A)

theorem nontrivial_generator_isUnit (f : ι → A) (hcover : Ideal.span (Set.range f) = ⊤)
    (hdomains : ∀ i, Nontrivial (Localization.Away (f i)) →
      IsDomain (Localization.Away (f i)))
    (hoverlap : ∀ i j, Nontrivial (Localization.Away (f i)) →
      Nontrivial (Localization.Away (f j)) → Nontrivial (Localization.Away (f i * f j)))
    (i : ι) (hi : Nontrivial (Localization.Away (f i))) : IsUnit (f i) := by
  have : IsDomain A := isDomain_of_nontrivial_cover f hcover hdomains hoverlap
  have : Nontrivial (Localization.Away (f i)) := hi
  have hfi : f i ≠ 0 := by
    intro h
    have hu := IsLocalization.Away.algebraMap_isUnit (f i) (S := Localization.Away (f i))
    exact hu.ne_zero (by rw [h, map_zero])
  exact FiniteDimensional.isUnit k hfi

def nontrivialChartEquiv (f : ι → A) (hcover : Ideal.span (Set.range f) = ⊤)
    (hdomains : ∀ i, Nontrivial (Localization.Away (f i)) →
      IsDomain (Localization.Away (f i)))
    (hoverlap : ∀ i j, Nontrivial (Localization.Away (f i)) →
      Nontrivial (Localization.Away (f j)) → Nontrivial (Localization.Away (f i * f j)))
    (i : ι) (hi : Nontrivial (Localization.Away (f i))) :
    A ≃ₐ[A] Localization.Away (f i) :=
  IsLocalization.atUnit A (Localization.Away (f i)) (f i)
    (nontrivial_generator_isUnit k f hcover hdomains hoverlap i hi)

@[simp] theorem nontrivialChartEquiv_apply (f : ι → A)
    (hcover : Ideal.span (Set.range f) = ⊤)
    (hdomains : ∀ i, Nontrivial (Localization.Away (f i)) →
      IsDomain (Localization.Away (f i)))
    (hoverlap : ∀ i j, Nontrivial (Localization.Away (f i)) →
      Nontrivial (Localization.Away (f j)) → Nontrivial (Localization.Away (f i * f j)))
    (i : ι) (hi : Nontrivial (Localization.Away (f i))) (a : A) :
    nontrivialChartEquiv k f hcover hdomains hoverlap i hi a =
      algebraMap A (Localization.Away (f i)) a := rfl

theorem generator_isUnit (f : ι → A) (hcover : Ideal.span (Set.range f) = ⊤)
    (hdomains : ∀ i, Nontrivial (Localization.Away (f i)) →
      IsDomain (Localization.Away (f i)))
    (hoverlap : ∀ i j, Nontrivial (Localization.Away (f i * f j))) (i : ι) : IsUnit (f i) := by
  have : IsDomain A := isDomain_of_nontrivial_principal_charts f hcover hdomains hoverlap
  have : Nontrivial (Localization.Away (f i * f i)) := hoverlap i i
  have : Nontrivial (Localization.Away (f i)) := chart_nontrivial_of_overlap (f i) (f i)
  have hfi : f i ≠ 0 := by
    intro h
    have hu := IsLocalization.Away.algebraMap_isUnit (f i) (S := Localization.Away (f i))
    exact hu.ne_zero (by rw [h, map_zero])
  exact FiniteDimensional.isUnit k hfi

/-- Each actual principal chart is the original algebra after the cover
generators have been proved globally invertible. -/
def chartEquiv (f : ι → A) (hcover : Ideal.span (Set.range f) = ⊤)
    (hdomains : ∀ i, Nontrivial (Localization.Away (f i)) →
      IsDomain (Localization.Away (f i)))
    (hoverlap : ∀ i j, Nontrivial (Localization.Away (f i * f j))) (i : ι) :
    A ≃ₐ[A] Localization.Away (f i) :=
  IsLocalization.atUnit A (Localization.Away (f i)) (f i)
    (generator_isUnit k f hcover hdomains hoverlap i)

@[simp] theorem chartEquiv_apply (f : ι → A) (hcover : Ideal.span (Set.range f) = ⊤)
    (hdomains : ∀ i, Nontrivial (Localization.Away (f i)) →
      IsDomain (Localization.Away (f i)))
    (hoverlap : ∀ i j, Nontrivial (Localization.Away (f i * f j))) (i : ι) (a : A) :
    chartEquiv k f hcover hdomains hoverlap i a =
      algebraMap A (Localization.Away (f i)) a := rfl

end FiniteDimensional

end FrobergFour.IncidenceChartGluing

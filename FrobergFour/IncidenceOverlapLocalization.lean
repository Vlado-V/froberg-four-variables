module

public import FrobergFour.IncidenceChartGluing

/- Reused from the earlier equal-degree Fröberg development by Vlado Vojdanovski. -/

@[expose] public section

/-!
# Nonempty overlaps detected in a domain chart

A second principal function that stays nonzero in an integral principal chart
gives a nonempty actual overlap. This uses only the concrete localizations;
the original ring need not already be reduced or integral.
-/

namespace FrobergFour.Incidence

variable {A : Type*} [CommRing A]

theorem nontrivial_overlap_of_domain_chart (f g : A)
    [IsDomain (Localization.Away f)]
    (hg : algebraMap A (Localization.Away f) g ≠ 0) :
    Nontrivial (Localization.Away (f * g)) := by
  classical
  by_contra h
  have hs : Subsingleton (Localization.Away (f * g)) :=
    not_nontrivial_iff_subsingleton.mp h
  have hzero : (0 : A) ∈ Submonoid.powers (f * g) :=
    (IsLocalization.subsingleton_iff (M := Submonoid.powers (f * g))
      (S := Localization.Away (f * g))).mp hs
  obtain ⟨n, hn⟩ := hzero
  have hf : algebraMap A (Localization.Away f) f ≠ 0 :=
    (IsLocalization.Away.algebraMap_isUnit (S := Localization.Away f) f).ne_zero
  have hfg : algebraMap A (Localization.Away f) (f * g) ≠ 0 := by
    rw [map_mul]
    exact mul_ne_zero hf hg
  have hh := congrArg (algebraMap A (Localization.Away f)) hn
  simp only [map_pow, map_zero] at hh
  exact (pow_ne_zero n hfg) hh

end FrobergFour.Incidence

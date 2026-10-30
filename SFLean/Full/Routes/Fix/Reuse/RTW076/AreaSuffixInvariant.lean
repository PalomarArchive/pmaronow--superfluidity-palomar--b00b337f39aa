module

-- Reused proof work from RTW076.
public import SFLean.Full.Routes.Fix.Reuse.RTW076.Segments

@[expose] public section

noncomputable section

open SFLean.Full.Routes
open scoped Classical

namespace SFLean.Full.Routes.Fix.Reuse.RTW076

theorem AreaSuffixInvariantStatement_holds :
    SFLean.Full.Routes.AreaSuffixInvariantStatement := by
  intro H hH x B ω hpass b k _
  have hn : 0 < H / 64 := by omega
  have hp := areaSegment_path H x ω b
  have hcomp : ∀ z ∈ areaSegment H x ω b, z ∈ B →
      (component 1 B z).Finite ∧
        anchor H x ω b ∈ exterior (component 1 B z) ∧
        anchor H x ω (b + 1) ∈ exterior (component 1 B z) := by
    intro z hz hzb
    have hzP := areaSegment_subset_polygon H x ω b hn hz
    have hmet : component 1 B z ∈ metComponents B (polygon H x ω) := by
      simp only [metComponents, List.mem_toFinset, List.mem_map, List.mem_filter,
        decide_eq_true_eq]
      exact ⟨z, ⟨hzP, hzb⟩, rfl⟩
    refine ⟨hpass.1.1 _ hmet, ?_, ?_⟩
    · simpa only [fill, Set.mem_compl_iff, not_not] using hpass.2 _ hmet b
    · simpa only [fill, Set.mem_compl_iff, not_not] using hpass.2 _ hmet (b + 1)
  exact (iterated_suffix hp.1 hp.2.1 hp.2.2.1 hcomp k).2.2.2

end SFLean.Full.Routes.Fix.Reuse.RTW076

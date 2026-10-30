module

public import SFLean.W.RTW079.Splices
public import SFLean.W.RTW079.AreaPaths
public import SFLean.W.RTW079.Containment

@[expose] public section

noncomputable section
open scoped Classical
open SFLean.Full.Routes

namespace SFLean.Full.W.RTW079

theorem AreaCorrectedSupportStatement_holds :
    SFLean.Full.Routes.AreaCorrectedSupportStatement := by
  intro H hH x B ω hpass
  have hn : 1 ≤ H/64 := by omega
  have hsegments : ∀ b : Fin 4,
      supported B (polygon H x ω) (detour B (areaSegment H x ω b)) := by
    intro b
    obtain ⟨c, hc⟩ := areaBase_end H ω b
    obtain ⟨hchain, hhead, hlast⟩ := areaSegment_path H x ω b
    have hl : (areaSegment H x ω b).getLast? = some (anchor H x ω c) := by
      simpa only [hc, anchor] using hlast
    have hends : ∀ C ∈ metComponents B (polygon H x ω),
        anchor H x ω b ∈ exterior C ∧ anchor H x ω c ∈ exterior C := by
      intro C hC
      constructor
      · simpa only [fill, Set.mem_compl_iff, not_not] using hpass.2 C hC b
      · simpa only [fill, Set.mem_compl_iff, not_not] using hpass.2 C hC c
    exact detour_supported B (polygon H x ω) (areaSegment H x ω b)
      (anchor H x ω b) (anchor H x ω c) hpass.1.1 hends
      (anchor_good H hn x ω B hpass.2 b) (anchor_good H hn x ω B hpass.2 c)
      hchain hhead hl (areaSegment_cells H hn x ω b)
  have hsupport : ∀ z ∈ areaCorrected H x B ω, z ∈ polygon H x ω ∨
      ∃ C ∈ metComponents B (polygon H x ω), z ∈ shell C := by
    intro z hz
    obtain ⟨b, _, hz⟩ := List.mem_flatMap.1 hz
    exact hsegments b z (List.mem_of_mem_dropLast hz)
  exact ⟨hsupport, support_near hpass.1 hsupport, polygon_near_cube H hH x ω⟩

end SFLean.Full.W.RTW079

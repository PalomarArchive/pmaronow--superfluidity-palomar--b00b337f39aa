module

public import SFLean.W.RTW044.LevelCounts

@[expose] public section

noncomputable section
open scoped Classical
namespace SFLean.Full.W.RTW044
open SFLean.Full.Routes

theorem winding_lift_proximity (K : ℕ) (ω : WindingSeed K) :
    ∀ z ∈ windingLift K ω, ∃ t ≤ K,
      intCoord z 0 = t ∧ dist z (windingBase K ω t) ≤ 1 := by
  intro z hz
  simp only [windingLift, SFLean.Full.Routes.segment, List.mem_append] at hz
  rcases hz with hz | hz
  · obtain ⟨s, hs, hz⟩ := List.mem_flatMap.mp hz
    have hsK := List.mem_range.mp hs
    rw [(winding_step_decomposition K s ω).1] at hz
    rcases List.mem_cons.mp hz with rfl | hz
    · exact ⟨s, Nat.le_of_lt hsK, windingBase_level K s ω,
        vertex_dist_self (windingBase K ω s)⟩
    · have hh := (winding_step_decomposition K s ω).2.2 z hz
      exact ⟨s+1, by omega, hh⟩
  · have heq := List.mem_singleton.mp hz
    subst z
    exact ⟨K, le_rfl, windingBase_level K K ω,
      vertex_dist_self (windingBase K ω K)⟩

theorem WindingLevelsStatement_holds : SFLean.Full.Routes.WindingLevelsStatement := by
  intro K hK ω
  exact ⟨winding_periodic_levels K ω, winding_lift_proximity K ω⟩

end SFLean.Full.W.RTW044

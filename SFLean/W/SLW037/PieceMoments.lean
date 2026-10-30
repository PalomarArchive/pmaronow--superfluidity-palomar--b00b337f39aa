module

public import SFLean.W.SLW037.TorusMoments
public import SFLean.W.SLW037.ContainerMoments

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal

namespace SFLean.Full.W.SLW037
open SFLean.Full.Defs.Paths SFLean.Full.Slabs

theorem torus_piece_memLp (N : ℕ) (L : Length) (a : ℝ) (hs : TorusStanding N L a)
    (β δ : Duration) (j : Fin (slabCount β δ)) :
    MemLp (fun w => (torusGas N L a).piece (w.2 j)) 2
      (decomposedLaw (torusGas N L a) β δ) := by
  apply piece_memLp_of_raw_bounds (torusGas N L a) β δ
    (measurable_vector_winding N L)
    (SFLean.Full.W.PATH013.DomainMeasurableStatement_holds.1 N L a).1.measurableSet
    (torus_normalizer_ne_zero N L a hs β) (torus_cut_finite N L a)
    (measurable_torus_raw N L a)
  · intro s
    obtain ⟨B, hB, hb⟩ := torus_bridge_mass_bound N L s
    refine ⟨permutationBound N B, permutationBound_lt_top N hB, ?_⟩
    intro c
    exact rawSlab_mass_bound (torusGas N L a) s
      (fun Y Z => hb (representative N L Y) (representative N L Z)) c
  · intro s
    obtain ⟨B, hB, hb⟩ := torus_raw_moment_bound N L a s
    exact ⟨B, hB, fun Y Z _ _ => hb Y Z⟩

theorem container_piece_memLp (N : ℕ) (L : Length) (a : ℝ) (Ω : Set R3) (o : R3)
    (hs : ContainerStanding N L a Ω) (β δ : Duration) (j : Fin (slabCount β δ)) :
    MemLp (fun w => (containerGas N L a Ω o).piece (w.2 j)) 2
      (decomposedLaw (containerGas N L a Ω o) β δ) := by
  apply piece_memLp_of_raw_bounds (containerGas N L a Ω o) β δ (measurable_vector_area N o)
    (SFLean.Full.W.PATH013.DomainMeasurableStatement_holds.2 N L a Ω hs.2.2.1).1.measurableSet
    (container_normalizer_ne_zero N L a Ω hs β) (container_cut_finite N L a Ω o hs.2.2.2.1)
    (measurable_container_raw N L a Ω o hs.2.2.1)
  · intro s
    obtain ⟨B, hB, hb⟩ := container_bridge_mass_bound N s
    exact ⟨permutationBound N B, permutationBound_lt_top N hB,
      rawSlab_mass_bound (containerGas N L a Ω o) s hb⟩
  · exact container_raw_moment_bound N L a Ω o hs.2.2.2.1

theorem PieceMomentsStatement_holds : SFLean.Full.Slabs.PieceMomentsStatement := by
  constructor
  · intro N L a hs β δ _hle j
    exact torus_piece_memLp N L a hs β δ j
  · intro N L a Ω o hs β δ _hle j
    exact container_piece_memLp N L a Ω o hs β δ j

end SFLean.Full.W.SLW037

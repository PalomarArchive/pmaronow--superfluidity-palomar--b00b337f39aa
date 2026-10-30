module

public import SFLean.W.LTX043.Geometry

@[expose] public section

namespace SFLean.Full.W.LTX043

open SFLean.Full.Defs.Paths SFLean.Full.Torus

theorem DistantAvoidanceStatement_holds : SFLean.Full.Torus.DistantAvoidanceStatement := by
  intro hrange hhalf hchart p hp E hE i hi k hk hik j hj l hl ω hω η hη s
  have hωrange := hrange hhalf hchart p hp E hE i hi j hj ω hω s
  have hηrange := hrange hhalf hchart p hp E hE k hk l hl η hη s
  obtain ⟨c, hc⟩ := distant_cell_coordinate p (anchor p E i) (anchor p E k) hik
  have hcenters := hc.trans_le (torus_coordinate_le (side p)
    (project (side p) (cellCenter p (anchor p E i)))
    (project (side p) (cellCenter p (anchor p E k))) c)
  have htriangle := torus_distance_triangle (side p)
    (project (side p) (cellCenter p (anchor p E i))) (ω s)
    (project (side p) (cellCenter p (anchor p E k)))
  have htriangle' := torus_distance_triangle (side p) (ω s) (η s)
    (project (side p) (cellCenter p (anchor p E k)))
  rw [torus_distance_comm (side p)
    (project (side p) (cellCenter p (anchor p E i))) (ω s)] at htriangle
  have hscales := hp.2.2.2.2.2.2.2.1
  have hsmall := hscales.2.2.2.2.2.1
  have hs0 := hscales.2.2.2.2.2.2
  linarith

end SFLean.Full.W.LTX043

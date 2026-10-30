module

public import SFLean.Full.Operators.Fix.PathSplits
public import SFLean.W.PATH001.AreaMidpoint
public import SFLean.W.PATH002.AreaIncrementBound
public import SFLean.W.PATH003.AreaConvergence
public import SFLean.W.PATH004.EndpointBound
public import SFLean.W.PATH006.ContainerBounds
public import SFLean.W.PATH007.AreaBorel
public import SFLean.W.PATH007.AreaIncrement

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.FOX005

open SFLean.Full.Defs.Paths

/-- The vector area is square integrable before partition normalization. -/
theorem raw_container_area_memLp
    (N : ℕ) (L : Length) (a : ℝ) (U : Set R3) (β : Duration) (center : R3)
    (hU : IsOpen U) (hbU : Bornology.IsBounded U) :
    MemLp (area N center) 2 (rawContainerBose N L a U β) := by
  have hB := PATH007.AreaBorelStatement_holds
  obtain ⟨R, hR, hc, hend⟩ := PATH006.endpoint_radius L U center hbU
  obtain ⟨C, _, hC⟩ := PATH004.AreaEndpointBoundStatement_holds hB
    PATH001.AreaMidpointStatement_holds PATH007.AreaIncrementIdentityStatement_holds
    PATH002.AreaIncrementBoundStatement_holds PATH003.AreaConvergenceStatement_holds β R hR
  have hi (i : Fin N) :
      MemLp (PATH006.particleArea N center i) 2 (rawContainerBose N L a U β) := by
    apply MemLp.smul_measure _ (ENNReal.inv_ne_top.mpr (by positivity))
    apply MemLp.mono_measure Measure.restrict_le_self
    apply PATH006.memLp_two_sum_measure _ _ (PATH006.measurable_particleArea hB N center i)
    intro π
    apply PATH006.sector_particle_memLp hB N L a U β center hU hbU π i C
    intro X hX
    exact (hC (X i) (X (π i)) center (hend _ (hX.1 i))
      (hend _ (hX.1 (π i))) hc).2
  exact memLp_finsetSum Finset.univ (fun i _ => hi i)

theorem ContainerAreaSquareStatementV2_holds :
    SFLean.Full.Operators.Fix.ContainerAreaSquareStatementV2 := by
  intro N _hN U a T hU hbU _ha _hne n center _hn
  have harea := raw_container_area_memLp N SFLean.Full.Operators.Fix.unitLength a U
    (SFLean.Full.Operators.Fix.duration T) center hU hbU
  exact (MemLp.const_inner n harea).integrable_sq

end SFLean.Full.W.FOX005

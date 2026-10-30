module

public import SFLean.Full.Contrib.RESID2.ContainerColor
public import SFLean.Full.Contrib.AFD27.Readout
public import SFLean.W.DEDUP18.ColorEntropy
public import SFLean.W.AFD.Basic

@[expose] public section

noncomputable section
open MeasureTheory Set

namespace SFLean.Full.W.RESID2
open SFLean.Full.Thermal.Energy
open SFLean.Full.Contrib.RESID2

theorem torus_parameters_job (p : Parameters) (hp : parametersValid p)
    (L : OAI.HardSphere.Length) (hg : p.geometry = .torus L) :
    ∃ q : SFLean.Full.Contrib.SUPT.Job, SFLean.Full.Contrib.AFD.energy q = p := by
  have hvalid : geometryValid (.torus L) := hg ▸ hp.1
  obtain ⟨K, hK, hL⟩ := hvalid.1
  have hpos : 0 < K := by omega
  let q : SFLean.Full.Contrib.SUPT.Job :=
    ⟨⟨K, hpos⟩, p.N, p.alpha, ⟨p.T, hp.2.2.2.1⟩, ⟨1, by norm_num⟩⟩
  have hlen : SFLean.Full.Contrib.SUPT.length q = L := by
    apply Subtype.ext
    exact hL.symm
  refine ⟨q, ?_⟩
  cases p with
  | mk g N alpha T =>
    cases hg
    simp only [SFLean.Full.Contrib.AFD.energy, hlen, q]

theorem geometry_container_or_torus (g : Geometry) :
    (∃ U : Set Point, g = .container U) ∨ (∃ L : OAI.HardSphere.Length, g = .torus L) := by
  cases g with
  | container U => exact Or.inl ⟨U, rfl⟩
  | torus L => exact Or.inr ⟨L, rfl⟩

theorem SectorKineticReadoutStatement_of_ContainerSectorKineticReadoutStatement
    (ht : SFLean.Full.Contrib.AFD27.SectorKineticReadoutStatement)
    (hc : ContainerSectorKineticReadoutStatement) :
    SFLean.Full.Contrib.DEDUP17.SectorKineticReadoutStatement := by
  intro p hp
  rcases geometry_container_or_torus p.geometry with hcon | ⟨L, hg⟩
  · exact hc p hp hcon
  ·
    obtain ⟨q, he⟩ := torus_parameters_job p hp L hg
    subst p
    exact ht q hp

theorem ColorRegisterDilationStatement_of_ContainerColorRegisterDilationStatement
    (ht : SFLean.Full.Contrib.AFD29.ColorDilationStatement)
    (hc : ContainerColorRegisterDilationStatement) :
    SFLean.Full.Contrib.DEDUP18.ColorRegisterDilationStatement := by
  intro p hp
  rcases geometry_container_or_torus p.geometry with hcon | ⟨L, hg⟩
  · exact hc p hp hcon
  ·
    obtain ⟨q, he⟩ := torus_parameters_job p hp L hg
    subst p
    intro J O m σ l hm hσ hk hl hv
    obtain ⟨d, hd⟩ := ht AFD.ColorIsometryStatement_holds q hp J O m σ l hm hσ hk hl hv
    exact ⟨d, DEDUP18.colorRegisterRelation_of_dilation hd⟩

theorem ColorPartialTraceStatement_of_ContainerColorPartialTraceStatement
    (ht : SFLean.Full.Contrib.AFD29.ColorPartialTraceStatement)
    (hc : ContainerColorPartialTraceStatement) :
    SFLean.Full.Contrib.DEDUP18.ColorPartialTraceStatement := by
  intro p hp
  rcases geometry_container_or_torus p.geometry with hcon | ⟨L, hg⟩
  · exact hc p hp hcon
  ·
    obtain ⟨q, he⟩ := torus_parameters_job p hp L hg
    subst p
    intro J O m σ l d hm hσ hk hl hv hr
    exact ht q hp J O m σ l d hm hσ hk hl hv
      (DEDUP18.colorDilationRelation_of_register (THW016.stateValid_spectral hσ) hr)

end SFLean.Full.W.RESID2

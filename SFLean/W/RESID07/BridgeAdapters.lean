module

public import SFLean.Full.Contrib.RESID07.LocalComparison
public import SFLean.W.ACAL17.Killing

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.RESID07
open SFLean.Full.Thermal.Energy SFLean.Full.Contrib.RESID07

theorem TorusFiniteFreeTraceStatement_of_finiteBridgeTrace
    (h : SFLean.Full.Contrib.ACAL17.OneParticleFiniteBridgeTraceStatement) :
    TorusFiniteFreeTraceStatement := by
  intro L hg O hO _ _ hfinite t n
  have hfinite' : pointLaw (.torus L) (physicalRegion (.torus L) ∩ O) ≠ ⊤ := by
    simpa only [physicalRegion, univ_inter] using hfinite
  have htrace := h (1/3) (by norm_num) (.torus L) hg O hO hfinite' t n
  exact htrace.trans (by
    simpa only [physicalRegion, univ_inter] using
      (ACAL17.killedDiagonalTrace_le_free (.torus L) O
        ⟨(1/3 : ℝ) * t.val, mul_pos (by norm_num) t.property⟩))

theorem ContainerFiniteFreeTraceStatement_of_finiteBridgeTrace
    (h : SFLean.Full.Contrib.ACAL17.OneParticleFiniteBridgeTraceStatement) :
    ContainerFiniteFreeTraceStatement := by
  intro U hg O hO _ hfinite t n
  exact (h (1/3) (by norm_num) (.container U) hg O hO hfinite t n).trans
    (ACAL17.killedDiagonalTrace_le_free (.container U) O
      ⟨(1/3 : ℝ) * t.val, mul_pos (by norm_num) t.property⟩)

end SFLean.Full.W.RESID07

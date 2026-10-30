module

public import SFLean.W.RESID202.Density
public import SFLean.W.DEDUP12.BaseCases

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.RESID202
open SFLean.Full.Thermal.Energy SFLean.Full.Contrib.RESID202

theorem finite_heat_le_bridgeTrace_of_zero_domain
    (g : Geometry) (O : Set Point)
    (hzero : ∀ u ∈ formDomain g 0 1 O true, u = 0)
    (a : ℝ) (ha : 0 < a) (t : SFLean.Full.Defs.Paths.Duration) (n : ℕ) :
    (∑ k ∈ Finset.range n, heatWeight t.val⁻¹
      (minmaxOn (formDomain g 0 1 O true) (fun u => a * kinetic u) k)) ≤
      SFLean.Full.Contrib.ACAL17.killedDiagonalTrace g O
        ⟨a * t.val, mul_pos ha t.property⟩ := by
  simp only [DEDUP12.minmaxOn_eq_top_of_zero_domain _ _ hzero, heatWeight,
    ↓reduceIte, Finset.sum_const_zero]
  exact bot_le

theorem OneParticleFiniteBridgeTraceStatement_of_modes
    (hmode : OneParticleModeExistenceStatement)
    (hdiag : OneParticleModeDiagonalStatement) :
    SFLean.Full.Contrib.ACAL17.OneParticleFiniteBridgeTraceStatement := by
  classical
  intro a ha g hg O hO hfinite t n
  by_cases hzero : ∀ u ∈ formDomain g 0 1 O true, u = 0
  · exact finite_heat_le_bridgeTrace_of_zero_domain g O hzero a ha t n
  · have hnonzero : ∃ v ∈ formDomain g 0 1 O true, v ≠ 0 := by
      simpa only [not_forall, exists_prop] using hzero
    obtain ⟨e, u, hu⟩ := hmode g hg O hO hfinite hnonzero
    exact (ENNReal.sum_le_tsum (Finset.range n)).trans
      (mode_heat_le_bridgeTrace hdiag g hg O hO hfinite e u hu a ha t)

end SFLean.Full.W.RESID202

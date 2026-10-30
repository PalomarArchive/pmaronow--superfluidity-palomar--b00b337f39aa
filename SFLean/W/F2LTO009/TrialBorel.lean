module

public import SFLean.W.F2LTO009.LiftTests
public import SFLean.W.F2LTO009.Kernels

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped Topology Classical

namespace SFLean.Full.W.F2LTO009
open SFLean.Full.Defs.Paths SFLean.Full.Torus

theorem measurableSet_obstacleSuccess (p : SlabParams) (i : Row p) :
    MeasurableSet {z : SlabSample p × RowPath p | obstacleSuccess p z.1 i z.2} := by
  have hk (k : Row p) : IsClosed {z : ConfigurationPath p.N (side p) × RowPath p |
      ∃ t : Time, torusDistance (side p) (z.2 t) (z.1 t k) ≤ r p} := by
    have hc : IsClosed {z : (ConfigurationPath p.N (side p) × RowPath p) × Time |
        torusDistance (side p) (z.1.2 z.2) (z.1.1 z.2 k) ≤ r p} := by
      apply isClosed_le _ continuous_const
      unfold torusDistance
      fun_prop
    have hm := isClosedMap_fst_of_compactSpace _ hc
    convert hm using 1
    ext z
    constructor
    · rintro ⟨t, ht⟩
      exact ⟨(z, t), ht, rfl⟩
    · rintro ⟨⟨z', t⟩, ht, hz⟩
      cases hz
      exact ⟨t, ht⟩
  have he (k : Row p) : MeasurableSet {z : ConfigurationPath p.N (side p) × RowPath p |
      ∀ t : Time, r p < torusDistance (side p) (z.2 t) (z.1 t k)} := by
    convert (hk k).measurableSet.compl using 1
    ext z
    simp only [mem_ofPred_eq, mem_compl_iff, not_exists, not_le]
  have hall := MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ : k ≠ i =>
    (he k).preimage (by fun_prop : Measurable
      (fun z : SlabSample p × RowPath p => (z.1.2.2, z.2)))
  convert hall using 1
  ext z
  simp only [obstacleSuccess, mem_ofPred_eq, mem_iInter, mem_preimage]
  rfl

theorem measurableSet_trialSuccess (p : SlabParams) (v : Cell p) (i : Row p) :
    MeasurableSet {z : SlabSample p × RowPath p | trialSuccess p z.1 v i z.2} :=
  (((measurableSet_regular p).inter (measurableSet_confined p v)).preimage measurable_snd).inter
    (measurableSet_obstacleSuccess p i)

theorem TrialBorelStatementV2_holds : SFLean.Full.Fix2.LTOR.TrialBorelStatementV2 := by
  intro p _ v i
  refine ⟨measurableSet_trialSuccess p v i, ?_⟩
  intro A hA
  exact (Measure.measurable_coe hA).comp (measurable_trialLawV2 p v i)

end SFLean.Full.W.F2LTO009

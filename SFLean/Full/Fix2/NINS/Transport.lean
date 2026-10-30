module

public import SFLean.Full.Fix2.NINS.Statements
public import SFLean.Full.Cycles.AdapterProofs
public import SFLean.Full.Normal.InsertionAssembly

@[expose] public section

/-! Transport the concrete CYC results through the NINS measurable carrier.
The physical inputs remain explicit arguments to every conditional proof.
-/
noncomputable section
open MeasureTheory
open scoped ENNReal BigOperators
namespace SFLean.Full.Fix2.NINS
open SFLean.Full.Defs.Paths

theorem canonical_path_gas :
    SFLean.Full.Normal.pathGas SFLean.Full.Cycles.cycles =
      SFLean.Full.Cycles.gas SFLean.Full.Normal.response := rfl

theorem winding_sum_v2
    (hc : SFLean.Full.Cycles.JoinContinuityStatement)
    (hd : LiftDisplacementMeasurableStatement)
    (hw : SFLean.Full.Cycles.CycleWindingStatement) : L4WindingSumStatementV2 := by
  exact SFLean.Full.Cycles.winding_adapter SFLean.Full.Normal.response hc hd hw

theorem count_measurable_v2 (hc : SFLean.Full.Cycles.CycleCountMeasurableStatement) :
    L4CountMeasurableStatementV2 := by
  exact SFLean.Full.Cycles.count_measurable_adapter SFLean.Full.Normal.response hc

theorem count_measurable_from_leaves_v2
    (hc : SFLean.Full.Cycles.JoinContinuityStatement)
    (hd : LiftDisplacementMeasurableStatement) : L4CountMeasurableStatementV2 :=
  count_measurable_v2 (SFLean.Full.Cycles.count_measurable hc hd)

theorem path_cycle_inequality_v2
    (hc : SFLean.Full.Cycles.JoinContinuityStatement)
    (hreg : SFLean.Full.Cycles.PartitionRegularityStatement)
    (hzero : SFLean.Full.Cycles.ZeroParticlePartitionStatement)
    (hdelete : SFLean.Full.Cycles.CycleDeletionStatement) :
    PathCycleInequalityStatementV2 := by
  exact SFLean.Full.Cycles.deletion_adapter SFLean.Full.Normal.response hc hreg hzero hdelete

/-- Positive finite path masses, including zero particles, precede conversion. -/
theorem path_partition_regular_v2
    (htrace : SFLean.Full.Normal.PathTraceStatement)
    (hheat : SFLean.Full.Operators.TorusHeatTraceStatement)
    (N : ℕ) (L : Length) (a : ℝ) (β : Duration)
    (ha : 0 < a) (hne : (allowed N L a).Nonempty) :
    partition N L a β ≠ 0 ∧ partition N L a β ≠ ⊤ := by
  have hh := SFLean.Full.Normal.canonical_trace hheat N L a β.val ha β.property hne
  rw [htrace N L a β ha hne] at hh
  exact ⟨hh.1.ne', hh.2⟩

theorem partition_regularity_v2
    (htrace : SFLean.Full.Normal.PathTraceStatement)
    (hheat : SFLean.Full.Operators.TorusHeatTraceStatement) :
    SFLean.Full.Cycles.PartitionRegularityStatement := by
  intro N L a β hstd
  exact path_partition_regular_v2 htrace hheat N L a β hstd.2.1 hstd.2.2

/-- Only positive core radii are used by the corrected cycle inequality. -/
theorem zero_partition_positive_v2 (htrace : SFLean.Full.Normal.PathTraceStatement)
    (L : Length) (a : ℝ) (β : Duration) (ha : 0 < a) : partition 0 L a β = 1 := by
  rw [← htrace 0 L a β ha (SFLean.Full.Normal.zero_domain L a)]
  simp [SFLean.Full.Normal.canonicalHeat]

theorem path_cycle_inequality_from_trace_v2
    (hc : SFLean.Full.Cycles.JoinContinuityStatement)
    (htrace : SFLean.Full.Normal.PathTraceStatement)
    (hheat : SFLean.Full.Operators.TorusHeatTraceStatement)
    (hdelete : SFLean.Full.Cycles.CycleDeletionStatement) :
    PathCycleInequalityStatementV2 := by
  intro N L a β hstd F hF
  let l := SFLean.Full.Cycles.lengthOfReal L
  let b := SFLean.Full.Cycles.durationOfReal β
  have hn : SFLean.Full.Cycles.Std N l a := ⟨hstd.1, hstd.2.2.1, hstd.2.2.2.2⟩
  have hm := (SFLean.Full.Cycles.cycle_test_measurable hc N l F hF).comp
    (SFLean.Full.Cycles.decode_measurable N l)
  change (∫⁻ s, SFLean.Full.Cycles.cycleSum N l F (SFLean.Full.Cycles.decode N l s)
      ∂(bose N l a b).map (SFLean.Full.Cycles.embed N l)) ≤
    ∑ m ∈ Finset.Icc 1 N,
      ENNReal.ofReal ((partition (N - m) l a b).toReal /
        ((m : ℝ) * (partition N l a b).toReal)) *
        ∫⁻ γ, F m γ ∂(if hm : 0 < m then
          SFLean.Full.Cycles.loopBridge l (SFLean.Full.Cycles.multipleDuration m hm b) else 0)
  have hmap : (∫⁻ s, SFLean.Full.Cycles.cycleSum N l F (SFLean.Full.Cycles.decode N l s)
      ∂(bose N l a b).map (SFLean.Full.Cycles.embed N l)) =
      ∫⁻ s, SFLean.Full.Cycles.cycleSum N l F s ∂bose N l a b := by
    simpa only [Function.comp_apply, SFLean.Full.Cycles.decode_embed] using
      (lintegral_map (μ := bose N l a b) hm (SFLean.Full.Cycles.embed_measurable N l))
  rw [hmap]
  refine ((hdelete N l a b hn).2.2 F hF).trans_eq ?_
  apply Finset.sum_congr rfl
  intro m hmem
  have hmp : 0 < m := lt_of_lt_of_le Nat.zero_lt_one (Finset.mem_Icc.mp hmem).1
  have hsmall := path_partition_regular_v2 htrace hheat (N - m) l a b hn.2.1
    (SFLean.Full.Normal.domain_mono SFLean.Full.Cycles.cycles N (N - m) L a
      (Nat.sub_le _ _) hn.2.2)
  have hbig := path_partition_regular_v2 htrace hheat N l a b hn.2.1 hn.2.2
  rw [← SFLean.Full.Cycles.coefficient_compatible m hmp _ _ hsmall.2 hbig.1 hbig.2]

end SFLean.Full.Fix2.NINS

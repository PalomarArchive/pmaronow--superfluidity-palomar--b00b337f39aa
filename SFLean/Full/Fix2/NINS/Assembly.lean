module

public import SFLean.Full.Fix2.NINS.Transport
public import SFLean.Full.Normal.Assembly

@[expose] public section

/-! Rebuilt NINS assemblies with the canonical cycle extraction fixed.
Only the corrected V2 cycle interfaces occur as cycle hypotheses.
-/
noncomputable section
namespace SFLean.Full.Fix2.NINS
open SFLean.Full.Normal

def NormalPackageStatementV2 : Prop :=
  NormalPackageStatement SFLean.Full.Cycles.cycles

/-- Rebase every path partition coefficient, including the zero-particle term. -/
theorem cycles_rebase_v2 (htrace : PathTraceStatement)
    (hcycles : PathCycleInequalityStatementV2) :
    L4CycleInequalityStatement SFLean.Full.Cycles.cycles := by
  intro N L a β hstd F hF
  have hh := hcycles N L a β hstd F hF
  have hZ : ∀ m : ℕ, m ≤ N →
      (gas SFLean.Full.Cycles.cycles).Z m L a β =
        (pathGas SFLean.Full.Cycles.cycles).Z m L a β := by
    intro m hm
    exact path_partition_real htrace m (lengthOfReal L) a β hstd.2.2.1 hstd.2.2.2.1
      (domain_mono SFLean.Full.Cycles.cycles N m L a hm hstd.2.2.2.2)
  refine hh.trans_eq ?_
  apply Finset.sum_congr rfl
  intro m _hm
  rw [← hZ (N - m) (Nat.sub_le _ _), ← hZ N le_rfl]
  rfl

theorem normal_imports_v2 (hinsertion : InsertionRatioStatement)
    (htrace : SFLean.Full.Operators.TorusHeatTraceStatement) (hprob : PathProbabilityStatement)
    (hmgf : L4MGFStatement SFLean.Full.Cycles.cycles)
    (hsym : L4SymmetryStatement SFLean.Full.Cycles.cycles)
    (hresponse : ResponseIdentityStatement) (hinteger : IntegerWindingStatement)
    (hpathTrace : PathTraceStatement) (hcycles : PathCycleInequalityStatementV2)
    (hsectors : L4SectorStatement SFLean.Full.Cycles.cycles)
    (hwinding : L4WindingSumStatementV2) :
    SFLean.Normal.NormalImports (gas SFLean.Full.Cycles.cycles) := by
  have htrans := carrier_transport SFLean.Full.Cycles.cycles hinteger hmgf
  exact ⟨basic_l4 SFLean.Full.Cycles.cycles (canonical_trace htrace) hprob, hmgf, hsym,
    response_l4 SFLean.Full.Cycles.cycles hresponse htrans,
    domain_mono SFLean.Full.Cycles.cycles, insertion_l4 SFLean.Full.Cycles.cycles hinsertion,
    cycles_rebase_v2 hpathTrace hcycles, hsectors, hwinding⟩

theorem normal_from_nodes_v2 (hinsertion : InsertionRatioStatement)
    (htrace : SFLean.Full.Operators.TorusHeatTraceStatement) (hprob : PathProbabilityStatement)
    (hmgf : L4MGFStatement SFLean.Full.Cycles.cycles)
    (hsym : L4SymmetryStatement SFLean.Full.Cycles.cycles)
    (hresponse : ResponseIdentityStatement) (hinteger : IntegerWindingStatement)
    (hpathTrace : PathTraceStatement) (hcycles : PathCycleInequalityStatementV2)
    (hsectors : L4SectorStatement SFLean.Full.Cycles.cycles)
    (hwinding : L4WindingSumStatementV2) (hcount : L4CountMeasurableStatementV2) :
    NormalPackageStatementV2 := by
  have hI := normal_imports_v2 hinsertion htrace hprob hmgf hsym hresponse hinteger
    hpathTrace hcycles hsectors hwinding
  exact ⟨SFLean.Normal.lem_normal_ratio_consequence_final (gas SFLean.Full.Cycles.cycles) hI,
    SFLean.Normal.thm_normal_finite_v2_final (gas SFLean.Full.Cycles.cycles) hI hcount,
    headline_transport SFLean.Full.Cycles.cycles
      (carrier_transport SFLean.Full.Cycles.cycles hinteger hmgf)
      (SFLean.Normal.thm_main_normal_final (gas SFLean.Full.Cycles.cycles) hI)⟩

theorem thm_normal_finite_v2 (h : NormalPackageStatementV2) :
    ThmNormalFiniteStatement SFLean.Full.Cycles.cycles := h.2.1

theorem thm_main_normal_v2 (h : NormalPackageStatementV2) :
    ThmMainNormalStatement := h.2.2

/-- Native CYC deletion, winding and measurability feed the rebuilt package. -/
theorem normal_from_cyc_nodes_v2 (hinsertion : InsertionRatioStatement)
    (htrace : SFLean.Full.Operators.TorusHeatTraceStatement) (hprob : PathProbabilityStatement)
    (hmgf : L4MGFStatement SFLean.Full.Cycles.cycles)
    (hsym : L4SymmetryStatement SFLean.Full.Cycles.cycles)
    (hresponse : ResponseIdentityStatement) (hinteger : IntegerWindingStatement)
    (hpathTrace : PathTraceStatement)
    (hsectors : L4SectorStatement SFLean.Full.Cycles.cycles)
    (hc : SFLean.Full.Cycles.JoinContinuityStatement)
    (hd : SFLean.Full.Defs.Paths.LiftDisplacementMeasurableStatement)
    (hdelete : SFLean.Full.Cycles.CycleDeletionStatement)
    (hw : SFLean.Full.Cycles.CycleWindingStatement) : NormalPackageStatementV2 :=
  normal_from_nodes_v2 hinsertion htrace hprob hmgf hsym hresponse hinteger hpathTrace
    (path_cycle_inequality_from_trace_v2 hc hpathTrace htrace hdelete) hsectors
    (winding_sum_v2 hc hd hw) (count_measurable_from_leaves_v2 hc hd)

end SFLean.Full.Fix2.NINS

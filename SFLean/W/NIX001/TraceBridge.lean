module

public import SFLean.W.NIX001.PathProbability
public import SFLean.W.PATH010.Representative
public import SFLean.W.PATH013.Winding
public import SFLean.W.PATH024.Diagonal
public import SFLean.W.PATH028.Haar
public import SFLean.W.OPW001.NamedLaw

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators

namespace SFLean.Full.W.NIX001
open SFLean.Full.Defs.Paths SFLean.Full.Normal

attribute [local irreducible] killedKernel torusBridge euclideanBridge

theorem torus_law_agreement (N : ℕ) (L : Length) :
    SFLean.Full.Operators.torusLaw N L = torusLebesgue N L := by
  rw [PATH028.torusLebesgue_eq_pi]
  unfold SFLean.Full.Operators.torusLaw
  simp only [OPW001.circleLaw_eq]

theorem path_partition_permutation (N : ℕ) (L : Length) (a : ℝ) (β : Duration) :
    partition N L a β = (N.factorial : ℝ≥0∞)⁻¹ *
      ∑ π : Equiv.Perm (Fin N), ∫⁻ X in allowed N L a,
        killedKernel N L a β X (fun i => X (π i)) ∂SFLean.Full.Operators.torusLaw N L := by
  have hm (π : Equiv.Perm (Fin N)) : Measurable (fun X : Configuration N L =>
      killedKernel N L a β X (fun i => X (π i))) :=
    (PATH024.measurable_killedKernel PATH013.measurable_euclideanBridge
      PATH013.DomainMeasurableStatement_holds N L a β).comp
        (measurable_id.prodMk (by fun_prop))
  rw [PATH024.PartitionDiagonalStatement_holds PATH013.measurable_euclideanBridge
    PATH010.BridgeRepresentativeStatement_holds PATH013.DomainMeasurableStatement_holds,
    ← torus_law_agreement N L]
  unfold symmetrizedKernel
  rw [lintegral_const_mul _ (Finset.measurable_sum _ (fun π _ => hm π)),
    lintegral_finsetSum _ (fun π _ => hm π)]

theorem path_trace_from_permutation (htrace : BosePermutationTraceStatement) :
    PathTraceStatement := by
  intro N L a β ha hne
  by_cases hN : N = 0
  · subst N
    exact path_trace_zero L a β
  · exact (htrace N (Nat.pos_of_ne_zero hN) L a β ha hne).trans
      (path_partition_permutation N L a β).symm

theorem path_trace_iff_permutation : PathTraceStatement ↔ BosePermutationTraceStatement := by
  constructor
  · intro h N _ L a β ha hne
    exact (h N L a β ha hne).trans (path_partition_permutation N L a β)
  · exact path_trace_from_permutation

end SFLean.Full.W.NIX001
